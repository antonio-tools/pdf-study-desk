#!/usr/bin/env python3
"""
Lettore PDF Study Desk
Visualizza file PDF con fedeltà reale (le pagine sono renderizzate come
immagini, non ricostruite da testo estratto): niente perdita di layout,
tabelle, colonne o formattazione rispetto all'originale.

Permette di selezionare con il mouse più porzioni di pagina anche non
contigue (anche da pagine diverse), raccoglierle con il tasto destro,
e poi copiarle negli appunti o esportarle insieme in un nuovo PDF, con
un po' di spazio a separare ogni porzione dall'altra. Le porzioni
raccolte vengono esportate come vero testo (selezionabile e ricercabile,
non un'immagine), con la formattazione originale approssimata quando
rilevabile (dimensione, grassetto, corsivo).

Si possono aprire piu' PDF contemporaneamente, ciascuno in un tab; i tab si
trascinano per riordinarli o per spostarli in un'altra finestra/istanza del
programma (trascinandoli fuori dalla barra: se non c'e' un'altra finestra
sotto, il tab si apre in una nuova istanza). La raccolta di porzioni e' condivisa tra i tab.

Apre anche file .EPUB: il libro viene impaginato da PyMuPDF e convertito in un
PDF (tenuto in una cartella di cache, rifatto solo se l'EPUB cambia); da quel
momento si comporta come qualsiasi altro PDF (evidenziazioni, raccolta,
segnalibri, ricerca, testo aggiunto, stampa, "Salva con nome" = esporta in PDF).
I collegamenti dell'EPUB restano nel PDF; qualunque documento aperto si puo' anche
esportare in EPUB (testo scorrevole, con indice e collegamenti).

Apre anche documenti .ODT .DOCX .DOC (e .OTT .DOTX .RTF): vengono convertiti in PDF
da LibreOffice (da installare; si usa "soffice --headless"), con la stessa cache e
lo stesso comportamento degli EPUB.

Collegamenti tra documenti: Ctrl+Maiusc+trascina (o clic su una parola) sulla stringa di
partenza (resta sottolineata in blu), poi lo stesso gesto sulla stringa di destinazione, anche
in un altro tab: il collegamento e' creato (nessuna evidenziazione, nessuna voce in raccolta).
Un clic sul testo azzurro porta alla destinazione; indietro/avanti (↶ ↷, Alt+←/→) funzionano
anche tra documenti. «Recenti» → «Apri blocco» riapre i documenti dell'ultima chiusura.

Richiede: PyMuPDF, PyQt5  (pip install pymupdf PyQt5).
WeasyPrint e' OPZIONALE: se presente (con Pango/MSYS2 su Windows) viene usato
per l'esportazione PDF, altrimenti si usa il motore di stampa di Qt.
"""
import copy
import math
import time
import hashlib
import uuid
import shutil
import tempfile
import unicodedata
import os
import re
import sys
import json
import subprocess
import base64
import traceback
import html as html_lib
from bisect import bisect_right
from pathlib import Path
from urllib.parse import unquote
from typing import List, Tuple, Optional, Dict

IS_WINDOWS = sys.platform.startswith("win")

# --- Dati del programma nella cartella dell'applicazione --------------------
# Tutto cio' che il programma crea (log, cache, voci, impostazioni, file
# temporanei) sta in sottocartelle accanto a questo file, non nel profilo utente.
CARTELLA_APP = Path(os.path.abspath(__file__)).resolve().parent
CARTELLA_DATI_APP = CARTELLA_APP / "dati"
CARTELLA_TEMP_APP = CARTELLA_DATI_APP / "temp"
FILE_IMPOSTAZIONI = CARTELLA_DATI_APP / "impostazioni.ini"
for _c in (CARTELLA_DATI_APP, CARTELLA_TEMP_APP):
    try:
        _c.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
# I file temporanei (anche quelli di LibreOffice, ocrmypdf, Tesseract ecc.,
# avviati come sottoprocessi) finiscono nella cartella temp dell'app
if CARTELLA_TEMP_APP.is_dir():
    tempfile.tempdir = str(CARTELLA_TEMP_APP)
    for _v in ("TMP", "TEMP", "TMPDIR"):
        os.environ[_v] = str(CARTELLA_TEMP_APP)


def _cartella_dati() -> Path:
    try:
        CARTELLA_DATI_APP.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
    return CARTELLA_DATI_APP


def _svuota_temp_app():
    """Elimina i temporanei lasciati da esecuzioni precedenti (piu' vecchi di un giorno)"""
    try:
        limite = time.time() - 86400
        for voce in CARTELLA_TEMP_APP.iterdir():
            try:
                if voce.stat().st_mtime < limite:
                    if voce.is_dir():
                        shutil.rmtree(voce, ignore_errors=True)
                    else:
                        voce.unlink()
            except Exception:
                pass
    except Exception:
        pass


def crea_impostazioni():
    """QSettings in un file .ini nella cartella dati dell'app (al posto del
    registro di Windows / ~/.config). Alla prima esecuzione copia le
    impostazioni gia' esistenti nella vecchia posizione."""
    from PyQt5.QtCore import QSettings as _QS
    nuovo = not FILE_IMPOSTAZIONI.exists()
    s = _QS(str(FILE_IMPOSTAZIONI), _QS.IniFormat)
    if nuovo:
        try:
            vecchie = _QS('PDFstudydesk', 'PDFstudydesk')
            for k in vecchie.allKeys():
                s.setValue(k, vecchie.value(k))
            s.sync()
        except Exception:
            pass
    return s

# --- Adattamenti Windows (eseguiti PRIMA di importare WeasyPrint) ----------
if IS_WINDOWS:
    # WeasyPrint su Windows ha bisogno delle DLL di Pango (MSYS2). Se la
    # cartella esiste e la variabile non e' gia' impostata, la si usa.
    if not os.environ.get("WEASYPRINT_DLL_DIRECTORIES"):
        for _cand in (r"C:\msys64\mingw64\bin", r"C:\msys64\ucrt64\bin"):
            if os.path.isdir(_cand):
                os.environ["WEASYPRINT_DLL_DIRECTORIES"] = _cand
                break
    # Raggruppa correttamente icona/finestra nella barra delle applicazioni
    # (altrimenti Windows la associa a "Python")
    try:
        import ctypes
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(
            "PDFstudydesk.App.2")
    except Exception:
        pass


def _percorso_log() -> Path:
    return _cartella_dati() / "errore.log"




def _misura_margini_epub(doc, larg, alt):
    """Margini (sinistra, alto, destra, basso, in punti) gia' presenti nell'EPUB impaginato
    su tutta la pagina: distanza minima tra il contenuto e il bordo, su tutte le pagine"""
    x0, y0, x1, y1 = larg, alt, 0.0, 0.0
    trovato = False
    for i in range(doc.page_count):
        try:
            for b in doc[i].get_text("blocks"):
                if b[6] != 0 and b[6] != 1:
                    continue
                if b[6] == 0 and not str(b[4]).strip():
                    continue
                x0, y0, x1, y1 = min(x0, b[0]), min(y0, b[1]), max(x1, b[2]), max(y1, b[3])
                trovato = True
        except Exception:
            continue
    if not trovato:
        return (0.0, 0.0, 0.0, 0.0)
    return (max(0.0, x0), max(0.0, y0), max(0.0, larg - x1), max(0.0, alt - y1))


VOCI_CONFIGURAZIONE = (
    ("Aspetto e lettura", (
        ("ZOOM_DEFAULT", "ingrandimento iniziale (%), se non si adatta alla larghezza"),
        ("ADATTA_LARGHEZZA_DEFAULT", "True = ogni documento si apre adattato alla larghezza"),
        ("ZOOM_MIN", "ingrandimento minimo (%); ZOOM_MAX il massimo, ZOOM_PASSO il passo"),
        ("SPAZIO_TRA_PAGINE", "pixel tra una pagina e l'altra nella vista continua"),
        ("CACHE_MAX_MB", "memoria massima per le pagine già disegnate"),
        ("GUIDA_MODO_DEFAULT", "aspetto iniziale della guida di lettura (freccia, fascia…)"),
        ("FILE_RECENTI_MAX", "quanti file mostra «Recenti»"),
    )),
    ("EPUB e documenti di testo", (
        ("EPUB_FORMATO_PAGINA", "formato carta degli EPUB convertiti (a4, a5, letter…)"),
        ("EPUB_CORPO_PT", "dimensione del carattere degli EPUB (pt)"),
        ("EPUB_MARGINE_LATI_CM", "margine destro e sinistro degli EPUB (cm)"),
        ("EPUB_MARGINE_ALTO_CM", "margine superiore degli EPUB (cm)"),
        ("EPUB_MARGINE_BASSO_CM", "margine inferiore degli EPUB (cm)"),
        ("DOC_ESTENSIONI", "estensioni dei documenti di testo aperti con LibreOffice"),
        ("DOC_TIMEOUT_S", "secondi massimi concessi alla conversione di un documento"),
    )),
    ("Evidenziazione, tratti e segnalibri", (
        ("COLORE_PREDEFINITO", "colore iniziale dell'evidenziatore"),
        ("COLORI_EVIDENZIAZIONE", "elenco dei colori di evidenziazione disponibili"),
        ("SPESSORE_EVIDENZIATORE_PT", "spessore del pennarello (pt)"),
        ("OPACITA_TRATTO_ANNOTAZIONI", "trasparenza dei tratti a pennarello nel PDF"),
        ("COLORE_SOTTOLINEATURA_PREDEFINITO", "colore iniziale della sottolineatura e della freccia"),
        ("SPESSORE_SOTTOLINEATURA_PT", "spessore della sottolineatura (pt)"),
        ("TRATTO_MODO_DEFAULT", "strumento iniziale del menu «Tratto»"),
        ("EVIDENZIA_AUTOMATICAMENTE", "True = la selezione col mouse evidenzia subito"),
        ("SELEZIONE_A_FLUSSO_FINE_RIGA", "True = scendendo sotto la riga di partenza si evidenziano le righe sotto per intero (come in un editor)"),
        ("COLORE_SEGNALIBRO_PREDEFINITO", "colore dei nuovi segnalibri (azzurro)"),
        ("COLORI_SEGNALIBRO", "palette dei colori dei segnalibri"),
        ("SEGNALIBRO_MAX_CARATTERI", "lunghezza massima del testo di un segnalibro"),
    )),
    ("Raccolta ed esportazione", (
        ("ANTEPRIMA_MAX_CARATTERI", "lunghezza dell'anteprima di una voce (testo abbreviato)"),
        ("QUALITA_IMMAGINE_RACCOLTA", "risoluzione delle porzioni copiate come immagine"),
        ("SPAZIO_TRA_FRAMMENTI_EM", "distanza tra uno snippet e l'altro nel testo esportato"),
        ("ESPORTA_FONT", "carattere del testo esportato (Liberation Serif)"),
        ("ESPORTA_CORPO_PT", "dimensione del testo esportato (12 pt)"),
        ("ESPORTA_INTERLINEA", "interlinea del testo esportato (130%)"),
        ("LARGHEZZA_PANNELLO_RACCOLTA", "larghezza del pannello della raccolta (px)"),
    )),
    ("Testo aggiunto e allineamento", (
        ("TESTO_DIMENSIONE_PREDEFINITA", "dimensione iniziale del testo aggiunto (pt)"),
        ("TESTO_FONT_PREDEFINITO", "carattere iniziale: T = Times New Roman, L = Liberation Serif"),
        ("GUIDE_TESTO_ATTIVE", "True = linee tratteggiate di allineamento mentre si trascina"),
        ("GUIDE_TESTO_CON_TESTO_PDF", "True = allineamento anche al testo originale del PDF"),
        ("GUIDE_TESTO_SOGLIA_PX", "distanza (px) entro cui il testo si aggancia"),
        ("GUIDE_TESTO_COLORE", "colore delle linee di allineamento"),
    )),
    ("Ricerca", (
        ("RICERCA_MAX_PAROLE", "parole ammesse nella casella di ricerca"),
        ("RICERCA_FINESTRA_PAROLE", "entro quante parole devono trovarsi i termini cercati"),
        ("RICERCA_MAX_RISULTATI", "numero massimo di risultati"),
        ("RICERCA_PAROLE_CONTESTO", "parole mostrate prima e dopo il testo trovato"),
    )),
    ("Salvataggio", (
        ("SALVATAGGIO_AUTOMATICO", "True = salva da solo dopo ogni modifica"),
        ("RITARDO_SALVATAGGIO_MS", "attesa (ms) dopo l'ultima modifica, se automatico"),
        ("RIPRISTINA_PDF_ORIGINALE", "ripristina il PDF originale quando si tolgono le modifiche"),
    )),
)


def _sezione_configurazione() -> str:
    """Testo della sezione «impostazioni nel sorgente», con i numeri di riga letti dal
    file in uso: restano esatti anche dopo aver modificato il programma"""
    try:
        righe = Path(__file__).read_text(encoding="utf-8").splitlines()
    except Exception:
        righe = []

    def numero_riga(nome):
        modello = re.compile(r'^\s*' + re.escape(nome) + r'\s*=')
        for i, r in enumerate(righe, 1):
            if modello.match(r):
                return i
        return None

    out = ["═══ 13. IMPOSTAZIONI DA MODIFICARE NEL FILE SORGENTE ═══",
           "Apri leggi_pdf.pyw con un editor di testo, vai alla riga indicata, cambia il valore",
           "dopo il segno = e riavvia il programma. I numeri di riga sono letti dal file",
           "in uso. Quasi tutte le costanti stanno nella classe Config; quelle ESPORTA_* sono",
           "poco prima di essa.",
           ]
    riga_config = numero_riga("class Config")
    for titolo, elementi in VOCI_CONFIGURAZIONE:
        out.append("")
        out.append(f"▸ {titolo}")
        for nome, descrizione in elementi:
            n = numero_riga(nome)
            out.append(f"  riga {n if n else '?':>5} · {nome} — {descrizione}")
    out.append("")
    out.append("Attenzione: tieni i valori nello stesso formato (virgolette per i testi, punto "
               "decimale per i numeri, True/False con la maiuscola).")
    return "\n".join(out)


def _scarto_destinazioni(doc) -> float:
    """Nei documenti impaginati MuPDF indica il punto di arrivo dei collegamenti senza il
    margine superiore della pagina: si misura lo scarto su una pagina campione"""
    try:
        if not doc.is_reflowable:
            return 0.0
        campione = fitz.open(stream=b'<html xmlns="http://www.w3.org/1999/xhtml"><body>'
                                    b'<p><a href="#b">A</a></p><p id="b">B</p></body></html>',
                             filetype="xhtml")
        try:
            pagina = campione[0]
            campione.layout(rect=doc[0].rect, fontsize=Config.EPUB_CORPO_PT)
            pagina = campione[0]
            y_link = campione.resolve_link(pagina.first_link.uri)[2]
            y_riga = [p for p in pagina.get_text("words") if p[4] == "B"][0][1]
            return max(0.0, y_riga - y_link)
        finally:
            campione.close()
    except Exception:
        return 0.0


def _link_della_pagina_doc(doc, pagina, scarto=None) -> list:
    """Collegamenti di una pagina (di un PDF o di un EPUB impaginato), letti allo stesso modo
    con ogni versione di PyMuPDF: (rettangolo come si vede la pagina, indirizzo esterno o None,
    (pagina, x, y) di arrivo o None)"""
    risultato = []
    if scarto is None:
        scarto = _scarto_destinazioni(doc)
    link = pagina.first_link
    while link:
        try:
            r, uri = fitz.Rect(link.rect), link.uri or ""
            if link.is_external:
                if uri:
                    risultato.append((r, uri, None))
            elif uri:
                trovato = doc.resolve_link(uri)
                n = trovato[0]
                if isinstance(n, (tuple, list)):       # (capitolo, pagina)
                    n = doc.page_number_from_location(n)
                if 0 <= n < doc.page_count:
                    x, y = (float(v) if v == v else 0.0 for v in trovato[1:3])    # NaN -> 0
                    risultato.append((r, None, (int(n), x, y + scarto)))
        except Exception:
            pass
        link = link.next
    return risultato


def _ricopia_link_epub(epub, pdf, dx: float, dy: float) -> None:
    """Mette nel PDF i collegamenti (interni, note, indirizzi web) dell'EPUB impaginato.
    convert_to_pdf() di molte versioni di PyMuPDF li perde. dx, dy = margini aggiunti."""
    scarto = _scarto_destinazioni(epub)
    for i in range(min(epub.page_count, pdf.page_count)):
        pagina = pdf[i]
        for vecchio in pagina.get_links():
            pagina.delete_link(vecchio)
        for r, uri, meta in _link_della_pagina_doc(epub, epub[i], scarto):
            r = fitz.Rect(r.x0 + dx, r.y0 + dy, r.x1 + dx, r.y1 + dy)
            if r.is_empty or r.width < 0.5:
                continue
            r = (r * pagina.derotation_matrix).normalize()
            if uri is not None:
                nuovo = {"kind": fitz.LINK_URI, "from": r, "uri": uri}
            else:
                nuovo = {"kind": fitz.LINK_GOTO, "from": r, "page": meta[0],
                         "to": fitz.Point(meta[1] + dx, meta[2] + dy), "zoom": 0}
            pagina.insert_link(nuovo)


def _impagina_epub(doc) -> list:
    """Impagina l'EPUB aperto in `doc`; restituisce i margini (sin., alto, destra, basso, in
    punti) da aggiungere alla pagina del PDF"""
    pagina_rect = fitz.paper_rect(Config.EPUB_FORMATO_PAGINA)
    larg, alt = pagina_rect.width, pagina_rect.height
    cm = 72.0 / 2.54
    obiettivo = (max(0.0, float(Config.EPUB_MARGINE_LATI_CM)) * cm,    # sinistra
                 max(0.0, float(Config.EPUB_MARGINE_ALTO_CM)) * cm,    # alto
                 max(0.0, float(Config.EPUB_MARGINE_LATI_CM)) * cm,    # destra
                 max(0.0, float(Config.EPUB_MARGINE_BASSO_CM)) * cm)   # basso
    # 1) impaginazione di prova su tutta la pagina: misura i margini che l'EPUB ha gia'
    doc.layout(rect=fitz.Rect(0, 0, larg, alt), fontsize=Config.EPUB_CORPO_PT)
    esistenti = _misura_margini_epub(doc, larg, alt)
    # 2) si aggiunge solo cio' che manca per arrivare ai margini voluti
    manca = [min(max(0.0, o - e), (larg if i % 2 == 0 else alt) / 4)
             for i, (o, e) in enumerate(zip(obiettivo, esistenti))]
    # 3) il testo si impagina in una pagina piu' piccola
    doc.layout(rect=fitz.Rect(0, 0, larg - manca[0] - manca[2], alt - manca[1] - manca[3]),
               fontsize=Config.EPUB_CORPO_PT)
    return manca


def _ripara_link_in_cache(sorgente: Path, destinazione: Path) -> None:
    """PDF convertiti da una versione precedente, senza collegamenti: li aggiunge conservando
    evidenziazioni, segnalibri e testo aggiunto gia' salvati nel file"""
    segno = destinazione.parent / "link.ok"
    if segno.exists():
        return
    epub = pdf = None
    temporaneo = str(destinazione) + ".tmp"
    try:
        pdf = fitz.open(str(destinazione))
        if not any(p.first_link for p in pdf):
            epub = fitz.open(str(sorgente))
            manca = _impagina_epub(epub)
            if epub.page_count == pdf.page_count and any(p.first_link for p in epub):
                _ricopia_link_epub(epub, pdf, manca[0], manca[1])
                # il file viene riscritto: "base" (per tornare all'originale troncando le
                # aggiunte) non vale piu'
                nome = Config.NOME_ALLEGATO_RACCOLTA
                if nome in pdf.embfile_names():
                    contenuto = json.loads(pdf.embfile_get(nome).decode("utf-8"))
                    if contenuto.pop("base", None) is not None:
                        pdf.embfile_upd(nome, json.dumps(contenuto, ensure_ascii=False).encode("utf-8"))
                pdf.save(temporaneo, garbage=0, deflate=True)
                pdf.close()
                pdf = None
                os.replace(temporaneo, destinazione)
        segno.write_text("1", encoding="utf-8")
    except Exception:
        traceback.print_exc()         # si apre comunque il PDF gia' in cache
    finally:
        for d in (epub, pdf):
            if d is not None:
                d.close()
        if os.path.exists(temporaneo):
            os.remove(temporaneo)


class ConversioneEpubFallita(Exception):
    pass


def converti_epub_in_pdf(percorso_epub: str) -> str:
    """Impagina l'EPUB con PyMuPDF e lo salva come PDF nella cartella di cache.
    Restituisce il percorso del PDF. Se l'EPUB non e' cambiato (percorso, data,
    dimensione, formato e corpo del carattere) si riusa il PDF gia' fatto: cosi'
    le evidenziazioni salvate al suo interno si ritrovano a ogni apertura."""
    if fitz is None:
        raise ConversioneEpubFallita("PyMuPDF non e' installato")
    sorgente = Path(percorso_epub)
    try:
        st = sorgente.stat()
    except OSError as e:
        raise ConversioneEpubFallita(str(e))
    firma = "|".join([str(sorgente.resolve()), str(st.st_mtime_ns), str(st.st_size),
                      Config.EPUB_FORMATO_PAGINA, str(Config.EPUB_CORPO_PT),
                      f"margini{Config.EPUB_MARGINE_LATI_CM:g}-{Config.EPUB_MARGINE_ALTO_CM:g}-{Config.EPUB_MARGINE_BASSO_CM:g}-v2"])
    cartella = _cartella_dati() / Config.EPUB_CARTELLA_CACHE / hashlib.sha1(
        firma.encode("utf-8")).hexdigest()[:16]
    destinazione = cartella / (sorgente.stem + ".pdf")
    if destinazione.exists():
        _ripara_link_in_cache(sorgente, destinazione)
        return str(destinazione)
    doc = None
    try:
        cartella.mkdir(parents=True, exist_ok=True)
        doc = fitz.open(str(sorgente))
        if not doc.is_reflowable:
            raise ConversioneEpubFallita("il file non e' un EPUB impaginabile")
        manca = _impagina_epub(doc)    # la pagina del PDF viene poi riallargata della stessa misura
        pdf = fitz.open("pdf", doc.convert_to_pdf())
        if any(m > 0.01 for m in manca):
            for pagina_pdf in pdf:
                mb = pagina_pdf.mediabox
                pagina_pdf.set_mediabox(fitz.Rect(mb.x0 - manca[0], mb.y0 - manca[3],
                                                  mb.x1 + manca[2], mb.y1 + manca[1]))  # y del mediabox: verso del PDF
        _ricopia_link_epub(doc, pdf, manca[0], manca[1])
        try:
            toc = doc.get_toc()           # l'indice (capitoli) dell'EPUB diventa quello del PDF
            if toc:
                pdf.set_toc(toc)
        except Exception:
            pass
        temporaneo = str(destinazione) + ".tmp"
        pdf.save(temporaneo, garbage=3, deflate=True)
        pdf.close()
        os.replace(temporaneo, destinazione)
        (cartella / "link.ok").write_text("1", encoding="utf-8")
        return str(destinazione)
    except ConversioneEpubFallita:
        raise
    except Exception as e:
        raise ConversioneEpubFallita(str(e))
    finally:
        if doc is not None:
            doc.close()


# ============================================================================
# ESPORTAZIONE IN EPUB (testo scorrevole, con indice e collegamenti)
# ============================================================================
_XML_VIETATI = re.compile("[^\t\n\r\x20-퟿-�\U00010000-\U0010ffff]")


def _xml(testo: str) -> str:
    return html_lib.escape(_XML_VIETATI.sub("", testo), quote=True)


def _paragrafi_pagina(pagina, link: list, usati: set) -> list:
    """Elementi della pagina in ordine di lettura. Un paragrafo e' un dizionario con le righe
    (ciascuna: y e tratti [testo, stile, indice del link]); un'immagine ha i suoi byte.
    `link` ha i rettangoli nelle coordinate del testo (pagina non ruotata)."""
    def link_in(x, y):
        for k, l in enumerate(link):
            if l[0].x0 - 0.3 <= x <= l[0].x1 + 0.3 and l[0].y0 - 0.3 <= y <= l[0].y1 + 0.3:
                usati.add(k)
                return k
        return None

    bandiere = fitz.TEXT_PRESERVE_IMAGES | fitz.TEXT_MEDIABOX_CLIP
    elementi = []
    for blocco in pagina.get_text("rawdict", flags=bandiere)["blocks"]:
        x0, y0, x1, y1 = blocco["bbox"]
        if blocco["type"] == 1:
            if x1 - x0 < 8 or y1 - y0 < 8:
                continue
            dati, est = blocco.get("image"), (blocco.get("ext") or "").lower()
            try:
                if est not in ("png", "jpg", "jpeg", "gif"):
                    pm = fitz.Pixmap(dati)
                    if pm.colorspace is None or pm.colorspace.n > 3:
                        pm = fitz.Pixmap(fitz.csRGB, pm)
                    dati, est = pm.tobytes("png"), "png"
            except Exception:
                continue
            elementi.append({"immagine": dati, "est": "jpg" if est == "jpeg" else est,
                             "y": y0, "link": link_in((x0 + x1) / 2, (y0 + y1) / 2),
                             "larghezza": min(100, round(100 * (x1 - x0) / pagina.rect.width * 1.4))})
            continue
        corrente, prima = None, None
        for riga in blocco["lines"]:
            tratti, corpo = [], 0.0
            for sp in riga["spans"]:
                nome = sp.get("font", "").lower()
                bandiera = sp.get("flags", 0)
                stile = (("b" if bandiera & 16 or "bold" in nome else "")
                         + ("i" if bandiera & 2 or "italic" in nome or "oblique" in nome else "")
                         + ("s" if bandiera & 1 else ""))
                for ch in sp.get("chars", []):
                    cx0, cy0, cx1, cy1 = ch["bbox"]
                    k = link_in((cx0 + cx1) / 2, (cy0 + cy1) / 2)
                    if tratti and tratti[-1][1:] == [stile, k]:
                        tratti[-1][0] += ch["c"]
                    else:
                        tratti.append([ch["c"], stile, k])
                if sp.get("chars"):
                    corpo = max(corpo, sp.get("size", 0.0))
            testo = "".join(t[0] for t in tratti).strip()
            if not testo:
                continue
            rx0, ry0, rx1, ry1 = riga["bbox"]
            # numero di pagina isolato in testa o in calce: non fa parte del testo
            margine = ry1 < pagina.rect.height * 0.09 or ry0 > pagina.rect.height * 0.91
            if (margine and all(t[2] is None for t in tratti)
                    and re.fullmatch(r"(pag\.?\s*)?[-–—]?\s*\d{1,4}(\s*(di|/)\s*\d{1,4})?\s*[-–—]?",
                                     testo, re.I)):
                continue
            nuovo = corrente is None or (
                # riga precedente chiusa e corta, rientro, o salto/cambio di corpo
                (prima["x1"] < x1 - (x1 - x0) * 0.12 and prima["testo"][-1] in ".:;!?»”\")")
                or (rx0 - x0 > corpo * 0.9 and prima["x0"] - x0 < corpo * 0.5)
                or ry0 - prima["y1"] > corpo * 0.8 or abs(corpo - prima["corpo"]) > 1.2)
            if nuovo:
                corrente = {"righe": [], "corpo": corpo, "y": ry0}
                elementi.append(corrente)
            corrente["righe"].append({"y0": ry0, "y1": ry1, "tratti": tratti})
            prima = {"x0": rx0, "x1": rx1, "y1": ry1, "corpo": corpo, "testo": testo}
    return elementi


def esporta_pdf_in_epub(doc, destinazione: str, titolo: str) -> dict:
    """Scrive `doc` come EPUB 3. I collegamenti interni diventano rimandi alla riga di arrivo,
    quelli esterni restano indirizzi. Restituisce i conteggi per l'utente."""
    import zipfile
    if getattr(doc, "needs_pass", False):
        raise ValueError("il documento è protetto da password")
    n = doc.page_count
    elenco_link, pagine, usati_per_pagina = [], [], []
    senza_testo = 0
    for i in range(n):
        pagina = doc[i]
        link = [((r * pagina.derotation_matrix).normalize(), uri, meta)
                for r, uri, meta in _link_della_pagina_doc(doc, pagina)]
        usati = set()
        # il testo scritto con «T Testo» si aggiunge a parte: qui lo si nasconde, se no
        # verrebbe letto anche insieme al testo della pagina (doppione)
        aggiunti = [(a, a.flags) for a in annotazioni_testo_aggiunto(pagina)]
        for a, flags in aggiunti:
            a.set_flags(flags | fitz.PDF_ANNOT_IS_HIDDEN)
        try:
            elementi = _paragrafi_pagina(pagina, link, usati)
        finally:
            for a, flags in aggiunti:
                a.set_flags(flags)
        if not any("righe" in e for e in elementi):
            senza_testo += 1
            if not elementi:          # solo disegni vettoriali o scansione non riconosciuta
                if pagina.get_drawings() or pagina.get_images():
                    elementi = [{"immagine": pagina.get_pixmap(dpi=110).tobytes("png"),
                                 "est": "png", "y": 0.0, "link": None, "larghezza": 100}]
        for a in annotazioni_testo_aggiunto(pagina):      # testo scritto con «T Testo»
            testo = a.info.get("content", "")
            if testo.strip():
                elementi.append({"righe": [{"y0": a.rect.y0 + j, "y1": a.rect.y0 + j + 1,
                                            "tratti": [[t, "", None]]}
                                           for j, t in enumerate(testo.split("\n"))],
                                 "corpo": 0.0, "y": a.rect.y0, "aggiunto": True})
                k = next((j for j, e in enumerate(elementi[:-1]) if e["y"] > a.rect.y0), None)
                if k is not None:
                    elementi.insert(k, elementi.pop())
        pagine.append(elementi)
        elenco_link.append(link)
        usati_per_pagina.append(usati)

    # Collegamenti su zone senza testo ne' immagini: restano come voce a se'
    for i, link in enumerate(elenco_link):
        for k, (r, uri, meta) in enumerate(link):
            if k not in usati_per_pagina[i] and r.width >= 0.5:
                testo = uri or f"Vai a pagina {meta[0] + 1}"
                pagine[i].append({"righe": [{"y0": r.y0, "y1": r.y1, "tratti": [[testo, "", k]]}],
                                  "corpo": 0.0, "y": r.y0})

    # Punti di arrivo (collegamenti e indice)
    ancore = {}                      # pagina -> {y: id}

    def ancora(p, y):
        return ancore.setdefault(p, {}).setdefault(round(y, 1), f"a{p + 1}_{len(ancore.get(p, {}))}")

    href_link = {}
    for i, link in enumerate(elenco_link):
        for k, (r, uri, meta) in enumerate(link):
            href_link[(i, k)] = uri if uri is not None else (meta[0], ancora(meta[0], meta[2]))
    indice = []
    for voce in doc.get_toc(simple=False):
        livello, nome, num = voce[0], voce[1], voce[2] - 1
        if 0 <= num < n:
            punto = voce[3].get("to") if len(voce) > 3 else None
            indice.append((livello, nome, num, ancora(num, punto.y if punto else 0.0)))

    # Un file per capitolo (voci di primo livello); altrimenti ogni 20 pagine
    inizi = sorted({0} | {v[2] for v in indice if v[0] == 1})
    if len(inizi) < 2:
        inizi = list(range(0, n, 20))
    file_di_pagina = {}
    for i in range(n):
        file_di_pagina[i] = f"c{bisect_right(inizi, i):04d}.xhtml"

    corpi = sorted(e["corpo"] for pg in pagine for e in pg if "righe" in e and e["corpo"]
                   for r in e["righe"])
    corpo_base = corpi[len(corpi) // 2] if corpi else 12.0

    # Unisce i paragrafi spezzati dal cambio di pagina o di blocco
    sequenza, precedente = [], None
    for i, elementi in enumerate(pagine):
        # ancore: alla prima riga che finisce sotto il punto di arrivo
        righe = [r for e in elementi for r in (e.get("righe") or [e])]
        for y, nome in sorted(ancore.get(i, {}).items()):
            sotto = [r for r in righe if r.get("y1", r.get("y", 0) + 1) > y + 1]
            scelta = min(sotto, key=lambda r: r.get("y1", r.get("y", 0))) if sotto else (
                righe[-1] if righe else None)
            if scelta is None:           # pagina vuota
                scelta = {"y": y, "vuoto": True}
                elementi.append(scelta)
                righe.append(scelta)
            scelta.setdefault("ancore", []).append(nome)
        for e in elementi:
            if "righe" in e:
                for r in e["righe"]:
                    r["tratti"] = [[t, st, None if k is None else (i, k)] for t, st, k in r["tratti"]]
            elif e.get("link") is not None:
                e["link"] = (i, e["link"])
            e["file"] = file_di_pagina[i]
            if (precedente is not None and "righe" in e and not e.get("aggiunto")
                    and e["file"] == precedente["file"] and abs(e["corpo"] - precedente["corpo"]) < 0.6):
                fine = "".join(t[0] for t in precedente["righe"][-1]["tratti"]).rstrip()
                inizio = "".join(t[0] for t in e["righe"][0]["tratti"]).lstrip()
                if fine and inizio and fine[-1] not in ".:;!?»”\")" and inizio[0].islower():
                    precedente["righe"].extend(e["righe"])
                    continue
            sequenza.append(e)
            precedente = e if "righe" in e and not e.get("aggiunto") else None

    dove = {nome: e["file"] for e in sequenza for r in (e.get("righe") or [e])
            for nome in r.get("ancore", [])}
    conta = {"link": 0, "persi": 0}

    def apri_link(chiave, file_corrente):
        meta = href_link.get(chiave)
        if isinstance(meta, str):
            conta["link"] += 1
            return f'<a href="{_xml(meta)}">'
        if meta and meta[1] in dove:
            conta["link"] += 1
            f = "" if dove[meta[1]] == file_corrente else dove[meta[1]]
            return f'<a href="{f}#{meta[1]}">'
        conta["persi"] += 1
        return ""

    def segni(el):
        return "".join(f'<span id="{a}"></span>' for a in el.get("ancore", []))

    capitoli, immagini = {}, {}
    for e in sequenza:
        nome_file = e["file"]
        uscita = capitoli.setdefault(nome_file, [])
        if "immagine" in e:
            chiave = hashlib.sha1(e["immagine"]).hexdigest()[:12]
            img = f"img_{chiave}.{e['est']}"
            immagini[img] = e["immagine"]
            tag = f'<img src="{img}" alt="" style="width:{e["larghezza"]}%"/>'
            if e["link"] is not None:
                a = apri_link(e["link"], nome_file)
                tag = a + tag + ("</a>" if a else "")
            uscita.append(f'<div class="fig">{segni(e)}{tag}</div>')
            continue
        if e.get("vuoto"):
            uscita.append(f"<div>{segni(e)}</div>")
            continue
        tratti = []                                  # [testo, stile, link, ancore]
        for j, riga in enumerate(e["righe"]):
            nuovi = [list(t) for t in riga["tratti"]]
            if j and tratti:
                ultimo = tratti[-1][0].rstrip()
                primo = nuovi[0][0].lstrip()
                if (len(ultimo) > 2 and ultimo[-1] in "-­" and ultimo[-2].isalpha()
                        and primo[:1].islower()):
                    tratti[-1][0] = ultimo[:-1]      # parola spezzata a fine riga
                elif e.get("aggiunto"):
                    tratti.append(["\n", "", None, []])
                else:
                    tratti[-1][0] = ultimo
                    stesso = tratti[-1][2] if tratti[-1][2] == nuovi[0][2] else None
                    if stesso is None and tratti[-1][2] is not None and nuovi[0][2] is not None:
                        if href_link.get(tratti[-1][2]) == href_link.get(nuovi[0][2]):
                            nuovi[0][2] = stesso = tratti[-1][2]   # stesso link su due righe
                    tratti.append([" ", "", stesso, []])
            for k, t in enumerate(nuovi):
                tratti.append(t + [riga.get("ancore", []) if k == 0 else []])
        parti, aperto = [], None
        chiudi = False
        for testo, stile, link, segnaposti in tratti:
            if link != aperto or segnaposti:
                if chiudi:
                    parti.append("</a>")
                parti.extend(f'<span id="{a}"></span>' for a in segnaposti)
                chiudi = False
                if link is not None:
                    a = apri_link(link, nome_file)
                    if a:
                        parti.append(a)
                        chiudi = True
                        if link == aperto:       # riaperto dopo un'ancora: e' sempre lo stesso
                            conta["link"] -= 1
                aperto = link
            h = _xml(testo).replace("\n", "<br/>")
            for segno, tag in (("s", "sup"), ("i", "em"), ("b", "strong")):
                if segno in stile and h.strip():
                    h = f"<{tag}>{h}</{tag}>"
            parti.append(h)
        if chiudi:
            parti.append("</a>")
        lunghezza = sum(len(t[0]) for t in tratti)
        tag = "h2" if e["corpo"] >= corpo_base * 1.15 and lunghezza < 200 else "p"
        uscita.append(f"<{tag}>{''.join(parti).strip()}</{tag}>")

    nomi = sorted(capitoli) or ["c0001.xhtml"]

    def xhtml(corpo, nome):
        return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
                '<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" '
                f'lang="it" xml:lang="it"><head><title>{_xml(nome)}</title>'
                '<link rel="stylesheet" type="text/css" href="stile.css"/></head>'
                f'<body>\n{corpo}\n</body></html>')

    voci = [(liv, nome, f"{dove[a]}#{a}") for liv, nome, _, a in indice if a in dove]
    if not voci:
        voci = [(1, titolo if len(nomi) == 1 else f"Parte {j + 1}", f) for j, f in enumerate(nomi)]
    albero, pila = [], []
    for liv, nome, href in voci:
        nodo = (nome, href, [])
        while pila and pila[-1][0] >= liv:
            pila.pop()
        (pila[-1][1][2] if pila else albero).append(nodo)
        pila.append((liv, nodo))

    def lista(nodi):
        return "<ol>" + "".join(f'<li><a href="{h}">{_xml(t)}</a>{lista(f) if f else ""}</li>'
                                for t, h, f in nodi) + "</ol>"

    conteggio = [0]

    def punti(nodi):
        out = ""
        for t, h, f in nodi:
            conteggio[0] += 1
            out += (f'<navPoint id="n{conteggio[0]}" playOrder="{conteggio[0]}"><navLabel><text>'
                    f'{_xml(t)}</text></navLabel><content src="{h}"/>{punti(f)}</navPoint>')
        return out

    uid = "urn:uuid:" + str(uuid.uuid4())
    tipi = {"png": "image/png", "jpg": "image/jpeg", "gif": "image/gif"}
    manifesto = "".join(f'<item id="x{j}" href="{f}" media-type="application/xhtml+xml"/>'
                        for j, f in enumerate(nomi))
    manifesto += "".join(f'<item id="i{j}" href="{f}" media-type="{tipi[f.rsplit(".", 1)[1]]}"/>'
                         for j, f in enumerate(sorted(immagini)))
    autore = (doc.metadata or {}).get("author") or ""
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">'
           '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">'
           f'<dc:identifier id="uid">{uid}</dc:identifier><dc:title>{_xml(titolo)}</dc:title>'
           + (f'<dc:creator>{_xml(autore)}</dc:creator>' if autore else '')
           + '<dc:language>it</dc:language>'
           f'<meta property="dcterms:modified">{time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}</meta>'
           '</metadata><manifest>'
           '<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>'
           '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>'
           '<item id="css" href="stile.css" media-type="text/css"/>'
           f'{manifesto}</manifest><spine toc="ncx">'
           + "".join(f'<itemref idref="x{j}"/>' for j in range(len(nomi)))
           + '</spine></package>')
    ncx = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1"><head>'
           f'<meta name="dtb:uid" content="{uid}"/></head><docTitle><text>{_xml(titolo)}</text>'
           f'</docTitle><navMap>{punti(albero)}</navMap></ncx>')

    temporaneo = destinazione + ".tmp"
    try:
        with zipfile.ZipFile(temporaneo, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr("mimetype", "application/epub+zip", compress_type=zipfile.ZIP_STORED)
            z.writestr("META-INF/container.xml",
                       '<?xml version="1.0"?><container version="1.0" '
                       'xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles>'
                       '<rootfile full-path="OEBPS/content.opf" '
                       'media-type="application/oebps-package+xml"/></rootfiles></container>')
            z.writestr("OEBPS/content.opf", opf)
            z.writestr("OEBPS/toc.ncx", ncx)
            z.writestr("OEBPS/nav.xhtml", xhtml(
                f'<nav epub:type="toc"><h1>Indice</h1>{lista(albero)}</nav>', "Indice"))
            z.writestr("OEBPS/stile.css",
                       "p{margin:0 0 .6em;text-align:justify} h2{font-size:1.25em} "
                       ".fig{text-align:center;margin:.6em 0} img{max-width:100%}")
            for nome in nomi:
                z.writestr("OEBPS/" + nome, xhtml("\n".join(capitoli.get(nome, [])), titolo))
            for nome, dati in immagini.items():
                z.writestr("OEBPS/" + nome, dati)
        os.replace(temporaneo, destinazione)
    finally:
        if os.path.exists(temporaneo):
            os.remove(temporaneo)
    conta["senza_testo"] = senza_testo
    return conta


class ConversioneDocumentoFallita(Exception):
    pass


def _trova_soffice() -> Optional[str]:
    """Percorso dell'eseguibile di LibreOffice (None se non installato)"""
    for nome in ("soffice", "libreoffice", "soffice.exe"):
        trovato = shutil.which(nome)
        if trovato:
            return trovato
    candidati = []
    if IS_WINDOWS:
        for base in (os.environ.get("ProgramFiles"), os.environ.get("ProgramFiles(x86)"),
                     r"C:\Program Files", r"C:\Program Files (x86)"):
            if base:
                candidati.append(os.path.join(base, "LibreOffice", "program", "soffice.exe"))
    elif sys.platform == "darwin":
        candidati.append("/Applications/LibreOffice.app/Contents/MacOS/soffice")
    for c in candidati:
        if os.path.isfile(c):
            return c
    return None


def converti_documento_in_pdf(percorso_doc: str) -> str:
    """Converte un documento (.odt/.docx/.doc...) in PDF con LibreOffice e lo
    tiene nella cartella di cache; si rifa' solo se il file cambia (percorso,
    data, dimensione): cosi' le evidenziazioni salvate nel PDF si ritrovano."""
    sorgente = Path(percorso_doc)
    try:
        st = sorgente.stat()
    except OSError as e:
        raise ConversioneDocumentoFallita(str(e))
    firma = "|".join([str(sorgente.resolve()), str(st.st_mtime_ns), str(st.st_size)])
    cartella = _cartella_dati() / Config.DOC_CARTELLA_CACHE / hashlib.sha1(
        firma.encode("utf-8")).hexdigest()[:16]
    destinazione = cartella / (sorgente.stem + ".pdf")
    if destinazione.exists():
        return str(destinazione)
    soffice = _trova_soffice()
    if soffice is None:
        raise ConversioneDocumentoFallita(
            "LibreOffice non e' installato (serve per aprire .odt, .docx, .doc).\n"
            "Installalo da libreoffice.org e riprova.")
    try:
        cartella.mkdir(parents=True, exist_ok=True)
        profilo = _cartella_dati() / "profilo_libreoffice"   # profilo dedicato: non interferisce
        profilo.mkdir(parents=True, exist_ok=True)           # con un LibreOffice gia' aperto
        uscita = Path(tempfile.mkdtemp(prefix="doc2pdf_", dir=str(cartella)))
        comando = [soffice, f"-env:UserInstallation={profilo.resolve().as_uri()}",
                   "--headless", "--norestore", "--convert-to", "pdf:writer_pdf_Export",
                   "--outdir", str(uscita), str(sorgente)]
        flags = 0x08000000 if IS_WINDOWS else 0     # CREATE_NO_WINDOW
        try:
            ris = subprocess.run(comando, capture_output=True, text=True,
                                 timeout=Config.DOC_TIMEOUT_S, creationflags=flags)
        except subprocess.TimeoutExpired:
            raise ConversioneDocumentoFallita("la conversione ha impiegato troppo tempo")
        prodotti = list(uscita.glob("*.pdf"))
        if not prodotti:
            dettaglio = (ris.stderr or ris.stdout or "").strip()
            raise ConversioneDocumentoFallita(
                "LibreOffice non ha prodotto il PDF" + (f":\n{dettaglio}" if dettaglio else ""))
        os.replace(prodotti[0], destinazione)
        shutil.rmtree(uscita, ignore_errors=True)
        return str(destinazione)
    except ConversioneDocumentoFallita:
        shutil.rmtree(cartella, ignore_errors=True)
        raise
    except Exception as e:
        shutil.rmtree(cartella, ignore_errors=True)
        raise ConversioneDocumentoFallita(str(e))


def _gestore_eccezioni(tipo, valore, tb):
    """Con pythonw.exe (.pyw) non esiste console: gli errori andrebbero persi.
    Li scriviamo su file e li mostriamo in una finestra."""
    testo = "".join(traceback.format_exception(tipo, valore, tb))
    try:
        with open(_percorso_log(), "a", encoding="utf-8") as f:
            f.write(testo + "\n" + "-" * 70 + "\n")
    except Exception:
        pass
    try:
        from PyQt5.QtWidgets import QApplication as _QA, QMessageBox as _QM
        if _QA.instance() is not None:
            _QM.critical(None, "Errore imprevisto",
                         f"{valore}\n\nDettagli salvati in:\n{_percorso_log()}")
    except Exception:
        pass


sys.excepthook = _gestore_eccezioni

try:
    import pymupdf as fitz  # PyMuPDF recente (nome ufficiale)
except ImportError:
    try:
        import fitz  # PyMuPDF vecchio
    except ImportError:
        fitz = None

from PyQt5.QtWidgets import QAbstractItemDelegate
from PyQt5.QtWidgets import (
    QApplication, QWidget, QVBoxLayout, QHBoxLayout, QPushButton,
    QFileDialog, QMessageBox, QLabel, QScrollArea, QMenu, QSizePolicy,
    QTabWidget, QTabBar, QStackedWidget, QShortcut,
    QStyledItemDelegate, QStyle, QStyleOptionViewItem, QListView,
    QLineEdit, QProgressDialog, QDialog, QPlainTextEdit, QSpinBox, QComboBox,
    QFrame, QTextEdit, QInputDialog, QScrollBar, QColorDialog, QFontComboBox, QToolTip,
    QSlider, QCheckBox, QProgressBar
)
from PyQt5.QtGui import QPixmap, QImage, QPainter, QColor, QTextDocument, QTextOption, QTextCharFormat, QPageSize, QKeySequence, QDrag, QCursor, QMouseEvent, QDesktopServices, QIcon
from PyQt5.QtPrintSupport import QPrinter, QPrintDialog, QAbstractPrintDialog, QPrintEngine
from PyQt5.QtGui import QPageLayout
from PyQt5.QtGui import QFontMetrics
from PyQt5.QtCore import (Qt, QRect, QPoint, QMimeData, QSettings, QTimer, QUrl, QEvent,
                          QThread, pyqtSignal)
from PyQt5.QtWidgets import (QSplitter, QSplitterHandle, QListWidget, QListWidgetItem,
                             QAbstractItemView)
from PyQt5.QtGui import (QPainterPath, QPainterPathStroker, QBrush, QTextOption, QPalette, QPolygonF,
                         QPen, QTransform, QFont, QTextCursor, QTextBlockFormat)
from PyQt5.QtCore import QPointF, QRectF, QSize
from PyQt5.QtCore import QObject, QItemSelectionModel
from PyQt5.QtCore import QVariantAnimation, QEasingCurve, QAbstractAnimation, QElapsedTimer
from PyQt5.QtNetwork import QLocalServer, QLocalSocket


def _prepara_ambiente_ocr():
    """Rende Tesseract visibile anche quando non è stato aggiunto al PATH di Windows."""
    env = os.environ.copy()
    candidati = []
    if IS_WINDOWS:
        for base in (os.environ.get("ProgramFiles"), os.environ.get("ProgramFiles(x86)")):
            if base:
                candidati.append(os.path.join(base, "Tesseract-OCR"))
        # Percorsi comuni, incluso quello usato da alcune installazioni italiane.
        candidati.extend([
            r"C:\Program Files\Tesseract-OCR",
            r"C:\Program Files (x86)\Tesseract-OCR",
            r"C:\Programmi\Tesseract-OCR",
            r"C:\Programmi (x86)\Tesseract-OCR",
        ])
    trovato = shutil.which("tesseract", path=env.get("PATH", ""))
    if not trovato:
        for cartella in candidati:
            exe = os.path.join(cartella, "tesseract.exe" if IS_WINDOWS else "tesseract")
            if os.path.isfile(exe):
                env["PATH"] = cartella + os.pathsep + env.get("PATH", "")
                trovato = exe
                break
    return env, trovato


class LavoratoreDettaturaLocale(QThread):
    """Dettatura completamente offline tramite Vosk e microfono locale."""
    testo_pronto = pyqtSignal(str)
    stato = pyqtSignal(str)
    errore = pyqtSignal(str)

    def __init__(self, cartella_modello, parent=None):
        super().__init__(parent)
        self.cartella_modello = cartella_modello
        self._ferma = False

    def ferma(self):
        self._ferma = True

    def run(self):
        try:
            import json as _json
            import sounddevice as sd
            from vosk import Model, KaldiRecognizer
            self.stato.emit("Caricamento del modello vocale locale…")
            modello = Model(self.cartella_modello)
            riconoscitore = KaldiRecognizer(modello, 16000)
            self.stato.emit("Dettatura attiva: parla nel microfono. Premi ‘Termina dettatura’ per concludere.")
            with sd.RawInputStream(samplerate=16000, blocksize=4000, dtype='int16',
                                   channels=1) as stream:
                while not self._ferma:
                    dati, overflow = stream.read(4000)
                    if riconoscitore.AcceptWaveform(bytes(dati)):
                        risultato = _json.loads(riconoscitore.Result())
                        testo = (risultato.get("text") or "").strip()
                        if testo:
                            self.testo_pronto.emit(testo)
                risultato = _json.loads(riconoscitore.FinalResult())
                testo = (risultato.get("text") or "").strip()
                if testo:
                    self.testo_pronto.emit(testo)
            self.stato.emit("Dettatura terminata.")
        except Exception as e:
            self.errore.emit("Dettatura locale non disponibile. Verifica che siano installati i pacchetti ‘vosk’ e ‘sounddevice’, che il modello Vosk sia valido e che il microfono sia accessibile.\n\nDettagli: " + str(e))


class FinestraEditorOCR(QDialog):
    """Editor flottante con formattazione, caratteri nascosti e salvataggio TXT/HTML."""
    def __init__(self, testo: str, titolo: str, parent=None):
        super().__init__(parent, Qt.Tool)
        self._titolo_documento = titolo
        self.setWindowTitle("Correggi testo OCR — " + titolo)
        self.resize(1000, 740)
        self.setAttribute(Qt.WA_DeleteOnClose, True)
        layout = QVBoxLayout(self)
        layout.addWidget(QLabel(
            "Correggi il testo OCR. Puoi formattarlo e salvare come TXT oppure HTML (mantiene la formattazione)."))

        strumenti = QHBoxLayout()
        self.font_famiglia = QFontComboBox(self)
        self.font_famiglia.setToolTip("Tipo di carattere")
        self.font_famiglia.currentFontChanged.connect(self._imposta_font)
        strumenti.addWidget(self.font_famiglia, 2)

        self.font_dimensione = QSpinBox(self)
        self.font_dimensione.setRange(6, 96)
        self.font_dimensione.setValue(12)
        self.font_dimensione.setSuffix(" pt")
        self.font_dimensione.setToolTip("Dimensione del testo selezionato o del testo da digitare")
        self.font_dimensione.valueChanged.connect(self._imposta_dimensione)
        strumenti.addWidget(self.font_dimensione)

        self.btn_grassetto = QPushButton("B", self)
        self.btn_grassetto.setToolTip("Grassetto (Ctrl+B)")
        self.btn_grassetto.setCheckable(True)
        self.btn_grassetto.setStyleSheet("font-weight: bold")
        self.btn_grassetto.clicked.connect(self._grassetto)
        strumenti.addWidget(self.btn_grassetto)
        self.btn_corsivo = QPushButton("I", self)
        self.btn_corsivo.setToolTip("Corsivo (Ctrl+I)")
        self.btn_corsivo.setCheckable(True)
        self.btn_corsivo.setStyleSheet("font-style: italic")
        self.btn_corsivo.clicked.connect(self._corsivo)
        strumenti.addWidget(self.btn_corsivo)
        self.btn_sottolineato = QPushButton("U", self)
        self.btn_sottolineato.setToolTip("Sottolineato (Ctrl+U)")
        self.btn_sottolineato.setCheckable(True)
        self.btn_sottolineato.setStyleSheet("text-decoration: underline")
        self.btn_sottolineato.clicked.connect(self._sottolineato)
        strumenti.addWidget(self.btn_sottolineato)

        for etichetta, allineamento, descrizione in [
            ("⫷", Qt.AlignLeft, "Allinea a sinistra"),
            ("≡", Qt.AlignHCenter, "Centra il paragrafo"),
            ("⫸", Qt.AlignRight, "Allinea a destra"),
            ("☷", Qt.AlignJustify, "Giustifica il paragrafo")]:
            b = QPushButton(etichetta, self)
            b.setToolTip(descrizione)
            b.clicked.connect(lambda checked=False, a=allineamento: self.editor.setAlignment(a))
            strumenti.addWidget(b)

        self.btn_colore = QPushButton("A ▾", self)
        self.btn_colore.setToolTip("Colore del testo selezionato")
        self.btn_colore.clicked.connect(self._scegli_colore)
        strumenti.addWidget(self.btn_colore)

        self.btn_nascosti = QPushButton("¶ Mostra caratteri nascosti", self)
        self.btn_nascosti.setCheckable(True)
        self.btn_nascosti.setToolTip("Mostra/nasconde spazi, tabulazioni e separatori di paragrafo")
        self.btn_nascosti.toggled.connect(self._mostra_nascosti)
        strumenti.addWidget(self.btn_nascosti)
        layout.addLayout(strumenti)

        self.editor = QTextEdit(self)
        self.editor.setAcceptRichText(True)
        self.editor.setLineWrapMode(QTextEdit.WidgetWidth)
        self.editor.setPlainText(testo)
        self.editor.setFontPointSize(12)
        layout.addWidget(self.editor, 1)

        barra = QHBoxLayout()
        self.btn_dettatura = QPushButton("🎙 Dettatura locale")
        self.btn_dettatura.setToolTip("Detta usando un modello vocale installato sul computer: nessun accesso a Internet")
        self.btn_dettatura.clicked.connect(self._attiva_dettatura_locale)
        barra.addWidget(self.btn_dettatura)
        self.btn_salva = QPushButton("Salva testo…")
        self.btn_salva.clicked.connect(self.salva_testo)
        barra.addWidget(self.btn_salva)
        barra.addStretch(1)
        self.btn_chiudi = QPushButton("Chiudi")
        self.btn_chiudi.clicked.connect(self.close)
        barra.addWidget(self.btn_chiudi)
        layout.addLayout(barra)

    def _formato_corrente(self):
        return self.editor.textCursor().charFormat()

    def _applica_formato(self, formato):
        cursore = self.editor.textCursor()
        cursore.mergeCharFormat(formato)
        self.editor.mergeCurrentCharFormat(formato)
        self.editor.setFocus()

    def _imposta_font(self, font):
        fmt = QTextCharFormat()
        fmt.setFontFamily(font.family())
        self._applica_formato(fmt)

    def _imposta_dimensione(self, dimensione):
        fmt = QTextCharFormat()
        fmt.setFontPointSize(float(dimensione))
        self._applica_formato(fmt)

    def _grassetto(self, attivo):
        fmt = QTextCharFormat()
        fmt.setFontWeight(QFont.Bold if attivo else QFont.Normal)
        self._applica_formato(fmt)

    def _corsivo(self, attivo):
        fmt = QTextCharFormat()
        fmt.setFontItalic(attivo)
        self._applica_formato(fmt)

    def _sottolineato(self, attivo):
        fmt = QTextCharFormat()
        fmt.setFontUnderline(attivo)
        self._applica_formato(fmt)

    def _scegli_colore(self):
        colore = QColorDialog.getColor(self.editor.textColor(), self, "Scegli colore testo")
        if colore.isValid():
            fmt = QTextCharFormat()
            fmt.setForeground(colore)
            self._applica_formato(fmt)
            self.btn_colore.setStyleSheet("color: " + colore.name())

    def _mostra_nascosti(self, attivo):
        opzione = self.editor.document().defaultTextOption()
        flags = opzione.flags()
        flag_spazi = getattr(QTextOption, "ShowTabsAndSpaces", None)
        flag_separatori = getattr(QTextOption, "ShowLineAndParagraphSeparators", None)
        if attivo:
            if flag_spazi is not None:
                flags |= flag_spazi
            if flag_separatori is not None:
                flags |= flag_separatori
            self.btn_nascosti.setText("¶ Nascondi caratteri nascosti")
        else:
            if flag_spazi is not None:
                flags &= ~flag_spazi
            if flag_separatori is not None:
                flags &= ~flag_separatori
            self.btn_nascosti.setText("¶ Mostra caratteri nascosti")
        opzione.setFlags(flags)
        self.editor.document().setDefaultTextOption(opzione)
        self.editor.viewport().update()

    def _attiva_dettatura_locale(self):
        lavoratore = getattr(self, "_lavoratore_dettatura", None)
        if lavoratore is not None and lavoratore.isRunning():
            self.btn_dettatura.setText("⏳ Termino…")
            self.btn_dettatura.setEnabled(False)
            lavoratore.ferma()
            return
        cartella = getattr(self, "_cartella_modello_vosk", "")
        if not cartella or not os.path.isdir(cartella):
            QMessageBox.information(
                self, "Configurazione dettatura locale",
                "La dettatura funziona interamente offline con Vosk.\n\n"
                "Prima occorre installare localmente i pacchetti Python ‘vosk’ e ‘sounddevice’ "
                "e scaricare manualmente un modello Vosk per la lingua desiderata. "
                "Scegli qui la cartella del modello già presente sul computer.\n\n"
                "Questa funzione non scarica nulla e non si collega a Internet.")
            cartella = QFileDialog.getExistingDirectory(
                self, "Seleziona la cartella del modello Vosk locale", str(Path.home()))
            if not cartella:
                return
            self._cartella_modello_vosk = cartella
        self._lavoratore_dettatura = LavoratoreDettaturaLocale(cartella, self)
        self._lavoratore_dettatura.testo_pronto.connect(self._inserisci_testo_dettato)
        self._lavoratore_dettatura.stato.connect(self._stato_dettatura)
        self._lavoratore_dettatura.errore.connect(self._errore_dettatura)
        self._lavoratore_dettatura.finished.connect(self._dettatura_terminata)
        self.btn_dettatura.setText("⏹ Termina dettatura")
        self._lavoratore_dettatura.start()

    def _inserisci_testo_dettato(self, testo):
        cursore = self.editor.textCursor()
        cursore.movePosition(QTextCursor.End)
        # Aggiunge il riconoscimento senza alterare la formattazione già presente.
        prefisso = " " if self.editor.toPlainText().strip() else ""
        cursore.insertText(prefisso + testo)
        self.editor.setTextCursor(cursore)
        self.editor.ensureCursorVisible()

    def _stato_dettatura(self, messaggio):
        self.btn_dettatura.setToolTip(messaggio)

    def _errore_dettatura(self, messaggio):
        QMessageBox.warning(self, "Dettatura locale", messaggio)

    def _dettatura_terminata(self):
        self.btn_dettatura.setEnabled(True)
        self.btn_dettatura.setText("🎙 Dettatura locale")

    def closeEvent(self, evento):
        lavoratore = getattr(self, "_lavoratore_dettatura", None)
        if lavoratore is not None and lavoratore.isRunning():
            lavoratore.ferma()
            lavoratore.wait(2500)
        super().closeEvent(evento)

    def salva_testo(self):
        suggerito = self._titolo_documento
        percorso, filtro = QFileDialog.getSaveFileName(
            self, "Salva testo riconosciuto", suggerito,
            "Testo semplice UTF-8 (*.txt);;Documento HTML con formattazione (*.html)")
        if not percorso:
            return
        try:
            if filtro.startswith("Documento HTML") or percorso.lower().endswith((".html", ".htm")):
                if not percorso.lower().endswith((".html", ".htm")):
                    percorso += ".html"
                contenuto = self.editor.document().toHtml()
                with open(percorso, "w", encoding="utf-8", newline="") as f:
                    f.write(contenuto)
            else:
                if not percorso.lower().endswith(".txt"):
                    percorso += ".txt"
                with open(percorso, "w", encoding="utf-8-sig", newline="") as f:
                    f.write(self.editor.toPlainText())
            QMessageBox.information(self, "Testo salvato", f"Testo salvato in:\n{percorso}")
        except OSError as e:
            QMessageBox.critical(self, "Errore di salvataggio", f"Impossibile salvare il testo:\n{e}")


class LavoratoreOCR(QThread):
    """Crea una copia PDF ricercabile usando OCRmyPDF, senza modificare l'originale."""
    terminato = pyqtSignal(bool, str, str)  # successo, percorso output, messaggio

    def __init__(self, sorgente: str, destinazione: str, lingue: str = "ita+eng", parent=None):
        super().__init__(parent)
        self.sorgente = sorgente
        self.destinazione = destinazione
        self.lingue = lingue

    def run(self):
        env, tesseract = _prepara_ambiente_ocr()
        if not tesseract:
            self.terminato.emit(
                False, "",
                "Non trovo tesseract.exe. Installa Tesseract OCR oppure aggiungi la sua cartella al PATH. "
                "Percorso tipico: C:\\Programmi\\Tesseract-OCR")
            return

        # Preferisce l'eseguibile OCRmyPDF nel PATH; in alternativa usa il modulo
        # installato nello stesso interprete Python che esegue il lettore.
        eseguibile = shutil.which("ocrmypdf", path=env.get("PATH", ""))
        if eseguibile:
            prefisso = [eseguibile]
        else:
            prefisso = [sys.executable, "-m", "ocrmypdf"]

        # Controlla prima che i modelli linguistici richiesti siano effettivamente disponibili.
        try:
            lingue_result = subprocess.run(
                [tesseract, "--list-langs"], capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=20, env=env)
            lingue_disponibili = set(re.findall(r"(?m)^\s*([a-z]{3})\s*$", 
                                               (lingue_result.stdout or "") + "\n" +
                                               (lingue_result.stderr or "")))
            richieste = set(self.lingue.split("+"))
            mancanti = sorted(richieste - lingue_disponibili)
            if mancanti:
                self.terminato.emit(
                    False, "",
                    "Tesseract è installato, ma mancano i modelli linguistici: " + ", ".join(mancanti) +
                    ". Scarica i file .traineddata e copiali nella cartella tessdata di Tesseract.")
                return
        except Exception as e:
            self.terminato.emit(False, "", f"Non riesco a verificare Tesseract: {e}")
            return

        comando = prefisso + ["--skip-text", "--deskew", "--rotate-pages",
                              "--output-type", "pdf", "-l", self.lingue,
                              self.sorgente, self.destinazione]
        try:
            risultato = subprocess.run(comando, capture_output=True, text=True,
                                       encoding="utf-8", errors="replace", timeout=3600, env=env)
            if risultato.returncode == 0 and os.path.isfile(self.destinazione):
                self.terminato.emit(True, self.destinazione,
                                    "OCR completato: il PDF ricercabile è stato creato.")
            else:
                messaggio = (risultato.stderr or risultato.stdout or
                             f"OCRmyPDF ha restituito il codice {risultato.returncode}").strip()
                if "No module named ocrmypdf" in messaggio:
                    messaggio += "\n\nInstalla OCRmyPDF nello stesso Python usato dal lettore: py -m pip install ocrmypdf"
                self.terminato.emit(False, "", messaggio[-5000:])
        except subprocess.TimeoutExpired:
            self.terminato.emit(False, "", "Operazione OCR interrotta: superato il limite di un'ora.")
        except Exception as e:
            self.terminato.emit(False, "", str(e))



# ============================================================================
# SPLITTER CON PANNELLI LATERALI COMPRIMIBILI (trascinando o con un clic)
# ============================================================================
class ManigliaPannello(QSplitterHandle):
    """Bordo interno di un pannello laterale: si trascina per ridimensionare (fino
    a ridurre del tutto il pannello) e con un semplice clic comprime/riapre il pannello"""

    def __init__(self, orientamento, splitter):
        super().__init__(orientamento, splitter)
        self._pressione = None
        self.setToolTip("Trascina per ridimensionare il pannello (fino a chiuderlo del tutto); "
                        "clic per comprimerlo o riaprirlo")

    def mousePressEvent(self, e):
        self._pressione = e.globalPos() if e.button() == Qt.LeftButton else None
        super().mousePressEvent(e)

    def mouseReleaseEvent(self, e):
        super().mouseReleaseEvent(e)
        premuto, self._pressione = self._pressione, None
        if (premuto is not None and e.button() == Qt.LeftButton
                and (e.globalPos() - premuto).manhattanLength() < 4):
            self.splitter().commuta_da_maniglia(self)

    def paintEvent(self, e):
        super().paintEvent(e)
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)
        p.setPen(Qt.NoPen)
        p.setBrush(self.palette().color(QPalette.Mid))
        cx, cy = self.width() / 2.0, self.height() / 2.0
        for k in (-8, 0, 8):
            p.drawEllipse(QPointF(cx, cy + k), 1.6, 1.6)
        p.end()


class SplitterPannelli(QSplitter):
    """QSplitter in cui i pannelli marcati con _pannello_laterale = True si possono
    ridurre completamente (trascinando il bordo o con un clic sul bordo stesso)"""

    def __init__(self, *args):
        super().__init__(*args)
        self.setHandleWidth(9)
        self._larghezza_salvata = {}

    def createHandle(self):
        return ManigliaPannello(self.orientation(), self)

    @staticmethod
    def _e_pannello(w) -> bool:
        return w is not None and bool(getattr(w, "_pannello_laterale", False))

    def aggiorna_collassabili(self):
        for i in range(self.count()):
            self.setCollapsible(i, self._e_pannello(self.widget(i)))

    def addWidget(self, w):
        super().addWidget(w)
        self.aggiorna_collassabili()

    def insertWidget(self, i, w):
        super().insertWidget(i, w)
        self.aggiorna_collassabili()

    def commuta_da_maniglia(self, maniglia):
        i = self.indexOf(maniglia)
        for w in (self.widget(i - 1), self.widget(i)):
            if self._e_pannello(w):
                self.commuta(w)
                return

    def commuta(self, pannello):
        """Pannello aperto -> lo comprime del tutto; compresso -> lo riapre"""
        idx = self.indexOf(pannello)
        sizes = self.sizes()
        centro = next((j for j in range(self.count())
                       if not self._e_pannello(self.widget(j))), None)
        if idx < 0 or centro is None:
            return
        if sizes[idx] > 0:
            self._larghezza_salvata[id(pannello)] = sizes[idx]
            sizes[centro] += sizes[idx]
            sizes[idx] = 0
        else:
            voluta = self._larghezza_salvata.get(
                id(pannello), getattr(pannello, "_larghezza_default", 280))
            presa = max(0, min(voluta, sizes[centro] - 150)) or voluta
            sizes[idx] = presa
            sizes[centro] = max(0, sizes[centro] - presa)
        self.setSizes(sizes)


_WEASY_CACHE = {}


def _carica_weasyprint():
    """WeasyPrint (con Pango, cffi, ecc.) e' un import pesante: costa
    mezzo secondo o piu' all'avvio. Lo si carica solo alla prima
    esportazione in PDF, non ogni volta che si apre il programma."""
    if 'html' not in _WEASY_CACHE:
        try:
            from weasyprint import HTML
            _WEASY_CACHE['html'] = HTML
        except Exception:  # ImportError, ma anche OSError per DLL Pango mancanti
            _WEASY_CACHE['html'] = None
    return _WEASY_CACHE['html']


ESPORTA_FONT = "Liberation Serif"
ESPORTA_CORPO_PT = 12
ESPORTA_INTERLINEA = "130%"      # stessa interlinea in tutto il testo esportato
ESPORTA_STILE_BASE = f"font-family:'{ESPORTA_FONT}','Times New Roman',serif;font-size:{ESPORTA_CORPO_PT}pt;line-height:{ESPORTA_INTERLINEA};text-align:justify;"


def _uniforma_font_html(html: str) -> str:
    """Toglie da ogni frammento la dimensione e il tipo di carattere originali e vi
    applica Liberation Serif 12; grassetto, corsivo, sottolineato e colori restano.
    Anche per gli appunti: l'HTML copiato porta il font in un contenitore."""
    def pulisci(m):
        css = re.sub(r'(?i)(?:font-size|font-family|font|line-height)\s*:[^;"]*;?', '', m.group(2))
        css = css.strip()
        return f'{m.group(1)}{css}{m.group(3)}' if css else m.group(1) + m.group(3)
    html = re.sub(r'(?i)(style\s*=\s*")([^"]*)(")', pulisci, html)
    # stessa interlinea in ogni paragrafo (si toglie quella originale, poi si mette la nostra)
    def con_interlinea(m):
        attr = m.group(1)
        mm = re.search(r'(?i)\sstyle\s*=\s*"([^"]*)"', attr)
        css = (mm.group(1).strip().rstrip(';') + ';') if mm and mm.group(1).strip() else ''
        resto = attr[:mm.start()] + attr[mm.end():] if mm else attr
        # testo giustificato (salvo i paragrafi centrati o allineati a destra di proposito)
        css = re.sub(r'(?i)text-align\s*:\s*(?:left|start|justify)\s*;?', '', css)
        if not re.search(r'(?i)text-align\s*:', css):
            # stessa distanza tra tutte le righe: niente margini tra un paragrafo e l'altro
            # (i paragrafi centrati, come il nome del file, tengono i loro)
            css = re.sub(r'(?i)margin(?:-top|-bottom)?\s*:[^;"]*;?', '', css).strip()
            css = (css.rstrip(';') + ';') if css else ''
            css += 'margin:0;'
            css += 'text-align:justify;text-justify:inter-word;'
            # il motore di stampa di Qt giustifica solo con l'attributo align
            resto = re.sub(r'(?i)\salign\s*=\s*"[^"]*"', '', resto) + ' align="justify"'
        return f'<p{resto} style="{css}line-height:{ESPORTA_INTERLINEA};">'
    html = re.sub(r'(?i)<p\b([^>]*)>', con_interlinea, html)
    html = re.sub(r'(?i)<font\b[^>]*>', '<font>', html)
    html = re.sub(r'(?i)\s(?:size|face)="[^"]*"', '', html)
    # Interlinea uguale in tutte le righe: gli elementi nel rigo (spans, grassetti, apici...)
    # non devono alzare la riga col proprio carattere/font di ripiego; conta solo quella del paragrafo
    def inline_senza_altezza(m):
        tag, attr = m.group(1), m.group(2)
        mm = re.search(r'(?i)\sstyle\s*=\s*"([^"]*)"', attr)
        css = (mm.group(1).strip().rstrip(';') + ';') if mm and mm.group(1).strip() else ''
        resto = attr[:mm.start()] + attr[mm.end():] if mm else attr
        return f'<{tag}{resto} style="{css}line-height:0;">'
    html = re.sub(r'(?i)<(span|b|i|u|strong|em|sup|sub|font|a|s|strike)\b([^>]*)>', inline_senza_altezza, html)
    return f'<div style="{ESPORTA_STILE_BASE}">{html}</div>'


def scrivi_pdf_da_html(html_completo: str, percorso: str) -> str:
    """Scrive l'HTML in un PDF. Usa WeasyPrint se disponibile, altrimenti il
    motore di stampa di Qt (nessuna dipendenza esterna). Restituisce il nome
    del motore usato."""
    _WeasyHTML = _carica_weasyprint()
    if _WeasyHTML is not None:
        try:
            _WeasyHTML(string=html_completo).write_pdf(percorso)
            return "WeasyPrint"
        except Exception:
            pass  # in caso di problemi si ripiega su Qt

    # --- Fallback Qt ---
    doc = QTextDocument()
    contatore = [0]

    def sostituisci(m):
        # QTextDocument non legge i data-URI: registra l'immagine come risorsa
        contatore[0] += 1
        nome = f"img_{contatore[0]}"
        img = QImage()
        img.loadFromData(base64.b64decode(m.group(2)))
        doc.addResource(QTextDocument.ImageResource, QUrl(nome), img)
        return f'src="{nome}" width="{min(img.width() // 3, 480)}"'

    html_qt = re.sub(r'src="data:image/(\w+);base64,([^"]+)"', sostituisci, html_completo)
    # Qt non supporta i div con altezza: il separatore diventa un paragrafo vuoto
    html_qt = re.sub(r'<div style="height:([\d.]+)em;?"></div>',
                     lambda m: '<p>&nbsp;</p>' * max(1, round(float(m.group(1)) / 1.5)), html_qt)
    doc.setHtml(html_qt)

    stampante = QPrinter(QPrinter.ScreenResolution)
    stampante.setOutputFormat(QPrinter.PdfFormat)
    stampante.setOutputFileName(percorso)
    stampante.setPageSize(QPageSize(QPageSize.A4))
    stampante.setPageMargins(20, 20, 20, 20, QPrinter.Millimeter)
    # Documento gia' impaginato sulla pagina stampabile: evita che Qt aggiunga
    # in basso un numero di pagina non voluto
    doc.setPageSize(stampante.pageRect(QPrinter.DevicePixel).size())
    doc.print_(stampante)
    return "Qt"


# ============================================================================
# COSTANTI E CONFIGURAZIONE
# ============================================================================
class Config:
    APP_NAME = "PDF Study Desk"
    APP_VERSION = "3.1"

    # EPUB: impaginazione del libro quando viene convertito in PDF
    EPUB_FORMATO_PAGINA = "a4"      # formato carta (nomi di fitz.paper_rect: a4, a5, letter...)
    EPUB_CORPO_PT = 12              # dimensione del carattere nell'impaginazione
    EPUB_MARGINE_LATI_CM = 3.0      # margine a destra e a sinistra (molti EPUB non ne hanno); 0 = nessuno
    EPUB_MARGINE_ALTO_CM = 3.0      # margine in alto
    EPUB_MARGINE_BASSO_CM = 3.0     # margine in basso (se l'EPUB ha gia' un margine, si aggiunge solo la differenza)
    EPUB_CARTELLA_CACHE = "epub_convertiti"   # dentro la cartella dei dati del programma

    # Documenti di testo (convertiti in PDF con LibreOffice)
    DOC_ESTENSIONI = (".odt", ".ott", ".docx", ".dotx", ".doc", ".rtf")
    DOC_CARTELLA_CACHE = "documenti_convertiti"
    DOC_TIMEOUT_S = 180

    # Divisione della finestra: trascinando il tab di un documento verso il centro
    # della vista di un altro, i due documenti vengono mostrati affiancati.
    # La direzione dipende da dove si rilascia: vicino al lato sinistro/destro del
    # documento i due stanno uno accanto all'altro, vicino al lato alto/basso uno sopra l'altro
    SPLIT_ZONA_X = (0.2, 0.8)     # zona di rilascio (frazione di larghezza e altezza dell'area)
    SPLIT_ZONA_Y = (0.15, 0.85)
    ESTENSIONI_APRIBILI = (".pdf", ".epub") + DOC_ESTENSIONI

    # File aperti nelle sessioni precedenti, riapribili dal pulsante "Recenti"
    FILE_RECENTI_MAX = 10

    # Avvio da fuori (doppio clic, Invio): ogni file clicato apre una nuova istanza.
    # Gli avvii che arrivano entro questo tempo dal primo (tipico di una selezione
    # multipla, in cui il sistema lancia un processo per file) confluiscono nella
    # stessa istanza, come tab.
    FINESTRA_RACCOLTA_FILE_MS = 2000

    ZOOM_MIN = 40
    ZOOM_MAX = 400
    ZOOM_PASSO = 10
    ZOOM_DEFAULT = 160  # usato solo se ADATTA_LARGHEZZA_DEFAULT e' False

    # All'apertura il PDF occupa tutta la larghezza della finestra e si
    # ridimensiona quando la finestra si allarga o si restringe. Un clic
    # su ➖/➕ passa allo zoom manuale; il pulsante "↔ Larghezza" ripristina
    ADATTA_LARGHEZZA_DEFAULT = False
    MARGINE_ADATTAMENTO_PX = 4  # piccolo scarto per non far comparire la barra orizzontale

    # Le pagine vengono renderizzate direttamente alla risoluzione dello
    # schermo (scala x rapporto di pixel del monitor): nitide e veloci.
    # Valori > 1 le renderizzano piu' grandi e poi le riducono con
    # filtro morbido (aspetto piu' "levigato", ma costa 4 volte i pixel
    # con 2.0): lasciare 1.0 per la massima velocita'.
    SUPERCAMPIONAMENTO = 1.0

    # Pagine senza testo (scansioni, immagini di testo): il trascinamento seleziona un
    # RETTANGOLO (come sulle pagine con testo) invece di disegnare un tratto di pennarello.
    # La porzione si puo' copiare come immagine negli appunti e aggiunge una voce alla
    # raccolta, mescolabile con le voci di testo vero; copiando/esportando la raccolta in PDF
    # le porzioni-immagine compaiono come immagini, quelle di testo come testo.
    SCANSIONI_SELEZIONE_RETTANGOLARE = True
    # Su una pagina senza testo il rettangolo selezionato entra subito nella raccolta
    # (come avviene per il testo vero). False = resta azzurro e si sceglie dal tasto destro.
    IMMAGINE_AUTOMATICA_SU_SCANSIONI = True
    # Risoluzione delle porzioni-immagine (moltiplicatore sui 72 dpi: 4 = 288 dpi)
    QUALITA_IMMAGINE_RACCOLTA = 4

    # Pagine preparate in anticipo sopra e sotto la zona visibile, in
    # multipli dell'altezza della finestra (1.0 = una schermata per lato)
    MARGINE_PRECARICAMENTO = 1.0

    # Tetto di memoria per le pagine gia' renderizzate: oltre questo
    # limite vengono scartate quelle piu' lontane dalla zona visibile
    # (si ri-renderizzano al volo se si torna indietro)
    CACHE_MAX_MB = 400

    SPAZIO_TRA_PAGINE = 16  # px, tra una pagina e l'altra nella vista continua
    SPAZIO_TRA_FRAMMENTI_EM = 3.0  # spaziatura tra le porzioni esportate/copiate

    COLORE_SELEZIONE_CORRENTE = QColor(90, 160, 250, 90)   # azzurro, non ancora raccolta
    COLORE_RACCOLTA = QColor(255, 225, 60, 110)            # giallo, già raccolta
    COLORE_RACCOLTA_ATTIVA = QColor(255, 140, 30, 150)     # arancio, voce selezionata nell'elenco

    LARGHEZZA_PANNELLO_RACCOLTA = 280  # px, pannello elenco a sinistra
    ANTEPRIMA_MAX_CARATTERI = 70       # lunghezza anteprima testo nelle voci
    SPAZIO_TRA_VOCI_ELENCO = 6         # px tra una voce e l'altra nell'elenco

    # La raccolta viene salvata DENTRO il PDF, come file allegato interno
    # con questo nome (salvataggio incrementale: il contenuto originale
    # del PDF non viene riscritto, in coda viene aggiunto solo l'allegato)
    NOME_ALLEGATO_RACCOLTA = "lettore_pdf_raccolta.json"
    RITARDO_SALVATAGGIO_MS = 1500  # attesa dopo l'ultima modifica prima di scrivere nel PDF

    # False = le modifiche alle evidenziazioni restano in memoria e vengono scritte
    # nel PDF solo quando si preme "💾 Salva" (Ctrl+S); chiudendo il tab, spostandolo
    # o uscendo dal programma viene chiesto se salvarle o scartarle.
    # True = come prima: scrittura automatica poco dopo ogni modifica.
    SALVATAGGIO_AUTOMATICO = False

    # Quando tutte le evidenziazioni di un PDF vengono rimosse e salvate, il file
    # torna esattamente com'era prima del primo salvataggio (stessi byte, stessa
    # dimensione, nessuna perdita di qualita'): il programma ricorda nel PDF
    # dimensione e impronta dell'originale e, se dopo di allora nessun altro
    # programma lo ha modificato, ne toglie le aggiunte.
    RIPRISTINA_PDF_ORIGINALE = True
    # Se il ripristino esatto non e' possibile (file modificato da altri programmi
    # o salvato da una versione precedente), il PDF viene compattato senza perdita
    # (oggetti inutili tolti, nessuna ricompressione di immagini), purche' non sia
    # cifrato ne' firmato digitalmente e il risultato sia piu' piccolo.
    COMPATTA_PDF_ALLA_RIMOZIONE = True

    # Elenco della raccolta: colore di sfondo del testo mostrato in ogni voce
    # (il rigo con pagina e nome del file non viene evidenziato)
    COLORE_TESTO_VOCE_ELENCO = QColor(255, 235, 59)

    # Oltre all'allegato interno (che serve a questo programma), ogni
    # evidenziazione viene scritta nel PDF anche come VERA annotazione
    # standard (Highlight / Ink): cosi' la vedono anche Acrobat Reader,
    # Foxit, il browser, ecc. Le annotazioni create da questo programma si
    # riconoscono dall'autore (campo "titolo") e vengono ricreate a ogni
    # salvataggio; quelle di altri programmi non vengono mai toccate.
    SCRIVI_ANNOTAZIONI_PDF = True
    AUTORE_ANNOTAZIONI = "PDF Study Desk"
    COLORE_ANNOTAZIONI = (1.0, 0.88, 0.24)   # giallo (RGB 0-1)
    # Testo aggiunto a mano (strumento "T Testo" dell'anteprima): annotazioni di testo
    # standard, riconosciute dall'autore (diverso da quello delle evidenziazioni)
    AUTORE_TESTO_AGGIUNTO = "PDF Study Desk (testo)"
    TESTO_DIMENSIONE_PREDEFINITA = 11
    # Spostando un testo aggiunto compaiono linee guida tratteggiate quando un suo bordo, il centro
    # o la linea di base coincidono con quelli di un altro testo della pagina; il testo vi si
    # aggancia. Tenendo premuto Alt l'aggancio si disattiva.
    GUIDE_TESTO_ATTIVE = True
    GUIDE_TESTO_CON_TESTO_PDF = True               # confronto anche con le righe del testo originale del PDF
    GUIDE_TESTO_SOGLIA_PX = 6                      # distanza (pixel a schermo) entro cui si aggancia
    GUIDE_TESTO_COLORE = QColor(235, 0, 125)

    # Colori di evidenziazione selezionabili dalla barra (e cambiabili in seguito
    # col tasto destro sull'evidenziazione). Per ciascuno: colore a schermo (con
    # trasparenza), colore scritto nel PDF (RGB 0-1) e sfondo del testo nell'elenco.
    COLORI_EVIDENZIAZIONE = {
        "giallo":  {"nome": "Giallo",  "schermo": QColor(255, 225, 60, 110),
                    "pdf": (1.0, 0.88, 0.24), "voce": QColor(255, 235, 59)},
        "verde":   {"nome": "Verde",   "schermo": QColor(80, 215, 100, 110),
                    "pdf": (0.35, 0.85, 0.40), "voce": QColor(150, 235, 150)},
        "azzurro": {"nome": "Azzurro", "schermo": QColor(60, 200, 245, 110),
                    "pdf": (0.25, 0.78, 0.96), "voce": QColor(140, 220, 250)},
        "rosso":   {"nome": "Rosso",   "schermo": QColor(255, 85, 85, 110),
                    "pdf": (1.0, 0.35, 0.35), "voce": QColor(255, 150, 150)},
        # Colore doppio: il tratto e' diviso per il lungo in due meta': quella in alto
        # (rosso #D62828) e quella in basso (blu #0047AB). "schermo"/"pdf"/"voce" di
        # primo livello valgono per le parti che usano un colore solo (es. barra
        # dell'elenco); le due meta' hanno ciascuna i propri valori in "alto" e "basso".
        # "alto"/"basso": tratti normali e testo (rosso pieno, blu piu' trasparente);
        # "alto_par"/"basso_par": parentesi quadre (entrambi i colori pieni).
        # "opacita_pdf": opacita' della parte nel PDF salvato.
        "rossoblu": {"nome": "Rossoblu", "schermo": QColor(214, 40, 40, 255),
                     "pdf": (214 / 255, 40 / 255, 40 / 255), "voce": QColor(238, 150, 150),
                     "alto":  {"schermo": QColor(214, 40, 40, 255),
                               "pdf": (214 / 255, 40 / 255, 40 / 255),
                               "voce": QColor(238, 150, 150), "opacita_pdf": 1.0},
                     "basso": {"schermo": QColor(0, 71, 171, 110),
                               "pdf": (0.0, 71 / 255, 171 / 255),
                               "voce": QColor(140, 175, 235), "opacita_pdf": 0.45},
                     "alto_par":  {"schermo": QColor(214, 40, 40, 255),
                                   "pdf": (214 / 255, 40 / 255, 40 / 255),
                                   "voce": QColor(238, 150, 150), "opacita_pdf": 1.0},
                     "basso_par": {"schermo": QColor(0, 71, 171, 255),
                                   "pdf": (0.0, 71 / 255, 171 / 255),
                                   "voce": QColor(140, 175, 235), "opacita_pdf": 1.0}},
    }
    COLORE_PREDEFINITO = "giallo"

    # Sottolineatura: linea retta sottile sotto il rigo (strumento "Sottolinea").
    # Non crea voci nella raccolta (nessuno snippet): resta solo sul PDF.
    SPESSORE_SOTTOLINEATURA_PT = 1.8
    SOTTOLINEATURA_OFFSET_PT = -0.6     # linea abbassata di circa mezzo millimetro rispetto alla posizione originale
    COLORI_SOTTOLINEATURA = {
        # rosso vivo, come quello dei cuori delle icone
        "rosso":   {"nome": "Rosso",     "colore": QColor(237, 28, 36)},
        "blu":     {"nome": "Blu",       "colore": QColor(0, 71, 171)},
        "verde":   {"nome": "Verde",     "colore": QColor(30, 150, 60)},
        "arancio": {"nome": "Arancione", "colore": QColor(255, 120, 0)},
        "viola":   {"nome": "Viola",     "colore": QColor(140, 70, 200)},
        "nero":    {"nome": "Nero",      "colore": QColor(0, 0, 0)},
    }
    COLORE_SOTTOLINEATURA_PREDEFINITO = "rosso"

    # Intensita' dei colori di evidenziazione. 1.0 = come definiti sopra;
    # sotto 1 sono piu' tenui (0.5 = meta'), sopra 1 piu' marcati (1.5 = +50%).
    # Il valore finale e' INTENSITA_EVIDENZIAZIONE x quello della singola destinazione:
    #  - INTENSITA_SCHERMO: il colore sopra la pagina (trasparenza dell'evidenziatore)
    #  - INTENSITA_PDF:     il colore scritto nel PDF (visibile anche in Acrobat/Foxit);
    #                       si applica alle evidenziazioni scritte da ora in poi
    #                       (a ogni salvataggio vengono riscritte tutte)
    #  - INTENSITA_ELENCO:  lo sfondo del testo nell'elenco della raccolta
    INTENSITA_EVIDENZIAZIONE = 1.0
    INTENSITA_SCHERMO = 1.0
    INTENSITA_PDF = 1.0
    INTENSITA_ELENCO = 1.0

    # Il testo sotto un'evidenziazione viene mostrato di un nero piu' intenso, cosi'
    # risalta sul colore di sfondo. E' solo un effetto a schermo: il PDF non viene
    # modificato e, tolta l'evidenziazione, il testo torna subito com'era.
    # 0 = nessun scurimento aggiuntivo (il nero resta comunque pieno), 1 = massimo.
    # Valori alti rendono i bordi delle lettere piu' netti e meno sfumati.
    INTENSITA_NERO_TESTO_EVIDENZIATO = 0.3

    # Segnalibri (indice del PDF): ogni evidenziazione/porzione raccolta viene
    # scritta anche come segnalibro, sotto un gruppo con questo titolo, cosi' e'
    # navigabile da Foxit, Acrobat, ecc. (l'allegato interno resta, serve a questo
    # programma). I segnalibri gia' presenti nel PDF non vengono toccati.
    SCRIVI_SEGNALIBRI_PDF = True
    TITOLO_SEGNALIBRI_RACCOLTA = "Raccolta evidenziazioni (PDF Study Desk)"
    SEGNALIBRO_MAX_CARATTERI = 70
    ORDINA_SEGNALIBRI_PER_POSIZIONE = True  # False = nell'ordine della raccolta
    OPACITA_TRATTO_ANNOTAZIONI = 0.45        # solo per i tratti a pennarello
    # Aprendo un PDF che ha gia' evidenziazioni salvate "alla vecchia maniera"
    # (solo allegato), scrive anche le annotazioni standard (solo se il file
    # e' scrivibile e consente il salvataggio incrementale)
    MIGRA_ANNOTAZIONI_ALL_APERTURA = False  # con salvataggio manuale: le scrive alla prima modifica salvata

    # Rilasciando il tasto sinistro dopo aver selezionato del testo, la selezione
    # diventa subito un'evidenziazione gialla, salvata nel PDF (come la raccolta)
    EVIDENZIA_AUTOMATICAMENTE = True

    # Selezione col mouse "a flusso": se si trascina fino alla fine della riga e poi
    # si scende, le righe sotto (della stessa colonna) vengono prese per intero, come
    # in un editor di testo, senza doverle ripercorrere da sinistra a destra.
    # Finche' il mouse non e' arrivato a fine riga la selezione resta rettangolare.
    SELEZIONE_A_FLUSSO_FINE_RIGA = True

    # Evidenziatore a mano libera (per PDF scansionati / senza testo, o su richiesta
    # col pulsante "🖍 Evidenziatore"): spessore del pennarello in punti PDF
    SPESSORE_EVIDENZIATORE_PT = 14
    LUNGHEZZA_MINIMA_TRATTO_PX = 6  # tratti piu' corti vengono ignorati (clic involontari)

    # Freccia nel margine sinistro che indica la porzione scelta nell'elenco
    DURATA_FRECCIA_MS = 3000

    # Una selezione di testo contigua alla precedente (stessa pagina, stesso
    # colore, parole consecutive) viene aggiunta alla voce precedente invece
    # di creare una nuova voce
    UNISCI_SELEZIONI_CONTIGUE = True
    # Ogni nuova evidenziazione (rettangolo o pennarello) viene aggiunta SEMPRE alla
    # voce precedente (stesso PDF e stessa pagina), anche se non e' contigua. Tenendo
    # premuto Maiusc durante l'evidenziazione si crea invece una nuova voce.
    UNISCI_SEMPRE_ALLA_VOCE_PRECEDENTE = True
    # Tratto del pennarello (si sceglie dal menu accanto a "Evidenziatore")
    TRATTO_MODI = (("dritto", "▬ Linea dritta (come col righello)"),
                   ("libero", "✍ Mano libera"),
                   ("sottolinea", "▁ Sottolinea (Maiusc = linea inclinata)"),
                   ("freccia", "➤ Freccia (linea con punta, ovunque nel documento)"),
                   ("freccia_multi", "↗ Freccia a più segmenti (un clic per ogni angolo, doppio clic o Invio per finire; Maiusc = angoli di 45°)"),
                   ("rettangolo", "▭ Rettangolo (Maiusc = quadrato)"),
                   ("cerchio", "◯ Cerchio / ellisse (Maiusc = cerchio perfetto)"))
    TRATTO_MODI_LINEA = ("sottolinea", "freccia", "freccia_multi", "rettangolo", "cerchio")
    FORME_DA_MODO = {"freccia_multi": "multi", "rettangolo": "rett", "cerchio": "cerchio"}
    NOMI_FORMA = {"multi": "freccia a più segmenti", "rett": "rettangolo", "cerchio": "cerchio"}
    TRATTO_MODO_DEFAULT = "dritto"
    # ... anche se la nuova selezione ha un colore diverso (ogni parte della
    # voce conserva il proprio colore)
    UNISCI_ANCHE_COLORI_DIVERSI = True
    # Un tratto di pennarello verticale (piu' alto che largo: es. una barra a margine
    # di un passo) resta evidenziato sul PDF ma NON crea una voce nell'elenco della
    # raccolta, non finisce nelle copie/esportazioni e non genera segnalibri.
    TRATTI_VERTICALI_SENZA_VOCE = True
    # Il tratto verticale prende la forma di una parentesi quadra, con spessore
    # dimezzato: "[" se il tratto sta nella meta' sinistra della pagina, "]" se
    # sta in quella destra (le estremita' puntano verso il testo).
    TRATTI_VERTICALI_A_PARENTESI = True
    SPESSORE_PARENTESI_PT = SPESSORE_EVIDENZIATORE_PT / 2
    BRACCIO_PARENTESI_PT = 14       # lunghezza delle due estremita' orizzontali (a punta di freccia)
    # Due evidenziazioni su righe consecutive sono contigue anche se la riga di
    # sopra non e' evidenziata fino alla fine (o quella di sotto non dall'inizio):
    # le parole non evidenziate nel mezzo restano fuori dalla voce, ma non
    # interrompono la continuita' del testo. Con False servono parole adiacenti.
    UNISCI_RIGHE_CONSECUTIVE_ANCHE_SE_PARZIALI = True
    COLORE_FRECCIA = QColor(220, 40, 40)
    # Collegamenti tra documenti aperti: un testo di un documento che porta a un testo di un
    # altro (o dello stesso) documento. Si creano dal tasto destro; un clic li segue.
    COLORE_COLLEGAMENTO = QColor(0, 102, 204)               # sottolineatura del testo collegato
    COLORE_COLLEGAMENTO_SFONDO = QColor(120, 190, 255, 70)  # leggera tinta azzurra
    DURATA_LAMPEGGIO_COLLEGAMENTO_MS = 2500                 # evidenziazione della destinazione
    COLLEGAMENTO_MAX_OCCORRENZE = 300                       # occorrenze mostrate cercando la destinazione
    NAVIGAZIONE_MAX_SALTI = 200                             # salti ricordati da indietro/avanti
    # Segnalibri: una evidenziazione puo' diventare "segnalibro" (tasto destro). Perde il
    # colore, compare un segno accanto all'inizio del rigo e passa nella scheda
    # "Segnalibri" del pannello (non fa piu' parte degli snippet, ne' di copia/esportazione).
    COLORE_SEGNALIBRO = QColor(30, 140, 220)
    # Colori scegliibili per ogni singolo segnalibro (indipendenti dagli altri)
    COLORI_SEGNALIBRO = {
        "rosso":   {"nome": "Rosso",     "colore": QColor(214, 40, 40)},
        "arancio": {"nome": "Arancione", "colore": QColor(237, 125, 20)},
        "giallo":  {"nome": "Giallo",    "colore": QColor(230, 180, 0)},
        "verde":   {"nome": "Verde",     "colore": QColor(40, 160, 70)},
        "azzurro": {"nome": "Azzurro",   "colore": QColor(30, 140, 220)},
        "viola":   {"nome": "Viola",     "colore": QColor(140, 70, 200)},
    }
    COLORE_SEGNALIBRO_PREDEFINITO = "azzurro"
    TITOLO_SEGNALIBRI_UTENTE = "Segnalibri (PDF Study Desk)"   # gruppo nell'indice del PDF

    # Ricerca testuale in tutti i PDF aperti
    RICERCA_MAX_PAROLE = 10           # parole ammesse nella casella di ricerca
    # I termini cercati devono trovarsi entro questo numero di parole, senza contare la
    # punteggiatura ne' le parole di meno di RICERCA_LUNGHEZZA_MINIMA_PAROLA lettere
    RICERCA_FINESTRA_PAROLE = 10
    RICERCA_LUNGHEZZA_MINIMA_PAROLA = 4   # contano solo le parole di 4+ lettere (<= 3 escluse)
    RICERCA_MAX_SPAN_PAROLE = 80          # tetto di sicurezza sulle parole totali (corte comprese)
    RICERCA_MAX_RISULTATI = 1000      # oltre questo numero la ricerca si ferma
    RICERCA_PAROLE_INTERPOSTE = 2     # parole in piu' ammesse tra i termini cercati
    RICERCA_PAROLE_CONTESTO = 6       # parole mostrate prima/dopo il testo trovato
    LARGHEZZA_PANNELLO_RICERCA = 300  # px, pannello dei risultati a destra
    COLORE_RICERCA = QColor(80, 215, 100, 120)           # verde: testo trovato
    COLORE_RICERCA_ATTIVA = QColor(255, 140, 30, 170)    # arancio: risultato scelto
    COLORE_LETTURA = QColor(90, 160, 255, 70)            # azzurro: frase letta ad alta voce
    COLORE_LETTURA_LINEA = QColor(30, 110, 230, 230)
    COLORE_ELENCO_RICERCA = "verde"                      # colore delle schede dei risultati
    # Copia con Ctrl+clic: clic ripetuti entro questo tempo, sulla stessa parola, aggiungono
    # una parola alla volta verso destra
    COPIA_CLIC_INTERVALLO_MS = 600
    COPIA_CLIC_MAX_PAROLE = 60
    COPIA_EVIDENZIA_MS = 900        # per quanto tempo restano evidenziate le parole copiate
    # Guida di lettura: il rigo sotto il cursore viene messo in risalto
    # per tenere gli occhi sul rigo (si attiva col pulsante "👁 Guida" o con Ctrl+G)
    # Modo: "off" (nessuna guida), "freccia" (due frecce rosse ai lati del rigo, a pochi mm dal testo;
    # come quella che indica le voci della raccolta), "fascia" (fascia violetta
    # sul rigo) oppure "entrambe". Si cambia dal menu del pulsante "👁 Guida".
    GUIDA_MODO_DEFAULT = "freccia"
    GUIDA_MODI = (("off", "Disattivata"), ("freccia", "➡⬅ Frecce ai lati del rigo"),
                  ("fascia", "▬ Fascia violetta sul rigo"),
                  ("entrambe", "➡▬ Freccia e fascia"))
    GUIDA_COLORE = QColor(130, 150, 255, 75)         # fascia violetta (si moltiplica col testo: resta nero)
    GUIDA_OSCURA_ALPHA = 0           # 0-255: oscura il resto della pagina (es. 60); 0 = nessun oscuramento
    GUIDA_DISTANZA_FRECCIA_MM = 2.5  # distanza della punta delle frecce dall'inizio e dalla fine del rigo
    GUIDA_MARGINE_ORIZZONTALE_PT = 4  # la fascia sborda un po' ai lati del rigo
    GUIDA_RAPPORTO_TOLLERANZA_Y = 0.6  # tra due righe vale la piu' vicina (frazione dell'altezza riga)

    # Schermo intero: colore dello spazio attorno alle pagine (si sceglie dal pulsante
    # "🎨 Sfondo" o dal tasto destro a schermo intero; la scelta e' ricordata).
    # colore None = quello normale del tema del sistema.
    SFONDI_SCHERMO_INTERO = {
        "nero":         {"nome": "Nero (massima concentrazione)", "colore": QColor(0, 0, 0)},
        "antracite":    {"nome": "Grigio antracite", "colore": QColor(34, 34, 38)},
        "seppia":       {"nome": "Seppia chiaro", "colore": QColor(219, 200, 160)},
        "seppia_scuro": {"nome": "Seppia scuro", "colore": QColor(74, 58, 42)},
        "predefinito":  {"nome": "Predefinito (tema del sistema)", "colore": None},
    }
    SFONDO_SCHERMO_INTERO_DEFAULT = "nero"


# ============================================================================
# STRUTTURE DATI
# ============================================================================
class PaginaRenderizzata:
    """
    Metadati di una pagina (dimensioni in punti PDF, note subito senza
    dover renderizzare nulla) più, quando disponibile, il pixmap già
    renderizzato. Il pixmap resta None finché la pagina non diventa
    visibile: questo è ciò che rende l'apertura file e il cambio di
    zoom veloci anche su documenti con molte pagine, perché non si
    renderizza mai l'intero documento in un colpo solo (a differenza
    della prima versione di questo programma).
    """
    def __init__(self, indice: int, larghezza_pt: float, altezza_pt: float):
        self.indice = indice
        self.larghezza_pt = larghezza_pt
        self.altezza_pt = altezza_pt
        self.pixmap: Optional[QPixmap] = None
        self.scala_renderizzata: Optional[float] = None


class Frammento:
    """Una porzione di pagina selezionata e raccolta: pagina, rettangolo
    in coordinate PDF (punti, usato per l'evidenziazione a schermo),
    l'HTML pronto per l'esportazione/copia e il testo semplice estratto"""
    # Evidenziazione a pennarello: elenco di punti [x, y] in coordinate PDF e spessore
    # in punti (None = evidenziazione rettangolare)
    tratto = None
    spessore = None
    colore = "giallo"   # chiave di Config.COLORI_EVIDENZIAZIONE
    # Sottolineatura: linea retta (2 punti in 'tratto'), senza voce nell'elenco
    sottolineatura = False
    # Variante della sottolineatura: linea libera (anche inclinata, ovunque) con punta di freccia
    # all'estremita' finale; usa lo stesso spessore e gli stessi colori della sottolineatura
    freccia = False
    # Forma disegnata: 'rett' (rettangolo), 'cerchio' (ellisse inscritta), 'multi' (freccia a
    # piu' segmenti). In 'tratto' stanno i due angoli (rett/cerchio) o tutti i vertici (multi)
    forma = None
    colore_sott = None  # chiave di Config.COLORI_SOTTOLINEATURA
    # Evidenziazione che resta sul PDF ma non compare come voce nell'elenco
    # (tratti di pennarello verticali, vedi Config.TRATTI_VERTICALI_SENZA_VOCE)
    senza_voce = False
    # Voce che prosegue su piu' pagine: la parte sulla prima pagina e' la voce vera e propria
    # (con 'uid'); le parti sulle pagine successive sono porzioni senza_voce con 'cont_di'
    # uguale all'uid della voce. Testo e HTML della voce intera si compongono a richiesta.
    uid = None
    cont_di = None
    # Tratto a forma di parentesi quadra (angoli vivi invece che arrotondati)
    parentesi = False
    # Voce trasformata in segnalibro (vedi Config.COLORE_SEGNALIBRO); ha anche senza_voce=True
    segnalibro = False
    # Personalizzazione del segnalibro: testo mostrato nell'elenco (None = testo evidenziato)
    # e colore del segno (None = predefinito). Indipendenti per ogni segnalibro.
    segn_titolo = None
    segn_colore = None
    # Collegamento a un altro documento aperto: dict {percorso, testo, pagina, rect, nome}.
    # I rettangoli di partenza sono rect_pdf + rect_extra; non crea voci nell'elenco (senza_voce)
    collegamento = None

    def __init__(self, pagina: int, rect_pdf, html: str, testo: str,
                 percorso_documento: Optional[str] = None):
        self.pagina = pagina
        self.rect_pdf = rect_pdf       # il rettangolo piu' in alto della voce
        # Altri rettangoli, se la voce nasce dall'unione di piu' selezioni contigue
        self.rect_extra: list = []
        # Altri tratti di pennarello, se la voce nasce dall'unione di piu' tratti contigui
        self.tratti_extra: list = []
        # Voce mista (tratti + selezioni rettangolari contigue): i rettangoli stanno qui
        self.rect_sel: list = []
        # Colore di ciascuna parte, in parallelo a rettangoli()/tutti_tratti()/rect_sel.
        # Liste vuote o piu' corte = "colore della voce" (self.colore)
        self.col_rect: list = []
        self.col_tratti: list = []
        self.col_sel: list = []
        self.html = html
        self.testo = testo
        # Identifica il PDF da cui proviene il frammento. Serve a mantenere
        # la raccolta tra PDF diversi senza mostrare per errore le vecchie
        # selezioni sopra il nuovo documento aperto.
        self.percorso_documento = percorso_documento


def _frammento_rettangoli(self) -> list:
    """Rettangolo/i della voce (se e' una selezione di testo)"""
    return [self.rect_pdf] + list(self.rect_extra)


def _frammento_rettangoli_testo(self) -> list:
    """Le parti della voce evidenziate come selezione rettangolare
    (vuoto per una voce fatta solo di tratti di pennarello)"""
    return list(self.rect_sel) if self.tratto else self.rettangoli()


def _frammento_tutti_tratti(self) -> list:
    return ([self.tratto] + list(self.tratti_extra)) if self.tratto else []


def _frammento_aggiorna_bbox(self) -> None:
    """Voce con tratti: rect_pdf e' il rettangolo che racchiude tutto"""
    meta = (self.spessore or Config.SPESSORE_EVIDENZIATORE_PT) / 2
    xs = [x for t in self.tutti_tratti() for x, _ in t]
    ys = [y for t in self.tutti_tratti() for _, y in t]
    box = fitz.Rect(min(xs) - meta, min(ys) - meta, max(xs) + meta, max(ys) + meta)
    for r in self.rect_sel:
        box |= r
    self.rect_pdf = box


def _frammento_pad(self, lista, n) -> list:
    return [(lista[i] if i < len(lista) and lista[i] else self.colore) for i in range(n)]


def _frammento_colori_rettangoli(self) -> list:
    """Colori in parallelo a rettangoli_testo()"""
    if self.tratto:
        return self.pad_colori(self.col_sel, len(self.rect_sel))
    return self.pad_colori(self.col_rect, len(self.rettangoli()))


def _frammento_colori_tratti(self) -> list:
    """Colori in parallelo a tutti_tratti()"""
    return self.pad_colori(self.col_tratti, len(self.tutti_tratti()))


def _frammento_colori_usati(self) -> set:
    usati = set(self.colori_rettangoli()) | set(self.colori_tratti())
    return usati or {self.colore}


def _frammento_unisci_rect(self, nuovo, colore=None) -> None:
    """Aggiunge una selezione rettangolare alla voce"""
    nuovo = fitz.Rect(nuovo)
    colore = colore or self.colore
    if self.tratto:                       # voce con tratti: diventa mista
        self.col_sel = self.colori_rettangoli() + [colore]
        self.rect_sel.append(nuovo)
        self.aggiorna_bbox()
        return
    parti = list(zip(self.rettangoli(), self.colori_rettangoli())) + [(nuovo, colore)]
    parti.sort(key=lambda rc: (rc[0].y0, rc[0].x0))
    self.rect_pdf = parti[0][0]           # il piu' in alto
    self.rect_extra = [r for r, _ in parti[1:]]
    self.col_rect = [c for _, c in parti]


def _frammento_unisci_tratto(self, punti, colore=None) -> None:
    """Aggiunge un tratto di pennarello alla voce (anche se finora era una
    selezione rettangolare: in tal caso diventa una voce mista)"""
    nuovo = [[round(x, 2), round(y, 2)] for x, y in punti]
    colore = colore or self.colore
    if not self.tratto:
        self.col_sel = self.colori_rettangoli()
        self.rect_sel = self.rettangoli()
        self.rect_extra = []
        self.col_rect = []
        self.tratto = nuovo
        self.tratti_extra = []
        self.col_tratti = [colore]
        self.spessore = Config.SPESSORE_EVIDENZIATORE_PT
    else:
        self.col_tratti = self.colori_tratti() + [colore]
        self.tratti_extra.append(nuovo)
    self.aggiorna_bbox()


def _rects_righe(parole, indici) -> list:
    """Un rettangolo per ogni riga di testo che contiene le parole indicate (posizioni
    nell'elenco parole della pagina), dall'alto in basso"""
    righe = {}
    for i in indici:
        x0, y0, x1, y1, _t, blocco, riga, _n = parole[i]
        r = fitz.Rect(x0, y0, x1, y1)
        k = (blocco, riga)
        righe[k] = (righe[k] | r) if k in righe else r
    return sorted(righe.values(), key=lambda r: (r.y0, r.x0))


def _indici_frammento(parole, f) -> set:
    """Posizioni (nell'elenco parole della pagina) di tutte le parole della voce"""
    risultato = set()
    rects = f.rettangoli_testo()
    if rects:
        risultato |= _indici_parole(parole, rects)
    if f.tratto:
        risultato |= _indici_parole_sotto_tratti(
            parole, f.tutti_tratti(), f.spessore or Config.SPESSORE_EVIDENZIATORE_PT)
    return risultato


def _tratto_verticale(punti) -> bool:
    """True se il tratto (punti [x, y]) e' piu' alto che largo"""
    if len(punti) < 2:
        return False
    xs = [p[0] for p in punti]
    ys = [p[1] for p in punti]
    return (max(ys) - min(ys)) > (max(xs) - min(xs))


def _punti_parentesi(punti, larghezza_pagina: float, braccio: float) -> list:
    """Parentesi quadra al posto di un tratto verticale: asta alla x media del
    tratto, da y minima a y massima, con due estremita' orizzontali verso il
    centro della pagina ("[" a sinistra, "]" a destra). Unita' di misura qualsiasi,
    purche' la stessa per punti, larghezza e braccio."""
    x = sum(p[0] for p in punti) / len(punti)
    y0 = min(p[1] for p in punti)
    y1 = max(p[1] for p in punti)
    dx = braccio if x < larghezza_pagina / 2 else -braccio
    x_estremo = min(max(x + dx, 0.0), larghezza_pagina)
    return [[x_estremo, y0], [x, y0], [x, y1], [x_estremo, y1]]


def _righe_contigue(parole, vecchi: set, nuovi: set) -> bool:
    """True se le parole nuove sono contigue a quelle della voce precedente:
    adiacenti o sovrapposte, oppure (se abilitato) su righe consecutive, anche
    quando la riga di sopra non e' evidenziata fino in fondo o quella di sotto
    non parte dall'inizio. Gli indici sono posizioni nell'elenco parole della pagina."""
    if not vecchi or not nuovi:
        return False
    if min(nuovi) <= max(vecchi) + 1 and max(nuovi) >= min(vecchi) - 1:
        return True
    if not Config.UNISCI_RIGHE_CONSECUTIVE_ANCHE_SE_PARZIALI:
        return False
    # ultima parola della selezione che sta sopra e prima di quella che sta sotto
    if min(nuovi) > max(vecchi):
        fine, inizio = max(vecchi), min(nuovi)
    else:
        fine, inizio = max(nuovi), min(vecchi)
    try:
        def riga(i):
            return (parole[i][5], parole[i][6])      # (blocco, riga) di MuPDF
        r_sopra, r_sotto = riga(fine), riga(inizio)
        # Stessa riga con parole non evidenziate in mezzo: e' continuita' come per le righe
        # consecutive. Le parole in mezzo devono stare solo nel resto della riga di sopra
        # e/o nell'inizio della riga di sotto (nessuna riga saltata)
        return all(riga(i) in (r_sopra, r_sotto) for i in range(fine + 1, inizio))
    except (IndexError, TypeError):
        return False


Frammento.pad_colori = _frammento_pad
Frammento.colori_rettangoli = _frammento_colori_rettangoli
Frammento.colori_tratti = _frammento_colori_tratti
Frammento.colori_usati = _frammento_colori_usati
Frammento.rettangoli_testo = _frammento_rettangoli_testo
Frammento.aggiorna_bbox = _frammento_aggiorna_bbox
Frammento.tutti_tratti = _frammento_tutti_tratti
Frammento.unisci_tratto = _frammento_unisci_tratto
Frammento.rettangoli = _frammento_rettangoli
Frammento.unisci_rect = _frammento_unisci_rect


class SalvataggioNonConsentito(Exception):
    """Il PDF non può essere aggiornato (l'utente ha rifiutato la riscrittura
    completa o questa non è riuscita): la raccolta resta solo in memoria."""


# ============================================================================
# ESTRAZIONE TESTO/IMMAGINE DA UNA REGIONE DI PAGINA
# ============================================================================
_CARATTERI_TRATTINO_FINE_RIGA = ('-', '‐', '‑')  # trattino ascii + varianti unicode tipografiche


def _sembra_sillabazione(parola: str) -> bool:
    """Un trattino a fine riga indica sillabazione tipografica solo se
    quel che lo precede è testo alfabetico vero e proprio (esclude trattini
    isolati usati come elenco puntato, o parole con trattino che sono
    genuinamente composte come "video-conferenza" scritte per intero su
    un'unica riga, che qui non arriverebbero comunque spezzate)."""
    prefisso = parola[:-1]
    return len(prefisso) >= 2 and prefisso.isalpha()


def _ricongiungi_sillabazioni(righe_paragrafo: list) -> list:
    """
    Riunisce in un'unica parola le sillabazioni tipografiche: quando
    l'ultima parola di una riga termina con un trattino che sembra
    indicare una parola spezzata a fine riga (es. "documenta-" seguito da
    "zione" sulla riga successiva), le due parti vengono unite in
    "documentazione", eliminando il trattino e l'a-capo indesiderato,
    invece di lasciarle unite da un semplice spazio ("documenta- zione").

    righe_paragrafo: lista di righe fisiche, ciascuna una lista di parole
    (dict con almeno 'testo' e 'stile'), nell'ordine di lettura.
    Restituisce una lista piatta di parole "finali".
    """
    parole_finali = []
    sillabazione_in_sospeso = False

    for riga in righe_paragrafo:
        for indice, p in enumerate(riga):
            if indice == 0 and sillabazione_in_sospeso and parole_finali:
                precedente = parole_finali[-1]
                precedente['testo'] = precedente['testo'][:-1] + p['testo']
                sillabazione_in_sospeso = False
            else:
                parole_finali.append(dict(p))

            if indice == len(riga) - 1:
                ultima = parole_finali[-1]['testo'] if parole_finali else ""
                sillabazione_in_sospeso = (
                    ultima.endswith(_CARATTERI_TRATTINO_FINE_RIGA)
                    and _sembra_sillabazione(ultima)
                )

    return parole_finali


def _trova_soglia_naturale_paragrafo(gaps: list, dimensione_font_fallback: float = 12.0,
                                       precisione: float = 0.5,
                                       rapporto_minimo: float = 1.15,
                                       gap_massimo_normale: float = 60.0) -> float:
    """
    Determina automaticamente, dai gap verticali osservati TRA LE RIGHE
    DELLA SELEZIONE STESSA, quale spazio verticale rappresenta un vero
    a-capo di paragrafo e quale è solo interlinea normale.

    Non usa una soglia fissa (es. "1.8 volte la dimensione del font"),
    perché il rapporto tra interlinea normale e spazio di paragrafo varia
    troppo da un PDF all'altro (in alcuni documenti un nuovo paragrafo ha
    uno spazio quasi 4 volte l'interlinea, in altri appena 1.8 volte: una
    soglia fissa che funziona su un documento fallisce sull'altro).

    Si individua invece il salto RELATIVO più netto tra i valori di gap
    effettivamente presenti nel documento (arrotondati per tolleranza):
    tutti i gap sotto quel salto sono interlinea normale (anche se
    variano già un po' tra loro), tutti quelli sopra sono considerati un
    nuovo paragrafo. Se non emerge alcun salto abbastanza netto (rapporto
    minimo non raggiunto), non viene individuata alcuna interruzione: si
    presume un unico paragrafo continuo.

    Se la selezione è troppo piccola per fornire abbastanza varietà di
    gap su cui basare questo confronto (es. select di sole 2-3 righe), si
    ricade su una soglia approssimativa basata sulla dimensione del
    carattere, invece di rinunciare e assumere erroneamente "nessuna
    interruzione".
    """
    valori = sorted(set(
        round(g / precisione) * precisione
        for g in gaps if 0 < g <= gap_massimo_normale
    ))
    gap_oltre_soglia_normale = [g for g in gaps if g > gap_massimo_normale]

    if len(valori) < 2:
        # Dati insufficienti per un confronto affidabile: fallback basato
        # sulla dimensione del font, invece di rinunciare del tutto
        soglia = dimensione_font_fallback * 1.6
        if gap_oltre_soglia_normale:
            soglia = min(soglia, min(gap_oltre_soglia_normale))
        return soglia

    miglior_rapporto = 1.0
    soglia = float('inf')
    for i in range(1, len(valori)):
        precedente, corrente = valori[i - 1], valori[i]
        if precedente <= 0:
            continue
        rapporto = corrente / precedente
        if rapporto > miglior_rapporto:
            miglior_rapporto = rapporto
            soglia = (precedente + corrente) / 2

    if miglior_rapporto < rapporto_minimo:
        soglia = dimensione_font_fallback * 1.6

    if gap_oltre_soglia_normale:
        soglia = min(soglia, min(gap_oltre_soglia_normale))

    return soglia


def _rect_contiene_centro(rects, cx, cy) -> bool:
    return any(r.x0 <= cx <= r.x1 and r.y0 <= cy <= r.y1 for r in rects)


def _indici_parole(parole, rects) -> set:
    """Posizioni (nell'elenco parole della pagina) delle parole nei rettangoli"""
    return {i for i, w in enumerate(parole)
            if _rect_contiene_centro(rects, (w[0] + w[2]) / 2, (w[1] + w[3]) / 2)}


def _distanza_da_polilinea(px, py, punti) -> float:
    if len(punti) == 1:
        return ((px - punti[0][0]) ** 2 + (py - punti[0][1]) ** 2) ** 0.5
    migliore = float("inf")
    for (ax, ay), (bx, by) in zip(punti, punti[1:]):
        dx, dy = bx - ax, by - ay
        l2 = dx * dx + dy * dy
        t = 0.0 if l2 == 0 else max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / l2))
        d = ((px - (ax + t * dx)) ** 2 + (py - (ay + t * dy)) ** 2) ** 0.5
        migliore = min(migliore, d)
    return migliore


def _indici_parole_sotto_tratti(parole, tratti, spessore) -> set:
    """Posizioni delle parole il cui centro cade sotto uno dei tratti di pennarello"""
    mezzo = float(spessore) / 2
    risultato = set()
    for i, w in enumerate(parole):
        cx, cy = (w[0] + w[2]) / 2, (w[1] + w[3]) / 2
        if any(_distanza_da_polilinea(cx, cy, t) <= mezzo for t in tratti):
            risultato.add(i)
    return risultato


def estrai_frammento_strutturato(pagina_fitz, rect_pdf, indici=None) -> Tuple[str, str]:
    """
    Estrae il contenuto di un rettangolo come vero testo (non un'immagine):
    resta selezionabile, copiabile e ricercabile nel PDF esportato, con la
    formattazione originale approssimata quando rilevabile (dimensione del
    carattere, grassetto, corsivo).

    Le parole incluse sono scelte in base al centro del loro bounding box
    (evita di includere frammenti di caratteri "tagliati a metà" quando il
    rettangolo attraversa una riga solo in parte, cosa che capita con il
    ritaglio diretto per rettangolo di PyMuPDF). Lo stile di ciascuna
    parola viene recuperato incrociandola con i blocchi "dict" a pagina
    intera (non ritagliati, per lo stesso motivo).

    Restituisce (html, testo_semplice). Se il rettangolo non contiene
    testo estraibile (es. una figura/foto), entrambi sono stringa vuota:
    il chiamante può allora ricorrere a un ritaglio immagine come fallback.
    """
    # Se "indici" e' dato, le parole sono quelle in quelle posizioni (usato per i
    # tratti di pennarello); altrimenti quelle nel/i rettangolo/i
    rects = ([] if indici is not None else
             (list(rect_pdf) if isinstance(rect_pdf, (list, tuple)) else [rect_pdf]))
    parole = pagina_fitz.get_text("words")
    selezionate = []
    for i_parola, (x0, y0, x1, y1, parola, blocco, riga, num) in enumerate(parole):
        cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
        dentro = (i_parola in indici) if indici is not None else _rect_contiene_centro(rects, cx, cy)
        if dentro:
            selezionate.append({
                'bbox': fitz.Rect(x0, y0, x1, y1), 'testo': parola,
                'blocco': blocco, 'riga': riga, 'num': num,
            })

    if not selezionate:
        return "", ""

    info = pagina_fitz.get_text("dict")
    spans_pagina = []
    for blocco_d in info.get("blocks", []):
        for riga_d in blocco_d.get("lines", []):
            for span in riga_d.get("spans", []):
                spans_pagina.append({
                    'bbox': fitz.Rect(span['bbox']),
                    'font': span['font'],
                    'size': span['size'],
                    'flags': span['flags'],
                })

    def trova_stile(bbox_parola):
        centro = fitz.Point((bbox_parola.x0 + bbox_parola.x1) / 2,
                             (bbox_parola.y0 + bbox_parola.y1) / 2)
        for s in spans_pagina:
            if s['bbox'].contains(centro):
                return s
        return None

    for p in selezionate:
        p['stile'] = trova_stile(p['bbox'])

    def stile_a_css(stile):
        if not stile:
            return ""
        flags = stile['flags']
        font_nome = stile['font'].lower()
        grassetto = bool(flags & 16) or 'bold' in font_nome
        corsivo = bool(flags & 2) or 'italic' in font_nome or 'oblique' in font_nome
        css = f"font-size:{stile['size']:.1f}pt;"
        if grassetto:
            css += "font-weight:bold;"
        if corsivo:
            css += "font-style:italic;"
        return css

    # Raggruppa le parole in righe fisiche (per calcolare le posizioni
    # verticali), poi decide dove inserire davvero un a-capo di paragrafo
    # in base allo spazio verticale tra una riga e la successiva, non in
    # base ai confini di "blocco" di PyMuPDF: in alcuni PDF (es. testi
    # giustificati o con interlinea particolare) PyMuPDF crea un nuovo
    # blocco quasi ad ogni singola riga fisica, quindi il confine di
    # blocco NON corrisponde in modo affidabile a un vero paragrafo. Un
    # vero nuovo paragrafo mostra invece uno spazio verticale nettamente
    # maggiore dell'interlinea normale tra le righe di una stessa frase:
    # è questo il segnale che si usa qui.
    righe_map: Dict[Tuple[int, int], list] = {}
    for p in selezionate:
        righe_map.setdefault((p['blocco'], p['riga']), []).append(p)

    righe_ordinate = []
    for chiave in sorted(righe_map.keys()):
        parole_riga = sorted(righe_map[chiave], key=lambda p: p['num'])
        righe_ordinate.append({
            'parole': parole_riga,
            'y0': min(p['bbox'].y0 for p in parole_riga),
            'y1': max(p['bbox'].y1 for p in parole_riga),
        })

    # La soglia che distingue "interlinea normale" da "vero a capo di
    # paragrafo" viene calcolata dai gap effettivamente osservati in
    # QUESTA selezione (vedi _trova_soglia_naturale_paragrafo), non da un
    # rapporto fisso: il rapporto tra le due varia troppo da un PDF
    # all'altro perché un valore fisso funzioni in modo affidabile ovunque.
    gaps_osservati = [
        righe_ordinate[i]['y0'] - righe_ordinate[i - 1]['y1']
        for i in range(1, len(righe_ordinate))
    ]
    dimensioni_font = [
        p['stile']['size'] for riga in righe_ordinate for p in riga['parole'] if p['stile']
    ]
    dimensione_mediana = sorted(dimensioni_font)[len(dimensioni_font) // 2] if dimensioni_font else 12.0
    soglia_nuovo_paragrafo = _trova_soglia_naturale_paragrafo(gaps_osservati, dimensione_mediana)

    paragrafi = []  # lista di paragrafi, ciascuno una lista di righe (liste di parole)
    paragrafo_corrente = []
    riga_precedente = None
    for riga in righe_ordinate:
        if riga_precedente is not None:
            gap = riga['y0'] - riga_precedente['y1']
            if gap > soglia_nuovo_paragrafo:
                paragrafi.append(paragrafo_corrente)
                paragrafo_corrente = []
        paragrafo_corrente.append(riga['parole'])
        riga_precedente = riga
    if paragrafo_corrente:
        paragrafi.append(paragrafo_corrente)

    pezzi_html = []
    pezzi_testo = []
    for righe_paragrafo in paragrafi:
        parole_paragrafo = _ricongiungi_sillabazioni(righe_paragrafo)
        spans_html = [
            f'<span style="{stile_a_css(p["stile"])}">{html_lib.escape(p["testo"])}</span>'
            for p in parole_paragrafo
        ]
        pezzi_html.append(
            '<p style="margin:0 0 0.3em 0; text-align:justify; text-justify:inter-word;">'
            + ' '.join(spans_html) + '</p>'
        )
        pezzi_testo.append(' '.join(p['testo'] for p in parole_paragrafo))

    return ''.join(pezzi_html), '\n'.join(pezzi_testo)


def crea_qimage_regione(pagina_fitz, rect_pdf, fattore_qualita: int = 3) -> QImage:
    """Ritaglia la regione della pagina come QImage (per gli appunti)"""
    with nascondi_annotazioni_app(pagina_fitz):
        pix = pagina_fitz.get_pixmap(
            clip=rect_pdf, matrix=fitz_matrice(fattore_qualita),
            colorspace=fitz.csRGB, alpha=False)
    return QImage(pix.samples, pix.width, pix.height, pix.stride, QImage.Format_RGB888).copy()


def crea_data_uri_regione(pagina_fitz, rect_pdf, fattore_qualita: int = 3) -> str:
    """Ritaglia la regione della pagina come immagine ad alta risoluzione
    e la restituisce come data URI PNG. Usata solo come fallback quando
    una porzione selezionata non contiene testo estraibile (es. una
    figura/foto): per il testo si usa invece estrai_frammento_strutturato,
    che mantiene un vero testo selezionabile e ricercabile."""
    with nascondi_annotazioni_app(pagina_fitz):
        pix = pagina_fitz.get_pixmap(
            clip=rect_pdf,
            matrix=fitz_matrice(fattore_qualita),
            colorspace=fitz.csRGB,
            alpha=False,
        )
    png_bytes = pix.tobytes("png")
    b64 = base64.b64encode(png_bytes).decode('ascii')
    return f"data:image/png;base64,{b64}"


_SEGNALIBRO_PNG = {}


def segnalibro_png_data_uri() -> str:
    """Il segno del segnalibro come piccola immagine PNG (data URI): cosi' compare
    identico nel PDF esportato qualunque sia il motore di stampa e senza dipendere
    dai caratteri emoji installati"""
    if 'uri' not in _SEGNALIBRO_PNG:
        from PyQt5.QtCore import QBuffer, QIODevice
        img = QImage(30, 48, QImage.Format_ARGB32)
        img.fill(Qt.transparent)
        p = QPainter(img)
        p.setRenderHint(QPainter.Antialiasing, True)
        forma = QPainterPath()
        forma.moveTo(2, 2)
        forma.lineTo(28, 2)
        forma.lineTo(28, 46)
        forma.lineTo(15, 34)
        forma.lineTo(2, 46)
        forma.closeSubpath()
        p.setPen(QPen(QColor(110, 10, 10), 2.0))
        p.setBrush(QBrush(Config.COLORE_SEGNALIBRO))
        p.drawPath(forma)
        p.end()
        buf = QBuffer()
        buf.open(QIODevice.WriteOnly)
        img.save(buf, "PNG")
        _SEGNALIBRO_PNG['uri'] = ("data:image/png;base64,"
                                  + base64.b64encode(bytes(buf.data())).decode('ascii'))
    return _SEGNALIBRO_PNG['uri']


def fitz_matrice(fattore: float):
    return fitz.Matrix(fattore, fattore)


# ============================================================================
# ANNOTAZIONI PDF STANDARD (visibili anche in Acrobat Reader, Foxit, ecc.)
# ============================================================================
def _canale_intensita(c: float, k: float) -> float:
    """Canale colore 0-1 con intensita' k: si scala la quantita' di "inchiostro"
    (1 - c) come farebbe un evidenziatore piu' o meno carico; il bianco resta bianco"""
    return min(1.0, max(0.0, 1.0 - (1.0 - c) * k))


def info_colore(chiave) -> dict:
    """Dati del colore di evidenziazione (giallo se la chiave non e' valida), con
    le intensita' di Config.INTENSITA_* gia' applicate a "schermo", "pdf" e "voce"."""
    meta = None
    if isinstance(chiave, str) and "#" in chiave:      # "rossoblu#alto" / "rossoblu#basso"
        chiave, meta = chiave.split("#", 1)
    base = Config.COLORI_EVIDENZIAZIONE.get(
        chiave, Config.COLORI_EVIDENZIAZIONE[Config.COLORE_PREDEFINITO])
    if meta and isinstance(base.get(meta), dict):
        base = {**base, **base[meta]}
    g = Config.INTENSITA_EVIDENZIAZIONE
    k_schermo = max(0.0, g * Config.INTENSITA_SCHERMO)
    k_pdf = max(0.0, g * Config.INTENSITA_PDF)
    k_elenco = max(0.0, g * Config.INTENSITA_ELENCO)
    dati = dict(base)
    if k_schermo != 1.0:
        c = QColor(base["schermo"])
        c.setAlpha(min(255, max(0, round(c.alpha() * k_schermo))))
        dati["schermo"] = c
    if k_pdf != 1.0:
        dati["pdf"] = tuple(_canale_intensita(x, k_pdf) for x in base["pdf"])
    if k_elenco != 1.0:
        v = base["voce"]
        dati["voce"] = QColor(
            round(_canale_intensita(v.redF(), k_elenco) * 255),
            round(_canale_intensita(v.greenF(), k_elenco) * 255),
            round(_canale_intensita(v.blueF(), k_elenco) * 255))
    return dati


def colore_sottolineatura_qt(chiave) -> QColor:
    d = Config.COLORI_SOTTOLINEATURA.get(
        chiave, Config.COLORI_SOTTOLINEATURA[Config.COLORE_SOTTOLINEATURA_PREDEFINITO])
    return QColor(d["colore"])


def colore_bicolore(chiave) -> bool:
    """True se il colore e' a due meta' (alto/basso), come "rossoblu" """
    d = Config.COLORI_EVIDENZIAZIONE.get(chiave)
    return bool(d) and isinstance(d.get("alto"), dict) and isinstance(d.get("basso"), dict)


def _normale_su(p0, p1):
    """Normale unitaria del segmento p0-p1 rivolta verso l'alto (y minore); per un
    segmento verticale, verso sinistra. None se il segmento ha lunghezza nulla."""
    dx, dy = p1[0] - p0[0], p1[1] - p0[1]
    n = math.hypot(dx, dy)
    if n < 1e-9:
        return None
    nx, ny = dy / n, -dx / n
    if ny > 1e-9 or (abs(ny) <= 1e-9 and nx > 0):
        nx, ny = -nx, -ny
    return nx, ny


def polilinea_spostata(punti, d: float) -> list:
    """La spezzata spostata di d (positivo = verso l'alto) lungo la sua normale:
    e' la linea di mezzo di una delle due meta' di un tratto a colore doppio."""
    pts = [tuple(p) for i, p in enumerate(punti) if i == 0 or tuple(p) != tuple(punti[i - 1])]
    if len(pts) < 2:
        return [(pts[0][0], pts[0][1] - d)] if pts else []
    seg = [_normale_su(pts[i], pts[i + 1]) for i in range(len(pts) - 1)]
    risultato = []
    for i, p in enumerate(pts):
        a = seg[i - 1] if i > 0 else None
        b = seg[i] if i < len(seg) else None
        if a is None:
            v = b
        elif b is None:
            v = a
        else:
            sx, sy = a[0] + b[0], a[1] + b[1]
            n = math.hypot(sx, sy)
            if n < 1e-6:
                v = a
            else:
                ux, uy = sx / n, sy / n
                coseno = max(0.5, ux * a[0] + uy * a[1])   # limita l'allungamento agli angoli
                v = (ux / coseno, uy / coseno)
        risultato.append((p[0] + v[0] * d, p[1] + v[1] * d))
    return risultato


def contorno_parentesi(punti, spessore: float) -> list:
    """Contorno (poligono) di una parentesi quadra con le due estremita' a punta di
    freccia rivolta verso il testo. punti = i 4 punti di _punti_parentesi:
    [estremo alto, asta alta, asta bassa, estremo basso]; spessore = spessore del tratto."""
    pts = [(float(p[0]), float(p[1])) for p in punti]
    if abs(pts[2][0] - pts[1][0]) > abs(pts[2][1] - pts[1][1]):
        # Parentesi ruotata di 90/270 gradi (asta orizzontale): si costruisce il
        # contorno trasposto (asta verticale) e lo si riporta indietro
        tp = [(y, x) for x, y in pts]
        if tp[0][1] > tp[3][1]:
            tp = tp[::-1]                 # l'asta va da y minore a y maggiore
        t = contorno_parentesi(tp, spessore)
        return [(y, x) for x, y in t]
    (xe, y0), (x, _), (_, y1), _ = pts
    h = spessore / 2
    sg = 1 if xe > x else -1
    xo, xi = x - sg * h, x + sg * h                  # lato esterno / interno dell'asta
    lung = min(spessore, max(0.0, abs(xe - x) - h))  # lunghezza della punta
    H = spessore * 0.9                               # semialtezza della base della punta
    xs = xe - sg * lung                              # dove inizia la punta
    return [(xo, y0 - h), (xs, y0 - h), (xs, y0 - H), (xe, y0), (xs, y0 + H), (xs, y0 + h),
            (xi, y0 + h), (xi, y1 - h),
            (xs, y1 - h), (xs, y1 - H), (xe, y1), (xs, y1 + H), (xs, y1 + h), (xo, y1 + h)]


def ritaglia_poligono_y(poly, y_taglio: float, sopra: bool) -> list:
    """La parte del poligono sopra (y minore) o sotto la quota y_taglio"""
    def dentro(q):
        return q[1] <= y_taglio if sopra else q[1] >= y_taglio
    risultato = []
    for i, b in enumerate(poly):
        a = poly[i - 1]
        if dentro(a) != dentro(b):
            t = (y_taglio - a[1]) / (b[1] - a[1])
            risultato.append((a[0] + t * (b[0] - a[0]), y_taglio))
        if dentro(b):
            risultato.append(b)
    return risultato


def poligoni_meta_tratto_pdf(punti, spessore: float, parentesi: bool, chiave: str) -> list:
    """Le due meta' di un tratto a colore doppio come poligoni pieni (bordi netti,
    senza le estremita' tonde delle annotazioni "inchiostro", che si sovrapporrebbero):
    [(chiave_parte, [punti]), ...]. Tratto normale: striscia superiore e inferiore
    lungo la direzione del tratto. Parentesi: meta' alta e meta' bassa della parentesi."""
    punti = [(float(p[0]), float(p[1])) for p in punti]
    if len(punti) == 1:
        punti.append((punti[0][0] + 0.1, punti[0][1]))
    h = spessore / 2
    if parentesi and len(punti) == 4:
        contorno = contorno_parentesi(punti, spessore)
        ys_c = [q[1] for q in contorno]
        ym = (min(ys_c) + max(ys_c)) / 2
        return [(chiave + "#alto_par", ritaglia_poligono_y(contorno, ym, True)),
                (chiave + "#basso_par", ritaglia_poligono_y(contorno, ym, False))]
    ov = 0.1        # le due strisce si sovrappongono appena, per non lasciare filo chiaro
    e_alto = polilinea_spostata(punti, h)
    e_mezzo_su = polilinea_spostata(punti, -ov)
    e_mezzo_giu = polilinea_spostata(punti, ov)
    e_basso = polilinea_spostata(punti, -h)
    return [(chiave + "#alto", e_alto + e_mezzo_su[::-1]),
            (chiave + "#basso", e_mezzo_giu + e_basso[::-1])]


def geometria_freccia(x0, y0, x1, y1, spessore: float):
    """Punta di freccia all'estremita' (x1, y1) di una linea. Restituisce
    ((xb, yb), [punta, lato1, lato2]): la linea va disegnata fino alla base (xb, yb)
    e il triangolo riempito completa la freccia. Unita' di misura qualsiasi
    (qui punti PDF). None se la linea ha lunghezza nulla."""
    dx, dy = x1 - x0, y1 - y0
    lung = math.hypot(dx, dy)
    if lung < 1e-6:
        return None
    ux, uy = dx / lung, dy / lung
    testa = min(max(8.0, spessore * 5.0), lung * 0.6)
    mezza = testa * 0.4
    bx, by = x1 - ux * testa, y1 - uy * testa
    nx, ny = -uy, ux
    return (bx, by), [(x1, y1), (bx + nx * mezza, by + ny * mezza), (bx - nx * mezza, by - ny * mezza)]


def _annotazione_dell_app(annot) -> bool:
    try:
        return annot.info.get("title", "") == Config.AUTORE_ANNOTAZIONI
    except Exception:
        return False


def annotazioni_dell_app(pagina_fitz) -> list:
    """Le annotazioni di questa pagina create da questo programma"""
    try:
        return [a for a in (pagina_fitz.annots() or []) if _annotazione_dell_app(a)]
    except Exception:
        return []


def documento_ha_annotazioni_app(doc) -> bool:
    for pagina in doc:
        if annotazioni_dell_app(pagina):
            return True
    return False


class nascondi_annotazioni_app:
    """Context manager: durante il rendering nasconde le annotazioni create
    da questo programma, perche' le evidenziazioni le disegna gia' il canvas
    (altrimenti sullo schermo risulterebbero sovrapposte e piu' scure)."""
    def __init__(self, pagina_fitz):
        self.pagina = pagina_fitz
        self._salvate = []

    def __enter__(self):
        for a in annotazioni_dell_app(self.pagina):
            try:
                self._salvate.append((a, a.flags))
                a.set_flags(a.flags | fitz.PDF_ANNOT_IS_HIDDEN)
            except Exception:
                pass
        return self

    def __exit__(self, *exc):
        for a, flags in self._salvate:
            try:
                a.set_flags(flags)
            except Exception:
                pass
        self._salvate = []
        return False


def _quad_righe_testo(pagina_fitz, rect_pdf) -> list:
    """Un rettangolo per ogni riga di testo compresa in rect_pdf (stesso
    criterio di estrai_frammento_strutturato: centro della parola nel
    rettangolo). Le parole della stessa riga vengono unite, cosi' l'evidenziazione
    non ha buchi tra una parola e l'altra."""
    rects = list(rect_pdf) if isinstance(rect_pdf, (list, tuple)) else [rect_pdf]
    righe = {}
    for x0, y0, x1, y1, _parola, blocco, riga, _num in pagina_fitz.get_text("words"):
        cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
        if _rect_contiene_centro(rects, cx, cy):
            r = fitz.Rect(x0, y0, x1, y1)
            chiave = (blocco, riga)
            righe[chiave] = (righe[chiave] | r) if chiave in righe else r
    return [r.quad for r in righe.values()]


def _annotazioni_forma(pagina, f, rgb, sp) -> None:
    """Scrive nella pagina le annotazioni standard di una forma (rettangolo, cerchio, freccia multi-segmento)"""
    pts = [(float(x), float(y)) for x, y in f.tratto]

    def firma(a):
        a.set_info(title=Config.AUTORE_ANNOTAZIONI)
        a.update()

    if f.forma in ("rett", "cerchio"):
        r = fitz.Rect(min(pts[0][0], pts[1][0]), min(pts[0][1], pts[1][1]),
                      max(pts[0][0], pts[1][0]), max(pts[0][1], pts[1][1]))
        if r.width < 1:
            r.x1 = r.x0 + 1
        if r.height < 1:
            r.y1 = r.y0 + 1
        a = pagina.add_rect_annot(r) if f.forma == "rett" else pagina.add_circle_annot(r)
        a.set_colors(stroke=rgb)
        a.set_border(width=sp)
        firma(a)
    elif f.forma == "multi" and len(pts) >= 2:
        geo = geometria_freccia(pts[-2][0], pts[-2][1], pts[-1][0], pts[-1][1], sp)
        linea = (pts[:-1] + [geo[0]]) if geo else pts
        a = pagina.add_polyline_annot([fitz.Point(x, y) for x, y in linea])
        a.set_colors(stroke=rgb)
        a.set_border(width=sp)
        firma(a)
        if geo:
            p = pagina.add_polygon_annot([fitz.Point(x, y) for x, y in geo[1]])
            p.set_colors(stroke=rgb, fill=rgb)
            p.set_border(width=0)
            firma(p)


def sincronizza_annotazioni_pdf(doc, porzioni) -> None:
    """Allinea le annotazioni standard del PDF alle porzioni indicate:
    toglie quelle create in precedenza da questo programma e le ricrea.
    Le annotazioni di altri programmi restano intatte."""
    for pagina in doc:
        for a in annotazioni_dell_app(pagina):
            pagina.delete_annot(a)

    for f in porzioni:
        if (not (0 <= f.pagina < doc.page_count) or getattr(f, "segnalibro", False)
                or getattr(f, "collegamento", None)):
            continue
        pagina = doc[f.pagina]
        annotazioni = []
        if f.sottolineatura and f.tratto and len(f.tratto) >= 2:
            (ux0, uy0), (ux1, uy1) = f.tratto[0], f.tratto[1]
            qc = colore_sottolineatura_qt(f.colore_sott)
            rgb_s = (qc.redF(), qc.greenF(), qc.blueF())
            sp_s = float(f.spessore or Config.SPESSORE_SOTTOLINEATURA_PT)
            if f.forma:
                _annotazioni_forma(pagina, f, rgb_s, sp_s)
                continue
            geo = geometria_freccia(ux0, uy0, ux1, uy1, sp_s) if f.freccia else None
            if geo is not None:
                # freccia: linea fino alla base della punta + triangolo pieno
                (bx, by), triangolo = geo
                annot = pagina.add_line_annot(fitz.Point(ux0, uy0), fitz.Point(bx, by))
                annot.set_colors(stroke=rgb_s)
                annot.set_border(width=sp_s)
                annot.set_info(title=Config.AUTORE_ANNOTAZIONI)
                annot.update()
                punta = pagina.add_polygon_annot([fitz.Point(x, y) for x, y in triangolo])
                punta.set_colors(stroke=rgb_s, fill=rgb_s)
                punta.set_border(width=0)
                punta.set_info(title=Config.AUTORE_ANNOTAZIONI)
                punta.update()
                continue
            annot = pagina.add_line_annot(fitz.Point(ux0, uy0), fitz.Point(ux1, uy1))
            annot.set_colors(stroke=rgb_s)
            annot.set_border(width=sp_s)
            annot.set_info(title=Config.AUTORE_ANNOTAZIONI)
            annot.update()
            continue
        if f.tratto:
            per_colore = {}     # chiave colore -> spezzate
            poligoni = []       # (chiave parte, punti) dei tratti a colore doppio
            spessore_pt = float(f.spessore or Config.SPESSORE_EVIDENZIATORE_PT)
            for t, c in zip(f.tutti_tratti(), f.colori_tratti()):
                punti = [(float(x), float(y)) for x, y in t]
                if f.parentesi and len(punti) == 4:      # parentesi a punta di freccia
                    if colore_bicolore(c):
                        poligoni += poligoni_meta_tratto_pdf(punti, spessore_pt, True, c)
                    else:
                        poligoni.append((c, contorno_parentesi(punti, spessore_pt)))
                    continue
                if colore_bicolore(c):
                    poligoni += poligoni_meta_tratto_pdf(punti, spessore_pt, False, c)
                    continue
                if len(punti) == 1:
                    punti.append((punti[0][0] + 0.1, punti[0][1]))
                per_colore.setdefault(c, []).append(punti)
            for chiave_parte, pts in poligoni:
                annot = pagina.add_polygon_annot(pts)
                annot.set_colors(stroke=info_colore(chiave_parte)["pdf"],
                                 fill=info_colore(chiave_parte)["pdf"])
                annot.set_border(width=0)
                annot.set_opacity(info_colore(chiave_parte).get(
                    "opacita_pdf", Config.OPACITA_TRATTO_ANNOTAZIONI))
                try:
                    annot.set_blendmode("Multiply")
                except Exception:
                    pass
                annotazioni.append(annot)
            for c, tratti_ink in per_colore.items():
                annot = pagina.add_ink_annot(tratti_ink)
                annot.set_border(width=spessore_pt)
                annot.set_colors(stroke=info_colore(c)["pdf"])
                annot.set_opacity(Config.OPACITA_TRATTO_ANNOTAZIONI)
                try:
                    annot.set_blendmode("Multiply")   # il testo sotto resta nero
                except Exception:
                    pass
                annotazioni.append(annot)
        rects = f.rettangoli_testo()
        if rects:
            per_colore = {}
            for r, c in zip(rects, f.colori_rettangoli()):
                per_colore.setdefault(c, []).append(r)
            for c, gruppo in per_colore.items():
                quads = _quad_righe_testo(pagina, gruppo) if f.testo else []
                if not quads:
                    quads = [fitz.Rect(r).quad for r in gruppo]  # senza testo: rettangolo
                if colore_bicolore(c):
                    # colore doppio: meta' alta di ogni riga in un colore, meta' bassa nell'altro
                    alte, basse = [], []
                    for q in quads:
                        rq = fitz.Rect(q.rect)
                        ym = (rq.y0 + rq.y1) / 2
                        alte.append(fitz.Rect(rq.x0, rq.y0, rq.x1, ym).quad)
                        basse.append(fitz.Rect(rq.x0, ym, rq.x1, rq.y1).quad)
                    for chiave_parte, parte in ((c + "#alto", alte), (c + "#basso", basse)):
                        annot = pagina.add_highlight_annot(quads=parte)
                        annot.set_colors(stroke=info_colore(chiave_parte)["pdf"])
                        annot.set_opacity(info_colore(chiave_parte).get("opacita_pdf", 1.0))
                        annotazioni.append(annot)
                    continue
                annot = pagina.add_highlight_annot(quads=quads)
                annot.set_colors(stroke=info_colore(c)["pdf"])
                annotazioni.append(annot)
        for annot in annotazioni:
            annot.set_info(title=Config.AUTORE_ANNOTAZIONI)
            annot.update()


# ============================================================================
# SEGNALIBRI PDF (indice navigabile in Foxit, Acrobat, ecc.)
# ============================================================================
def documento_ha_segnalibri_app(doc) -> bool:
    try:
        return any(v[0] == 1 and v[1] in (Config.TITOLO_SEGNALIBRI_RACCOLTA,
                                          Config.TITOLO_SEGNALIBRI_UTENTE)
                   for v in doc.get_toc(simple=False))
    except Exception:
        return False


def _titolo_segnalibro(f) -> str:
    testo = " ".join(((f.segn_titolo if f.segnalibro and f.segn_titolo else f.testo) or "").split())
    if len(testo) > Config.SEGNALIBRO_MAX_CARATTERI:
        testo = testo[:Config.SEGNALIBRO_MAX_CARATTERI].rstrip() + "…"
    if not testo:
        testo = "[evidenziazione su immagine]" if f.tratto else "[immagine]"
    return f"p. {f.pagina + 1} — {testo}"


_MANTIENI = object()


def modifica_voce_indice(doc, idx, titolo_atteso, titolo=None, colore=_MANTIENI,
                         destinazione=None) -> bool:
    """Cambia titolo e/o colore di una voce dell'indice nativo del PDF (idx =
    posizione in doc.get_toc). colore: (r, g, b) in 0..1, None = nessun colore.
    Le altre voci, e il loro stato aperto/chiuso, restano come sono."""
    try:
        toc = doc.get_toc(simple=False)
        if not (0 <= idx < len(toc)) or str(toc[idx][1] or "") != titolo_atteso:
            return False
        voci = [[v[0], v[1], v[2], dict(v[3]) if len(v) > 3 else {}] for v in toc]
        chiuse = [bool(v[3].get("collapse")) for v in voci]
        if titolo is not None:
            voci[idx][1] = titolo
        if colore is not _MANTIENI:
            if colore is None:
                voci[idx][3].pop("color", None)
            else:
                voci[idx][3]["color"] = tuple(colore)
        if destinazione is not None:
            pagina, (x, y) = destinazione
            det = {k: val for k, val in voci[idx][3].items()
                   if k in ("color", "bold", "italic", "collapse")}
            det.update({"kind": fitz.LINK_GOTO, "to": fitz.Point(x, y), "zoom": 0})
            voci[idx][2] = pagina + 1
            voci[idx][3] = det
        _scrivi_toc(doc, voci, chiuse)
        return True
    except Exception:
        return False


def _scrivi_toc(doc, voci, chiuse):
    """Scrive l'indice mantenendo chiuse le voci indicate"""
    doc.set_toc(voci, collapse=0)
    if any(chiuse):
        risultato = doc.get_toc(simple=False)
        for i, chiusa in enumerate(chiuse):
            if chiusa and i < len(risultato):
                xref = risultato[i][3]["xref"]
                n = int(doc.xref_get_key(xref, "Count")[1])
                if n > 0:
                    doc.xref_set_key(xref, "Count", str(-n))


def elimina_voce_indice_pdf(doc, idx, titolo_atteso) -> bool:
    """Toglie una voce dall'indice nativo; le sue voci figlie salgono di un livello"""
    try:
        toc = doc.get_toc(simple=False)
        if not (0 <= idx < len(toc)) or str(toc[idx][1] or "") != titolo_atteso:
            return False
        voci = [[v[0], v[1], v[2], dict(v[3]) if len(v) > 3 else {}] for v in toc]
        livello = voci[idx][0]
        j = idx + 1
        while j < len(voci) and voci[j][0] > livello:
            voci[j][0] -= 1
            j += 1
        del voci[idx]
        chiuse = [bool(v[3].get("collapse")) for v in voci]
        if not voci:
            doc.set_toc([])
        else:
            _scrivi_toc(doc, voci, chiuse)
        return True
    except Exception:
        return False


def sincronizza_segnalibri_pdf(doc, porzioni) -> bool:
    """Allinea i segnalibri del PDF alle porzioni indicate: toglie il gruppo
    creato in precedenza da questo programma e lo ricrea in coda all'indice.
    I segnalibri di altri programmi (o dell'autore del PDF) restano intatti,
    compreso il loro stato aperto/chiuso. Restituisce False se non e' riuscito
    (in tal caso l'indice originale non viene modificato)."""
    try:
        toc = doc.get_toc(simple=False)
        altri, saltando = [], False
        for v in toc:
            if v[0] == 1:
                saltando = (v[1] in (Config.TITOLO_SEGNALIBRI_RACCOLTA,
                                     Config.TITOLO_SEGNALIBRI_UTENTE))
            if not saltando:
                altri.append([v[0], v[1], v[2], dict(v[3]) if len(v) > 3 else {}])
        chiuse = [bool(v[3].get("collapse")) for v in altri]

        nuovo = list(altri)
        tutte = [f for f in (porzioni or [])
                 if not getattr(f, "senza_voce", False) or getattr(f, "segnalibro", False)]
        aggiunti = False
        for titolo, elenco in (
                (Config.TITOLO_SEGNALIBRI_RACCOLTA,
                 [f for f in tutte if not getattr(f, "segnalibro", False)]),
                (Config.TITOLO_SEGNALIBRI_UTENTE,
                 [f for f in tutte if getattr(f, "segnalibro", False)])):
            if not elenco:
                continue
            aggiunti = True
            if Config.ORDINA_SEGNALIBRI_PER_POSIZIONE:
                elenco.sort(key=lambda f: (f.pagina, f.rect_pdf.y0, f.rect_pdf.x0))
            nuovo.append([1, titolo, elenco[0].pagina + 1,
                          {"kind": fitz.LINK_GOTO, "to": fitz.Point(0, 0), "zoom": 0}])
            for f in elenco:
                punto = fitz.Point(max(0, f.rect_pdf.x0 - 5), max(0, f.rect_pdf.y0 - 12))
                nuovo.append([2, _titolo_segnalibro(f), f.pagina + 1,
                              {"kind": fitz.LINK_GOTO, "to": punto, "zoom": 0}])
        if not aggiunti and (not toc or len(altri) == len(toc)):
            return True   # niente da togliere e niente da aggiungere

        if not nuovo:
            doc.set_toc([])
            return True
        # collapse=0: le voci nuove restano aperte; lo stato delle vecchie si ripristina sotto
        doc.set_toc(nuovo, collapse=0)
        if any(chiuse):
            risultato = doc.get_toc(simple=False)
            for i, chiusa in enumerate(chiuse):
                if chiusa:
                    xref = risultato[i][3]["xref"]
                    n = int(doc.xref_get_key(xref, "Count")[1])
                    if n > 0:
                        doc.xref_set_key(xref, "Count", str(-n))
        return True
    except Exception:
        return False


# ============================================================================
# RICERCA TESTUALE
# ============================================================================
TESTO_COLORI = {"nero": ((0.0, 0.0, 0.0), "Nero"), "rosso": ((0.8, 0.0, 0.0), "Rosso"),
                "blu": ((0.0, 0.25, 0.8), "Blu"), "verde": ((0.0, 0.5, 0.15), "Verde"),
                "arancio": ((0.9, 0.45, 0.0), "Arancione"), "viola": ((0.5, 0.1, 0.6), "Viola"),
                "grigio": ((0.4, 0.4, 0.4), "Grigio")}
TESTO_DIMENSIONI = (8, 9, 10, 11, 12, 14, 16, 18, 20, 24, 28, 36, 48, 72)
# Tipi di carattere del testo aggiunto: solo due, codificati nella stringa di stile con una
# maiuscola ('T' = Times New Roman, 'L' = Liberation Serif)
TESTO_FONT = {"T": "Times New Roman", "L": "Liberation Serif"}
TESTO_FONT_PREDEFINITO = "T"
# Times New Roman: nel PDF si usa il font standard Times (base-14), che ogni lettore PDF
# mostra con il proprio Times New Roman (o metricamente identico). Liberation Serif: si
# incorpora il file del font se e' installato (altrimenti si ripiega sul Times base-14).
_FONT_TESTO = {"": "tiro", "b": "tibo", "i": "tiit", "bi": "tibi"}
_FONT_LIBERATION = {"": "lib", "b": "libb", "i": "libi", "bi": "libbi"}
_FILE_LIBERATION = {"lib": "LiberationSerif-Regular.ttf", "libb": "LiberationSerif-Bold.ttf",
                    "libi": "LiberationSerif-Italic.ttf", "libbi": "LiberationSerif-BoldItalic.ttf"}
_BASE14_DI = {"lib": "tiro", "libb": "tibo", "libi": "tiit", "libbi": "tibi"}
_PERCORSI_FONT = (
    "/usr/share/fonts/truetype/liberation", "/usr/share/fonts/truetype/liberation2",
    "/usr/share/fonts/liberation", "/usr/share/fonts/liberation-fonts", "/usr/share/fonts/liberation2",
    "/usr/share/fonts/TTF", "/usr/share/fonts/truetype", "/usr/share/fonts",
    "/usr/local/share/fonts", "/Library/Fonts", "/System/Library/Fonts/Supplemental",
    "~/.fonts", "~/.local/share/fonts", "~/Library/Fonts",
    "C:/Windows/Fonts", "~/AppData/Local/Microsoft/Windows/Fonts")
_CACHE_FILE_FONT = {}


def _file_font(fontname: str):
    """Percorso del file TTF di Liberation Serif per 'lib', 'libb', 'libi', 'libbi'
    (None se non e' installato o se il font non e' Liberation)"""
    if fontname not in _FILE_LIBERATION:
        return None
    if fontname in _CACHE_FILE_FONT:
        return _CACHE_FILE_FONT[fontname]
    nome = _FILE_LIBERATION[fontname]
    trovato = None
    for cartella in _PERCORSI_FONT:
        cand = os.path.join(os.path.expanduser(cartella), nome)
        if os.path.isfile(cand):
            trovato = cand
            break
    if trovato is None:                      # ricerca nelle sottocartelle dei font di sistema
        for cartella in _PERCORSI_FONT[:8] + _PERCORSI_FONT[10:]:
            base = os.path.expanduser(cartella)
            if not os.path.isdir(base):
                continue
            for radice, _dirs, files in os.walk(base):
                if nome in files:
                    trovato = os.path.join(radice, nome)
                    break
            if trovato:
                break
    if trovato is None:                      # fontconfig, se c'e'
        try:
            stile = {"lib": "", "libb": ":bold", "libi": ":italic", "libbi": ":bold:italic"}[fontname]
            out = subprocess.run(["fc-match", "-f", "%{file}", "Liberation Serif" + stile],
                                 capture_output=True, text=True, timeout=5).stdout.strip()
            if out and os.path.isfile(out) and "liberationserif" in out.lower().replace(" ", ""):
                trovato = out
        except Exception:
            pass
    _CACHE_FILE_FONT[fontname] = trovato
    return trovato


def _font_base14(fontname: str) -> str:
    """Font standard PDF (base-14) corrispondente: serve a MuPDF e come ripiego"""
    return _BASE14_DI.get(fontname, fontname)
_SOSTITUZIONI_TESTO = {"\u2019": "'", "\u2018": "'", "\u201c": '"', "\u201d": '"',
                       "\u2013": "-", "\u2014": "-", "\u2026": "...", "\u00a0": " "}


def _testo_per_helv(testo: str) -> str:
    """I font del testo aggiunto (Times / Liberation Serif, codifica WinAnsi = cp1252) coprono
    il latino-1 piu' virgolette tipografiche, trattini, puntini ed euro: gli altri caratteri
    diventano '?'"""
    testo = testo.replace("\u00a0", " ")
    return testo.encode("cp1252", "replace").decode("cp1252")


# Sfondo e cornice del testo aggiunto: si codificano nella stringa di stile con un carattere
# ciascuno (maiuscola = sfondo, cifra = cornice), cosi' 'b' in stile continua a valere solo per il grassetto
TESTO_SFONDI = {"Y": ((1.0, 0.97, 0.60), "Giallo"), "V": ((0.65, 0.93, 0.65), "Verde"),
                "A": ((0.65, 0.87, 0.98), "Azzurro"), "R": ((1.0, 0.68, 0.68), "Rosso chiaro"),
                "O": ((1.0, 0.80, 0.55), "Arancio"), "W": ((1.0, 1.0, 1.0), "Bianco"),
                "G": ((0.87, 0.87, 0.87), "Grigio chiaro")}
TESTO_CORNICI = dict(zip("1234567", TESTO_COLORI))   # codice -> chiave di TESTO_COLORI
SPESSORE_CORNICE_TESTO = 0.5


def _normalizza_stile(stile) -> str:
    """Stile del testo aggiunto: sottoinsieme ordinato di 'b' (grassetto), 'i' (corsivo),
    'u' (sottolineato), piu' l'eventuale codice di sfondo (TESTO_SFONDI) e di cornice (TESTO_CORNICI)
    e il codice del tipo di carattere (TESTO_FONT; se manca vale Times New Roman)"""
    s = stile or ""
    sf = next((c for c in s if c in TESTO_SFONDI), "")
    co = next((c for c in s if c in TESTO_CORNICI), "")
    ft = next((c for c in s if c in TESTO_FONT), TESTO_FONT_PREDEFINITO)
    return "".join(c for c in "biu" if c in s) + sf + co + ft


def _codice_font(stile) -> str:
    return next((c for c in _normalizza_stile(stile) if c in TESTO_FONT), TESTO_FONT_PREDEFINITO)


def _famiglia_font(stile) -> str:
    """Nome del tipo di carattere ('Times New Roman' o 'Liberation Serif')"""
    return TESTO_FONT[_codice_font(stile)]


def _sfondo_rgb(stile):
    c = next((c for c in (stile or "") if c in TESTO_SFONDI), None)
    return TESTO_SFONDI[c][0] if c else None


def _cornice_rgb(stile):
    c = next((c for c in (stile or "") if c in TESTO_CORNICI), None)
    return TESTO_COLORI[TESTO_CORNICI[c]][0] if c else None


def _fontname_testo(stile: str) -> str:
    st = _normalizza_stile(stile)
    bi = "".join(c for c in st if c in "bi")
    return (_FONT_LIBERATION if _codice_font(st) == "L" else _FONT_TESTO)[bi]


_FONT_MISURA = {}


def _larghezza_testo(testo: str, fontname: str, size: float) -> float:
    """Larghezza in punti. Si usa fitz.Font perche' fitz.get_text_length sbaglia le
    lettere accentate (le misura piu' strette di come vengono disegnate)."""
    f = _FONT_MISURA.get(fontname)
    if f is None:
        percorso = _file_font(fontname)
        try:
            f = fitz.Font(fontfile=percorso) if percorso else fitz.Font(_font_base14(fontname))
        except Exception:
            f = fitz.Font(_font_base14(fontname))
        _FONT_MISURA[fontname] = f
    return f.text_length(testo, fontsize=size)


PAD_TESTO = 2.0          # margine interno orizzontale della casella di testo (punti PDF)
BASE_TESTO = 1.0         # linea di base della prima riga, in multipli del corpo, dal bordo alto
INTERLINEA_TESTO = 1.2   # interlinea, in multipli del corpo
NOMI_ALLINEAMENTO = (("l", "Sinistra"), ("c", "Centro"), ("r", "Destra"), ("j", "Giustificato"))


def _pad_allin(allin: str, n: int) -> str:
    """Allineamenti per paragrafo ('l' sinistra, 'c' centro, 'r' destra, 'j' giustificato),
    portati esattamente a n paragrafi (i mancanti sono a sinistra)"""
    allin = "".join(c for c in (allin or "") if c in "lcrj")
    return (allin + "l" * n)[:n]


def _spezza_parola(parola: str, larghezza_max: float, fontname: str, size: float) -> list:
    """Parola piu' larga della casella: va a capo ovunque, come fa la casella di scrittura"""
    pezzi, corrente = [], ""
    for ch in parola:
        if corrente and _larghezza_testo(corrente + ch, fontname, size) > larghezza_max:
            pezzi.append(corrente)
            corrente = ch
        else:
            corrente += ch
    pezzi.append(corrente)
    return pezzi


def _impagina_testo(testo: str, size: float, larghezza_max: float, fontname: str = "tiro") -> list:
    """Righe del testo a capo automatico: lista di (riga, indice_paragrafo, ultima_del_paragrafo).
    Ogni a-capo scritto dall'utente (Invio) inizia un nuovo paragrafo."""
    risultato = []
    for ip, paragrafo in enumerate(testo.split("\n")):
        righe_p, corrente = [], ""
        for parola in paragrafo.split(" "):
            prova = parola if not corrente else corrente + " " + parola
            if corrente and _larghezza_testo(prova, fontname, size) > larghezza_max:
                righe_p.append(corrente)
                corrente = parola
            else:
                corrente = prova
            while _larghezza_testo(corrente, fontname, size) > larghezza_max and len(corrente) > 1:
                pezzi = _spezza_parola(corrente, larghezza_max, fontname, size)
                if len(pezzi) < 2:
                    break
                righe_p.extend(pezzi[:-1])
                corrente = pezzi[-1]
        righe_p.append(corrente)
        for k, r in enumerate(righe_p):
            risultato.append((r, ip, k == len(righe_p) - 1))
    return risultato


_BASEFONT_TESTO = {"tiro": "Times-Roman", "tibo": "Times-Bold", "tiit": "Times-Italic",
                   "tibi": "Times-BoldItalic"}


def _imposta_font_annotazione(doc, annot, fontname: str) -> None:
    """Questa versione di PyMuPDF disegna sempre in Helvetica normale, qualunque sia
    'fontname': si punta quindi l'aspetto dell'annotazione al font giusto. Times New Roman =
    font standard Times del PDF (nulla da incorporare); Liberation Serif = file TTF incorporato
    (se non e' installato si ripiega sul Times standard)."""
    try:
        tipo, rif = doc.xref_get_key(annot.xref, "AP/N")
        if tipo != "xref":
            return
        ref = int(rif.split()[0])
        cache = doc.__dict__.setdefault("_font_testo_xref", {})
        xref_font = cache.get(fontname)
        if xref_font is None or xref_font >= doc.xref_length():
            xref_font = None
            percorso = _file_font(fontname)
            if percorso:
                try:
                    xref_font = annot.parent.insert_font(fontname=fontname, fontfile=percorso,
                                                         set_simple=True)
                except Exception:
                    xref_font = None
            if not xref_font:
                base = _BASEFONT_TESTO[_font_base14(fontname)]
                xref_font = doc.get_new_xref()
                doc.update_object(xref_font, f"<</Type/Font/Subtype/Type1/BaseFont/{base}"
                                             "/Encoding/WinAnsiEncoding>>")
            cache[fontname] = xref_font
        doc.xref_set_key(ref, "Resources/Font/Helv", f"{xref_font} 0 R")
    except Exception:
        pass


def _esc_pdf(t: str) -> str:
    return t.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def _matrice_aspetto(rot: int, W: float, H: float) -> str:
    """Matrice del modulo di aspetto che porta il testo (disegnato in verticale rispetto
    allo schermo, in una casella W x H) nello spazio NON ruotato della pagina: cosi' su una
    pagina con /Rotate 90, 180 o 270 il testo resta dritto come la visualizzazione."""
    if rot == 90:
        return f"[0 1 -1 0 {H:.2f} 0]"
    if rot == 180:
        return f"[-1 0 0 -1 {W:.2f} {H:.2f}]"
    if rot == 270:
        return f"[0 -1 1 0 0 {W:.2f}]"
    return "[1 0 0 1 0 0]"


def _scrivi_aspetto_testo(doc, annot, righe, size, fontname, rgb, allin, sottolineato,
                          sfondo=None, cornice=None, W=None, H=None, rot=0) -> None:
    """Riscrive l'aspetto (stream) dell'annotazione riga per riga: cosi' si controllano
    allineamento per paragrafo (sinistra/centro/destra/giustificato) e sottolineatura,
    che FreeText non offre. Si tiene l'intestazione generata da MuPDF (area di ritaglio e
    traslazione) e si sostituisce solo il testo."""
    try:
        tipo, rif = doc.xref_get_key(annot.xref, "AP/N")
        if tipo != "xref":
            return
        ref = int(rif.split()[0])
        flusso = doc.xref_stream(ref).decode("latin-1")
        i = flusso.find("BT")
        if i < 0:
            return
        testa = flusso[:i]
        if W is None or H is None:
            W, H = annot.rect.width, annot.rect.height
        if rot:
            # pagina ruotata: coordinate locali (0,0)-(W,H) come la pagina vista a schermo; la
            # matrice del modulo le riporta nel rettangolo (non ruotato) dell'annotazione
            testa = ""
            doc.xref_set_key(ref, "BBox", f"[0 0 {W:.2f} {H:.2f}]")
            doc.xref_set_key(ref, "Matrix", _matrice_aspetto(rot, W, H))
        larg_testo = W - 2 * PAD_TESTO
        parti = []
        if sfondo:
            parti.append(f"q {sfondo[0]:.3f} {sfondo[1]:.3f} {sfondo[2]:.3f} rg "
                         f"0 0 {W:.2f} {H:.2f} re f Q")
        if cornice:
            sp = SPESSORE_CORNICE_TESTO
            parti.append(f"q {cornice[0]:.3f} {cornice[1]:.3f} {cornice[2]:.3f} RG {sp:.2f} w "
                         f"{sp / 2:.2f} {sp / 2:.2f} {W - sp:.2f} {H - sp:.2f} re S Q")
        parti += ["BT", f"{rgb[0]:.3f} {rgb[1]:.3f} {rgb[2]:.3f} rg", f"/Helv {size:.2f} Tf"]
        linee = []
        for k, (riga, ip, ultima) in enumerate(righe):
            t = riga.rstrip()
            if not t:
                continue
            w = _larghezza_testo(t, fontname, size)
            al = allin[ip] if ip < len(allin) else "l"
            x, tw = PAD_TESTO, 0.0
            if al == "c":
                x = (W - w) / 2
            elif al == "r":
                x = W - PAD_TESTO - w
            elif al == "j" and not ultima and t.count(" ") and w < larg_testo:
                tw = (larg_testo - w) / t.count(" ")
                w = larg_testo
            y = H - (BASE_TESTO * size + INTERLINEA_TESTO * size * k)
            parti.append(f"{tw:.3f} Tw 1 0 0 1 {x:.2f} {y:.2f} Tm ({_esc_pdf(t.encode('cp1252', 'replace').decode('latin-1'))}) Tj")
            if sottolineato:
                linee.append((x, y - 0.13 * size, w))
        parti.append("ET")
        if linee:
            spessore = max(0.5, size * 0.06)
            parti.append(f"q {rgb[0]:.3f} {rgb[1]:.3f} {rgb[2]:.3f} RG {spessore:.2f} w")
            for x, y, w in linee:
                parti.append(f"{x:.2f} {y:.2f} m {x + w:.2f} {y:.2f} l S")
            parti.append("Q")
        doc.update_stream(ref, (testa + "\n".join(parti) + ("\nQ\n" if testa else "\n")).encode("latin-1"))
    except Exception:
        pass        # resta l'aspetto generato da MuPDF (testo a sinistra, senza sottolineatura)


def annotazione_testo(pagina_fitz, x: float, y: float, testo: str, size: float, colore: str,
                      stile: str = "", allin: str = "", box=None):
    """Aggiunge alla pagina un'annotazione di testo (FreeText) con l'angolo in alto a
    sinistra in (x, y), senza sfondo.
    stile: lettere 'b' grassetto, 'i' corsivo, 'u' sottolineato + codici di sfondo e cornice.
    allin: allineamento di ciascun paragrafo ('l', 'c', 'r', 'j').
    box: None = la casella si adatta al testo (a capo sul margine destro della pagina);
         (larghezza, altezza) = casella di misura scelta dall'utente, il testo va a capo al suo interno."""
    stile = _normalizza_stile(stile)
    fontname = _fontname_testo(stile)
    originale = testo
    testo = _testo_per_helv(testo)
    pr = pagina_fitz.rect
    if box is None:
        larghezza_max = max(60.0, pr.width - x - 15 - 6) - 2 * PAD_TESTO
        righe = _impagina_testo(testo, size, larghezza_max, fontname)
        W = max(_larghezza_testo(r[0], fontname, size) for r in righe) + 2 * PAD_TESTO + 2
        altezza_min = 0.0
    else:
        W = min(max(20.0, float(box[0])), max(20.0, pr.width - 2 - x))
        righe = _impagina_testo(testo, size, W - 2 * PAD_TESTO, fontname)
        altezza_min = float(box[1])
    n = len(righe)
    H = max((BASE_TESTO + INTERLINEA_TESTO * (n - 1) + 0.3) * size, altezza_min)
    rect = fitz.Rect(x, y, min(x + W, pr.width - 2), y + H)      # coordinate come si vede la pagina
    if rect.y1 > pr.height - 5:                    # non esce dal fondo pagina
        rect.y0 -= rect.y1 - (pr.height - 5)
        rect.y1 = pr.height - 5
    rot = pagina_fitz.rotation % 360
    rect_pagina = rect
    if rot:        # le annotazioni stanno nello spazio non ruotato della pagina
        rect_pagina = (fitz.Rect(rect) * pagina_fitz.derotation_matrix).normalize()
    n_par = len(testo.split("\n"))
    allin = _pad_allin(allin, n_par)
    rgb = TESTO_COLORI.get(colore, TESTO_COLORI["nero"])[0]
    annot = pagina_fitz.add_freetext_annot(
        rect_pagina, "\n".join(r[0] for r in righe).encode("latin-1", "replace").decode("latin-1"),
        fontsize=size, fontname=_font_base14(fontname), text_color=rgb,
        fill_color=None, border_width=0, align=0)
    annot.set_info(title=Config.AUTORE_TESTO_AGGIUNTO,
                   subject=f"{size:g}|{colore}|{stile}|{allin}|{'m' if box is not None else ''}")
    annot.update()
    doc = pagina_fitz.parent
    _imposta_font_annotazione(doc, annot, fontname)
    _scrivi_aspetto_testo(doc, annot, righe, size, fontname, rgb, allin, "u" in stile,
                          _sfondo_rgb(stile), _cornice_rgb(stile), rect.width, rect.height, rot)
    # Il testo "vero" (senza a-capo automatici) resta in /Contents, cosi' da poterlo
    # modificare e reimpaginare; l'aspetto (AP) resta quello appena disegnato
    try:
        doc.xref_set_key(annot.xref, "Contents", fitz.get_pdf_str(originale))
    except Exception:
        pass
    return annot


def dati_annotazione_testo(annot) -> dict:
    """Formato di un testo aggiunto, letto dal campo 'subject'"""
    d = {"size": float(Config.TESTO_DIMENSIONE_PREDEFINITA), "colore": "nero", "stile": "",
         "allin": "", "manuale": False}
    try:
        parti = (annot.info.get("subject", "") or "").split("|")
        d["size"] = float(parti[0])
        if len(parti) > 1 and parti[1] in TESTO_COLORI:
            d["colore"] = parti[1]
        if len(parti) > 2:
            d["stile"] = _normalizza_stile(parti[2])
        if len(parti) > 3:
            d["allin"] = "".join(c for c in parti[3] if c in "lcrj")
        d["manuale"] = len(parti) > 4 and parti[4] == "m"
    except (ValueError, IndexError):
        pass
    return d


def formato_annotazione_testo(annot):
    """(dimensione, colore, stile) di un testo aggiunto"""
    d = dati_annotazione_testo(annot)
    return d["size"], d["colore"], d["stile"]


def rect_annot_visuale(a, pagina) -> "fitz.Rect":
    """Rettangolo dell'annotazione come si vede la pagina (a.rect e' nello spazio non ruotato)"""
    r = fitz.Rect(a.rect)
    if pagina.rotation % 360:
        r = (r * pagina.rotation_matrix).normalize()
    return r


def annotazioni_testo_aggiunto(pagina_fitz) -> list:
    try:
        return [a for a in (pagina_fitz.annots() or [])
                if a.info.get("title", "") == Config.AUTORE_TESTO_AGGIUNTO]
    except Exception:
        return []


def documento_ha_testo_aggiunto(doc) -> bool:
    for pagina in doc:          # la pagina resta viva per tutto il ciclo
        if annotazioni_testo_aggiunto(pagina):
            return True
    return False


def istantanea_testi_aggiunti(doc) -> list:
    """Copia dei testi aggiunti a mano:
    (pagina, x, y, testo, dimensione, colore, stile, allineamenti, box)"""
    risultato = []
    for pagina in doc:
        for a in annotazioni_testo_aggiunto(pagina):
            d = dati_annotazione_testo(a)
            testo = a.info.get("content", "")
            ra = rect_annot_visuale(a, pagina)
            box = (ra.width, ra.height) if d["manuale"] else None
            risultato.append((pagina.number, ra.x0, ra.y0, testo, d["size"], d["colore"],
                              d["stile"], _pad_allin(d["allin"], len(testo.split("\n"))), box))
    return risultato


def ripristina_testi_aggiunti(doc, testi: list) -> None:
    """Rimette nel documento esattamente i testi indicati (toglie gli altri)"""
    for pagina in doc:
        for a in annotazioni_testo_aggiunto(pagina):
            pagina.delete_annot(a)
    for indice, x, y, testo, size, colore, stile, allin, box in testi:
        if 0 <= indice < doc.page_count:
            annotazione_testo(doc[indice], x, y, testo, size, colore, stile, allin, box)


# ============================================================================
# NUMERAZIONE / TIMBRO DELLE PAGINE E OMISSIS (oscuramento definitivo)
# ============================================================================
POSIZIONI_TIMBRO = (("bd", "In basso a destra"), ("bc", "In basso al centro"),
                    ("bs", "In basso a sinistra"), ("ad", "In alto a destra"),
                    ("ac", "In alto al centro"), ("as", "In alto a sinistra"))
MODELLI_TIMBRO = ("Pag. {p} di {tot}", "{p} / {tot}", "{p}", "Allegato {n} - pag. {p}",
                  "Doc. {n}", "{n}", "{file}  -  {data}")
# Codice fiscale e IBAN italiani (ricerca in «Oscura codici fiscali e IBAN»)
_RE_DATI_PERSONALI = re.compile(
    r"\b[A-Za-z]{6}\d{2}[A-Za-z]\d{2}[A-Za-z]\d{3}[A-Za-z]\b"
    r"|\bIT\s?\d{2}\s?[A-Za-z]\s?(?:\d\s?){10}(?:[A-Za-z0-9]\s?){12}\b")


def testo_timbro(modello: str, pagina: int, totale: int, n: int, cifre: int, nome_file: str) -> str:
    """Compone il testo del timbro. Segnaposto: {p} numero della pagina nel PDF, {tot} pagine
    del PDF, {n} numero progressivo (con zeri iniziali se 'cifre' > 0), {data}, {file}"""
    num = str(n).zfill(cifre) if cifre > 0 else str(n)
    ris = modello
    for chiave, valore in (("{p}", str(pagina)), ("{tot}", str(totale)), ("{n}", num),
                           ("{data}", time.strftime("%d/%m/%Y")), ("{file}", nome_file)):
        ris = ris.replace(chiave, valore)
    return ris


def applica_timbro_pagine(doc, indici: list, modello: str, size: float, colore: str, stile: str,
                          posizione: str, margine: float, inizio: int, cifre: int,
                          nome_file: str, sostituisci: bool = False) -> int:
    """Aggiunge a ciascuna pagina indicata un testo (come lo strumento «T Testo», quindi
    modificabile e spostabile). Con 'sostituisci' toglie prima i testi aggiunti che si trovano
    gia' nella stessa fascia (alto/basso) della pagina. Restituisce il numero di pagine timbrate."""
    stile = _normalizza_stile(stile)
    fontname = _fontname_testo(stile)
    fatte = 0
    for k, i in enumerate(indici):
        if not (0 <= i < doc.page_count):
            continue
        pagina = doc[i]
        pr = pagina.rect
        testo = testo_timbro(modello, i + 1, doc.page_count, inizio + k, cifre, nome_file)
        if not testo.strip():
            continue
        w = _larghezza_testo(_testo_per_helv(testo), fontname, size) + 2 * PAD_TESTO + 2
        h = (BASE_TESTO + 0.3) * size
        if posizione[1] == "s":
            x = margine
        elif posizione[1] == "c":
            x = (pr.width - w) / 2
        else:
            x = pr.width - margine - w
        y = margine if posizione[0] == "a" else pr.height - margine - h
        x = max(0.0, min(x, pr.width - w))
        if sostituisci:
            fascia = fitz.Rect(0, 0, pr.width, margine + h + 4) if posizione[0] == "a" \
                else fitz.Rect(0, pr.height - margine - h - 4, pr.width, pr.height)
            for a in annotazioni_testo_aggiunto(pagina):
                if fascia.contains(rect_annot_visuale(a, pagina)):
                    pagina.delete_annot(a)
        annotazione_testo(pagina, x, y, testo, size, colore, stile, "", None)
        fatte += 1
    return fatte


class FinestraTimbro(QDialog):
    """Dialogo «Numera / timbra le pagine»"""

    def __init__(self, parent, n_pagine: int, nome_file: str, pagina_corrente: int = 1,
                 predefiniti=None):
        super().__init__(parent)
        self.setWindowTitle("Numera / timbra le pagine")
        self.n_pagine, self.nome_file = n_pagine, nome_file
        from PyQt5.QtWidgets import QFormLayout, QDialogButtonBox
        lay = QVBoxLayout(self)
        lay.addWidget(QLabel(
            "Aggiunge un testo a ogni pagina scelta (poi si puo' spostare o modificare come ogni altro testo).\n"
            "Segnaposto: {p} n. della pagina · {tot} pagine totali · {n} numero progressivo · {data} · {file}"))
        form = QFormLayout()
        self.cmb_testo = QComboBox(self)
        self.cmb_testo.setEditable(True)
        self.cmb_testo.addItems(MODELLI_TIMBRO)
        form.addRow("Testo:", self.cmb_testo)
        riga = QHBoxLayout()
        self.sp_da, self.sp_a = QSpinBox(self), QSpinBox(self)
        for sp in (self.sp_da, self.sp_a):
            sp.setRange(1, max(1, n_pagine))
        self.sp_da.setValue(1)
        self.sp_a.setValue(max(1, n_pagine))
        riga.addWidget(self.sp_da)
        riga.addWidget(QLabel("a"))
        riga.addWidget(self.sp_a)
        riga.addStretch()
        form.addRow("Pagine, da:", riga)
        riga2 = QHBoxLayout()
        self.sp_inizio = QSpinBox(self)
        self.sp_inizio.setRange(0, 999999)
        self.sp_inizio.setValue(1)
        self.sp_cifre = QSpinBox(self)
        self.sp_cifre.setRange(0, 10)
        self.sp_cifre.setSpecialValueText("senza zeri")
        riga2.addWidget(self.sp_inizio)
        riga2.addWidget(QLabel("  Cifre di {n}:"))
        riga2.addWidget(self.sp_cifre)
        riga2.addStretch()
        form.addRow("{n} parte da:", riga2)
        self.cmb_pos = QComboBox(self)
        for cod, nome in POSIZIONI_TIMBRO:
            self.cmb_pos.addItem(nome, cod)
        form.addRow("Posizione:", self.cmb_pos)
        riga3 = QHBoxLayout()
        self.sp_margine = QSpinBox(self)
        self.sp_margine.setRange(0, 200)
        self.sp_margine.setSuffix(" pt")
        self.sp_margine.setValue(28)
        self.sp_dim = QSpinBox(self)
        self.sp_dim.setRange(5, 72)
        self.sp_dim.setSuffix(" pt")
        self.sp_dim.setValue(10)
        riga3.addWidget(self.sp_margine)
        riga3.addWidget(QLabel("  Dimensione:"))
        riga3.addWidget(self.sp_dim)
        riga3.addStretch()
        form.addRow("Margine dal bordo:", riga3)
        riga4 = QHBoxLayout()
        self.cmb_font = QComboBox(self)
        for cod, nome in TESTO_FONT.items():
            self.cmb_font.addItem(nome, cod)
        self.cmb_colore = QComboBox(self)
        for chiave, (rgb, nome) in TESTO_COLORI.items():
            self.cmb_colore.addItem(nome, chiave)
        riga4.addWidget(self.cmb_font)
        riga4.addWidget(self.cmb_colore)
        riga4.addStretch()
        form.addRow("Carattere e colore:", riga4)
        riga5 = QHBoxLayout()
        self.chk_grassetto = QCheckBox("Grassetto")
        self.chk_sfondo = QCheckBox("Sfondo bianco")
        self.chk_cornice = QCheckBox("Cornice (stile timbro)")
        for c in (self.chk_grassetto, self.chk_sfondo, self.chk_cornice):
            riga5.addWidget(c)
        riga5.addStretch()
        form.addRow("", riga5)
        self.chk_sostituisci = QCheckBox("Togli prima i testi aggiunti che si trovano gia' in quella fascia della pagina")
        form.addRow("", self.chk_sostituisci)
        lay.addLayout(form)
        self.lbl_anteprima = QLabel()
        self.lbl_anteprima.setStyleSheet("padding:6px; background:#f3f3f3; border:1px solid #ccc;")
        lay.addWidget(self.lbl_anteprima)
        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel, self)
        bb.button(QDialogButtonBox.Ok).setText("Applica")
        bb.button(QDialogButtonBox.Cancel).setText("Annulla")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)
        self.cmb_testo.editTextChanged.connect(self._aggiorna_anteprima)
        self.sp_inizio.valueChanged.connect(self._aggiorna_anteprima)
        self.sp_cifre.valueChanged.connect(self._aggiorna_anteprima)
        self.sp_da.valueChanged.connect(self._aggiorna_anteprima)
        self._aggiorna_anteprima()
        self.resize(560, self.sizeHint().height())

    def _aggiorna_anteprima(self, *_):
        da = self.sp_da.value()
        self.lbl_anteprima.setText("Anteprima (prima pagina scelta):   " + testo_timbro(
            self.cmb_testo.currentText(), da, self.n_pagine, self.sp_inizio.value(),
            self.sp_cifre.value(), self.nome_file))

    def valori(self) -> dict:
        da, a = sorted((self.sp_da.value(), self.sp_a.value()))
        stile = ("b" if self.chk_grassetto.isChecked() else "") + self.cmb_font.currentData()
        if self.chk_sfondo.isChecked():
            stile += "W"
        if self.chk_cornice.isChecked():
            stile += "1"
        return {"modello": self.cmb_testo.currentText(), "indici": list(range(da - 1, a)),
                "size": float(self.sp_dim.value()), "colore": self.cmb_colore.currentData(),
                "stile": stile, "posizione": self.cmb_pos.currentData(),
                "margine": float(self.sp_margine.value()), "inizio": self.sp_inizio.value(),
                "cifre": self.sp_cifre.value(), "sostituisci": self.chk_sostituisci.isChecked()}


TESTO_OMISSIS = "... OMISSIS ..."
FONT_OMISSIS = "tiro"          # Times, come il resto degli atti
OMISSIS_DIM_MIN_PT = 4.0       # sotto questa dimensione il rettangolo resta bianco, senza scritta


def dimensione_omissis(larghezza: float, altezza: float) -> float:
    """Corpo (pt) della scritta «... OMISSIS ...»: proporzionale al rettangolo, quanto basta
    perche' stia in altezza e in larghezza. Meno di OMISSIS_DIM_MIN_PT = nessuna scritta."""
    unita = _larghezza_testo(TESTO_OMISSIS, FONT_OMISSIS, 1.0)
    dim = min(altezza * 0.55, (larghezza - 6.0) * 0.94 / unita)
    return dim if dim >= OMISSIS_DIM_MIN_PT else 0.0


def _unisci_rettangoli(rects) -> list:
    """Rettangoli che si sovrappongono (o si toccano) diventano uno solo, cosi' la scritta
    «... OMISSIS ...» non si ripete sullo stesso punto"""
    lista = [fitz.Rect(r) for r in rects]
    cambiato = True
    while cambiato:
        cambiato = False
        for i in range(len(lista)):
            for j in range(i + 1, len(lista)):
                if (lista[i] + (-0.5, -0.5, 0.5, 0.5)).intersects(lista[j]):
                    lista[i] |= lista[j]
                    del lista[j]
                    cambiato = True
                    break
            if cambiato:
                break
    return lista


def _scrivi_scritta_omissis(pagina, rect_visibile) -> None:
    """Scrive «... OMISSIS ...» in nero, al centro del rettangolo (coordinate della pagina come
    si vede), con lo stesso orientamento del testo della pagina anche se e' ruotata"""
    vr = fitz.Rect(rect_visibile)
    dim = dimensione_omissis(vr.width, vr.height)
    if dim <= 0:
        return
    cy = (vr.y0 + vr.y1) / 2 + 0.25 * dim          # il testo risulta ottico-centrato
    scatola = fitz.Rect(vr.x0, cy - 0.85 * dim, vr.x1, cy + 0.85 * dim)
    scatola = (scatola * pagina.derotation_matrix).normalize()
    pagina.insert_textbox(scatola, TESTO_OMISSIS, fontsize=dim, fontname=FONT_OMISSIS, align=1,
                          color=(0, 0, 0), rotate=pagina.rotation)


def crea_copia_con_omissis(doc, omissis: dict, pulisci_app: bool = True):
    """Copia in memoria di `doc` con gli omissis APPLICATI: il testo, le immagini e i collegamenti
    sotto i rettangoli vengono eliminati davvero (non solo coperti); i rettangoli diventano bianchi
    con al centro, in nero, la scritta «... OMISSIS ...».
    omissis: {indice_pagina: [fitz.Rect, ...]} in coordinate della pagina cosi' come si vede.
    pulisci_app: toglie evidenziazioni, segnalibri, raccolta incorporata e metadati.
    Restituisce (copia, n_rettangoli, n_pagine)."""
    copia = fitz.open("pdf", doc.tobytes())
    if pulisci_app:
        try:
            sincronizza_annotazioni_pdf(copia, [])
        except Exception:
            pass
        try:
            sincronizza_segnalibri_pdf(copia, [])
        except Exception:
            pass
        try:
            if Config.NOME_ALLEGATO_RACCOLTA in copia.embfile_names():
                copia.embfile_del(Config.NOME_ALLEGATO_RACCOLTA)
        except Exception:
            pass
        try:
            copia.set_metadata({})
            copia.del_xml_metadata()
        except Exception:
            pass
    n_rett = n_pag = 0
    for i, rects in sorted(omissis.items()):
        if not rects or not (0 <= i < copia.page_count):
            continue
        pg = copia[i]
        rects = _unisci_rettangoli(rects)
        rr = [(fitz.Rect(r) * pg.derotation_matrix).normalize() for r in rects]
        for a in list(pg.annots() or []):          # testi aggiunti e note sotto un omissis
            if any(a.rect.intersects(r) for r in rr):
                pg.delete_annot(a)
        for l in pg.get_links():
            if any(fitz.Rect(l["from"]).intersects(r) for r in rr):
                pg.delete_link(l)
        for r in rr:
            pg.add_redact_annot(r, fill=(1, 1, 1))
        try:
            pg.apply_redactions(images=fitz.PDF_REDACT_IMAGE_PIXELS)
        except TypeError:
            pg.apply_redactions()
        for r in rects:
            _scrivi_scritta_omissis(pg, r)
        n_rett += len(rr)
        n_pag += 1
    return copia, n_rett, n_pag


def parole_residue_negli_omissis(percorso: str, omissis: dict) -> int:
    """Riapre il file salvato e conta le parole rimaste sotto i rettangoli (dovrebbero essere 0)"""
    d = fitz.open(percorso)
    try:
        tot = 0
        for i, rects in omissis.items():
            if 0 <= i < d.page_count:
                pg = d[i]
                parole = pg.get_text("words")
                for r in rects:      # i rettangoli sono nella pagina come si vede; il testo e' non ruotato
                    rr = (fitz.Rect(r) * pg.derotation_matrix).normalize()
                    # conta le parole il cui centro cade nel rettangolo (non quelle solo sfiorate)
                    tot += sum(1 for w in parole
                               if w[4] not in ("...", "OMISSIS")          # la scritta dell'omissis stesso
                               and rr.contains(fitz.Point((w[0] + w[2]) / 2, (w[1] + w[3]) / 2)))
        return tot
    finally:
        d.close()


def istantanea_testi_pagina(doc, indice: int) -> list:
    """Copia dei testi aggiunti a mano di UNA pagina (per Annulla/Ripristina):
    (x, y, testo, dimensione, colore, stile, allineamenti, box)"""
    risultato = []
    if 0 <= indice < doc.page_count:
        pagina = doc[indice]      # da tenere in vita: le annotazioni la referenziano debolmente
        for a in annotazioni_testo_aggiunto(pagina):
            d = dati_annotazione_testo(a)
            testo = a.info.get("content", "")
            ra = rect_annot_visuale(a, pagina)
            box = (ra.width, ra.height) if d["manuale"] else None
            risultato.append((ra.x0, ra.y0, testo, d["size"], d["colore"], d["stile"],
                              _pad_allin(d["allin"], len(testo.split("\n"))), box))
    return risultato


def ripristina_testi_pagina(doc, indice: int, testi: list) -> None:
    """Rimette in una pagina esattamente i testi indicati (toglie gli altri)"""
    if not (0 <= indice < doc.page_count):
        return
    pagina = doc[indice]
    for a in annotazioni_testo_aggiunto(pagina):
        pagina.delete_annot(a)
    for x, y, testo, size, colore, stile, allin, box in testi:
        annotazione_testo(pagina, x, y, testo, size, colore, stile, allin, box)


def aggiungi_voci_allineamento(menu, corrente: str, titolo: str, tipo: str) -> dict:
    """Sottomenu di allineamento (sinistra, centro, destra, giustificato).
    Restituisce {azione: (tipo, lettera)}."""
    mappa = {}
    sotto = menu.addMenu(titolo)
    for lettera, nome in NOMI_ALLINEAMENTO:
        a = sotto.addAction(nome)
        a.setCheckable(True)
        a.setChecked(lettera == corrente)
        mappa[a] = (tipo, lettera)
    return mappa


def aggiungi_voci_colore_segnalibro(menu, corrente) -> dict:
    """Sottomenu «Colore del segnalibro». Restituisce {azione: chiave_colore}."""
    corrente = corrente or Config.COLORE_SEGNALIBRO_PREDEFINITO
    mappa = {}
    sotto = menu.addMenu("🎨 Colore del segnalibro")
    for chiave, dati in Config.COLORI_SEGNALIBRO.items():
        pm = QPixmap(14, 14)
        pm.fill(dati["colore"])
        a = sotto.addAction(QIcon(pm), dati["nome"])
        a.setCheckable(True)
        a.setChecked(chiave == corrente)
        mappa[a] = chiave
    return mappa


def aggiungi_voci_formato_testo(menu, size: float, colore: str, stile: str) -> dict:
    """Aggiunge a un menu le voci di formattazione (dimensione, colore, G/C/S).
    Restituisce {azione: (tipo, valore)} da passare a applica_scelta_formato."""
    mappa = {}
    stile = _normalizza_stile(stile)
    sotto_t = menu.addMenu("🔤 Tipo di carattere")
    for codice, nome in TESTO_FONT.items():
        a = sotto_t.addAction(nome)
        a.setCheckable(True)
        a.setChecked(codice == _codice_font(stile))
        a.setFont(QFont(nome))
        mappa[a] = ("font", codice)
    sotto = menu.addMenu("🔠 Dimensione")
    for d in sorted(set(TESTO_DIMENSIONI) | {int(round(size))}):
        a = sotto.addAction(f"{d} pt")
        a.setCheckable(True)
        a.setChecked(abs(d - size) < 0.5)
        mappa[a] = ("size", float(d))
    sotto.addSeparator()
    mappa[sotto.addAction("Altra dimensione…")] = ("size_altra", None)
    sotto_c = menu.addMenu("🎨 Colore")
    for chiave, (rgb, nome) in TESTO_COLORI.items():
        pm = QPixmap(14, 14)
        pm.fill(QColor(int(rgb[0] * 255), int(rgb[1] * 255), int(rgb[2] * 255)))
        a = sotto_c.addAction(QIcon(pm), nome)
        a.setCheckable(True)
        a.setChecked(chiave == colore)
        mappa[a] = ("colore", chiave)
    menu.addSeparator()
    for lettera, nome in (("b", "Grassetto"), ("i", "Corsivo"), ("u", "Sottolineato")):
        a = menu.addAction(nome)
        a.setCheckable(True)
        a.setChecked(lettera in stile)
        f = a.font()
        f.setBold(lettera == "b")
        f.setItalic(lettera == "i")
        f.setUnderline(lettera == "u")
        a.setFont(f)
        mappa[a] = ("stile", lettera)
    menu.addSeparator()
    sf_corr = next((c for c in stile if c in TESTO_SFONDI), "")
    co_corr = next((c for c in stile if c in TESTO_CORNICI), "")
    sotto_s = menu.addMenu("🖌 Sfondo del testo")
    a = sotto_s.addAction("Nessuno")
    a.setCheckable(True)
    a.setChecked(not sf_corr)
    mappa[a] = ("sfondo", "")
    for codice, (rgb, nome) in TESTO_SFONDI.items():
        pm = QPixmap(14, 14)
        pm.fill(QColor(int(rgb[0] * 255), int(rgb[1] * 255), int(rgb[2] * 255)))
        a = sotto_s.addAction(QIcon(pm), nome)
        a.setCheckable(True)
        a.setChecked(codice == sf_corr)
        mappa[a] = ("sfondo", codice)
    sotto_f = menu.addMenu("▢ Cornice")
    a = sotto_f.addAction("Nessuna")
    a.setCheckable(True)
    a.setChecked(not co_corr)
    mappa[a] = ("cornice", "")
    for codice, chiave in TESTO_CORNICI.items():
        rgb, nome = TESTO_COLORI[chiave]
        pm = QPixmap(14, 14)
        pm.fill(QColor(int(rgb[0] * 255), int(rgb[1] * 255), int(rgb[2] * 255)))
        a = sotto_f.addAction(QIcon(pm), nome)
        a.setCheckable(True)
        a.setChecked(codice == co_corr)
        mappa[a] = ("cornice", codice)
    return mappa


def applica_scelta_formato(parent, scelta, size: float, colore: str, stile: str):
    """Nuovo (dimensione, colore, stile) dopo la scelta nel menu, oppure None (annullato)"""
    tipo, valore = scelta
    if tipo == "size":
        return valore, colore, stile
    if tipo == "size_altra":
        v, ok = QInputDialog.getInt(parent, "Dimensione testo", "Dimensione (pt):",
                                    int(round(size)), 4, 200)
        return (float(v), colore, stile) if ok else None
    if tipo == "colore":
        return size, valore, stile
    if tipo == "stile":
        attivi = set(_normalizza_stile(stile))
        attivi ^= {valore}
        return size, colore, _normalizza_stile("".join(attivi))
    if tipo == "font":
        resto = "".join(c for c in _normalizza_stile(stile) if c not in TESTO_FONT)
        return size, colore, _normalizza_stile(resto + valore)
    if tipo in ("sfondo", "cornice"):
        classe = TESTO_SFONDI if tipo == "sfondo" else TESTO_CORNICI
        resto = "".join(c for c in _normalizza_stile(stile) if c not in classe)
        return size, colore, _normalizza_stile(resto + valore)
    return None


def _icona_lente(colore: QColor, lato: int = 18) -> QIcon:
    """Piccola lente di ingrandimento disegnata a mano (nitida anche su schermi HiDPI)"""
    scala = 2
    pm = QPixmap(lato * scala, lato * scala)
    pm.fill(Qt.transparent)
    pm.setDevicePixelRatio(scala)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing, True)
    penna = QPen(colore, 1.9)
    penna.setCapStyle(Qt.RoundCap)
    p.setPen(penna)
    d = lato * 0.56
    p.drawEllipse(QRectF(lato * 0.14, lato * 0.14, d, d))
    p.drawLine(QPointF(lato * 0.14 + d * 0.88, lato * 0.14 + d * 0.88),
               QPointF(lato * 0.86, lato * 0.86))
    p.end()
    return QIcon(pm)


def _normalizza_parola(s: str) -> str:
    """Minuscolo, senza accenti, apostrofi tipografici uniformati e senza
    punteggiatura ai bordi: serve per confrontare le parole in modo tollerante"""
    s = s.replace("\u2019", "'").replace("\u2018", "'")
    s = unicodedata.normalize("NFD", s)
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = re.sub(r"^\W+|\W+$", "", s.casefold())
    # Numeri: "1.345", "1.345,00" e "1345,00" equivalgono a "1345" (si tolgono i
    # punti delle migliaia e i decimali nulli); "1.345,50" diventa "1345,50"
    if s and s[0].isdigit():
        s = re.sub(r"(?<=\d)\.(?=\d{3}(?!\d))", "", s)
        s = re.sub(r"(?<=\d)[,.]0+$", "", s)
    # Sigle puntate ("c.p.c.", "d.lgs.") senza punti; abbreviazioni -> forma estesa
    if "." in s and re.fullmatch(r"[a-z]{1,4}(\.[a-z]{1,4})+", s):
        s = s.replace(".", "")
    if "'" in s:      # "dell'art." -> "dell'articolo"
        pre, post = s.rsplit("'", 1)
        return pre + "'" + EQUIVALENZE_RICERCA.get(post, post)
    return EQUIVALENZE_RICERCA.get(s, s)


def _parola_uguale(pagina: str, cercata: str) -> bool:
    """Parola della pagina uguale a quella cercata, anche con l'articolo elisso davanti
    ("dell'articolo" = "articolo")"""
    return pagina == cercata or pagina.endswith("'" + cercata)


# Abbreviazioni tipiche dei testi giuridici: "art." e "articolo" si equivalgono, ecc.
# (la normalizzazione e' la stessa per il testo delle pagine e per quello cercato)
EQUIVALENZE_RICERCA = {
    "art": "articolo", "artt": "articoli", "co": "comma",
    "n": "numero", "nn": "numeri", "num": "numero", "nr": "numero",
    "sent": "sentenza", "ord": "ordinanza", "cass": "cassazione", "trib": "tribunale",
    "cfr": "confronta", "ss": "seguenti", "segg": "seguenti", "sg": "seguente",
    "pag": "pagina", "pagg": "pagine", "par": "paragrafo", "lett": "lettera",
}


def _parola_significativa(w: str) -> bool:
    """Conta nella finestra di ricerca: parole di almeno RICERCA_LUNGHEZZA_MINIMA_PAROLA lettere,
    oppure con cifre (numeri di articolo, comma, anno...: contano sempre)"""
    return len(w) >= Config.RICERCA_LUNGHEZZA_MINIMA_PAROLA or any(c.isdigit() for c in w)


def _parole_pagina_per_ricerca(pagina_fitz):
    """(normalizzate, originali, rettangoli, righe) delle parole della pagina,
    nell'ordine di lettura, escluse quelle fatte solo di punteggiatura"""
    nw, orig, rects, linee = [], [], [], []
    for x0, y0, x1, y1, parola, blocco, riga, _n in pagina_fitz.get_text("words"):
        n = _normalizza_parola(parola)
        if not n:
            continue
        nw.append(n)
        orig.append(parola)
        rects.append(fitz.Rect(x0, y0, x1, y1))
        linee.append((blocco, riga))
    return nw, orig, rects, linee


def _assegna_termini(nw, query, finestra, k, usate):
    """Assegna ogni termine (da k in poi) a una parola distinta della finestra
    che lo contiene. Restituisce l'elenco delle posizioni usate o None."""
    if k == len(query):
        return list(usate)
    for p in finestra:
        if p not in usate and query[k] in nw[p]:
            usate.append(p)
            ris = _assegna_termini(nw, query, finestra, k + 1, usate)
            if ris is not None:
                return ris
            usate.pop()
    return None


def _trova_nella_pagina(dati, query: list, ampiezza: int) -> list:
    """Occorrenze dei termini di 'query' (gia' normalizzati) nei dati di una
    pagina: i termini possono comparire in QUALSIASI ORDINE, anche solo come
    parte di una parola ("dife ecce" trova "eccezione del difensore"), purche'
    stiano tutti entro 'ampiezza' parole consecutive. Restituisce
    [(prima_parola, [posizioni delle parole trovate], [rettangoli])]."""
    nw, _orig, rects, linee = dati
    n = len(query)
    # Nel conteggio delle parole della finestra non contano la punteggiatura (gia' esclusa
    # dalle parole) ne' le parole corte (fino a 3 lettere): "cum" e' il conteggio cumulato
    # delle sole parole significative
    cum = [0]
    for w in nw:
        cum.append(cum[-1] + (1 if _parola_significativa(w) else 0))
    trovati = []
    i = 0
    while i < len(nw):
        if not any(q in nw[i] for q in query):
            i += 1
            continue
        usate = None
        for fine in range(i + n - 1, min(len(nw), i + Config.RICERCA_MAX_SPAN_PAROLE)):
            if n > 1 and cum[fine + 1] - cum[i] > ampiezza:
                break    # oltre la finestra di parole significative
            tentativo = _assegna_termini(nw, query, range(i, fine + 1), 0, [])
            if tentativo is not None and i in tentativo and fine in tentativo:
                usate = sorted(tentativo)
                break
        if usate is None:
            i += 1
            continue
        evid = []
        ultima = None
        for k in usate:
            if linee[k] == ultima and k - 1 in usate:
                evid[-1] = evid[-1] | rects[k]
            else:
                evid.append(fitz.Rect(rects[k]))
            ultima = linee[k]
        trovati.append((i, usate, evid))
        i = usate[-1] + 1
    return trovati


def _analizza_query(testo: str) -> list:
    """Scompone il testo cercato in elementi: ("L", [parola]) per una parola libera (anche
    solo parte di una parola) e ("F", [parole]) per una frase tra virgolette, che deve
    comparire esattamente, parola dopo parola."""
    elementi = []
    for m in re.finditer(r'["“«]([^"”»]+)["”»]|(\S+)', testo):
        if m.group(1) is not None:
            parole = [p for p in (_normalizza_parola(x) for x in m.group(1).split()) if p]
            if parole:
                elementi.append(("F", parole))
        else:
            p = _normalizza_parola(m.group(2).strip('"“”«»'))
            if p:
                elementi.append(("L", [p]))
    return elementi


def _trova_con_frasi(dati, elementi: list, ampiezza: int) -> list:
    """Come _trova_nella_pagina, ma con frasi esatte: ogni frase tra virgolette e' una
    sequenza di parole consecutive; le parole libere si cercano come prima. Tutti gli
    elementi devono stare entro 'ampiezza' parole significative (se sono piu' d'uno)."""
    nw, _orig, rects, linee = dati
    cum = [0]
    for w in nw:
        cum.append(cum[-1] + (1 if _parola_significativa(w) else 0))
    occ = []
    for tipo, parole in elementi:
        k = len(parole)
        if tipo == "F":
            trovate = [(s, s + k - 1) for s in range(len(nw) - k + 1)
                       if all(_parola_uguale(nw[s + j], parole[j]) for j in range(k))]
        else:
            trovate = [(p, p) for p in range(len(nw)) if parole[0] in nw[p]]
        if not trovate:
            return []
        occ.append(trovate)
    perno = min(range(len(occ)), key=lambda e: len(occ[e]))
    candidati = []
    for a, b in occ[perno]:
        scelte = {perno: (a, b)}
        lo, hi = a, b
        ok = True
        for e, lista in enumerate(occ):
            if e == perno:
                continue
            migliore, chiave = None, None
            for s, f in lista:
                if any(not (f < x or s > y) for x, y in scelte.values()):
                    continue            # sovrapposta a un elemento gia' scelto
                lunghezza = max(hi, f) - min(lo, s)
                if chiave is None or lunghezza < chiave:
                    migliore, chiave = (s, f), lunghezza
            if migliore is None:
                ok = False
                break
            scelte[e] = migliore
            lo, hi = min(lo, migliore[0]), max(hi, migliore[1])
        if not ok:
            continue
        if len(elementi) > 1 and cum[hi + 1] - cum[lo] > ampiezza:
            continue
        usate = sorted({p for s, f in scelte.values() for p in range(s, f + 1)})
        candidati.append((lo, hi, usate))
    candidati.sort()
    trovati, ultimo = [], -1
    for lo, hi, usate in candidati:
        if lo <= ultimo:
            continue                    # si sovrappone al risultato precedente
        evid, ultima = [], None
        for k in usate:
            if linee[k] == ultima and k - 1 in usate:
                evid[-1] = evid[-1] | rects[k]
            else:
                evid.append(fitz.Rect(rects[k]))
            ultima = linee[k]
        trovati.append((lo, usate, evid))
        ultimo = hi
    return trovati


def _punteggio_ricerca(nw: list, elementi: list, usate: list) -> tuple:
    """Piu' basso = piu' pertinente: (senza frase esatta, termini non nell'ordine scritto,
    parole significative comprese tra il primo e l'ultimo termine trovato)"""
    ha_frase = any(t == "F" for t, _p in elementi)
    puntatore, in_ordine = usate[0], True
    for tipo, parole in elementi:
        pos = None
        for p in usate:
            if p < puntatore:
                continue
            if (tipo == "F" and _parola_uguale(nw[p], parole[0])) or (tipo == "L" and parole[0] in nw[p]):
                pos = p
                break
        if pos is None:
            in_ordine = False
            break
        puntatore = pos + (len(parole) if tipo == "F" else 1)
    spazio = sum(1 for p in range(usate[0], usate[-1] + 1) if _parola_significativa(nw[p]))
    return (0 if ha_frase else 1, 0 if in_ordine else 1, spazio)


def _snippet_ricerca_html(orig: list, usate: list, colore_css: str, contesto: int) -> str:
    """Testo attorno al trovato, con le parole trovate evidenziate"""
    a = max(0, usate[0] - contesto)
    b = min(len(orig), usate[-1] + 1 + contesto)
    marcate = set(usate)
    pezzi = []
    k = a
    while k < b:
        if k in marcate:
            j = k
            while j + 1 < b and j + 1 in marcate:
                j += 1
            testo = html_lib.escape(" ".join(orig[k:j + 1]))
            pezzi.append(f'<span style="background-color:{colore_css}; color:#000000;">'
                         f'<b>{testo}</b></span>')
            k = j + 1
        else:
            pezzi.append(html_lib.escape(orig[k]))
            k += 1
    return ("\u2026 " if a > 0 else "") + " ".join(pezzi) + (" \u2026" if b < len(orig) else "")


# ============================================================================
# WIDGET CANVAS: disegna le pagine e gestisce la selezione col mouse
# ============================================================================
class EditorTestoInline(QTextEdit):
    """Casella di testo trasparente posata direttamente sulla pagina: si scrive dove
    comparira' il testo, con la dimensione/colore/stile scelti, come se si scrivesse sul PDF.
    Invio = a capo (nuovo paragrafo). Si conferma cliccando fuori (o con Ctrl+Invio), si annulla
    con Esc. I bordi e gli angoli si trascinano per ridimensionare la casella. Il tasto destro
    apre taglia/copia/incolla, dimensione, colore, stile e allineamento del paragrafo."""

    def __init__(self, canvas, indice: int, x_pdf: float, y_pdf: float, testo: str,
                 size: float, colore: str, stile: str, originale=None, allin: str = "", box=None):
        super().__init__(canvas)
        self.canvas = canvas
        self.indice = indice
        self.x_pdf, self.y_pdf = x_pdf, y_pdf
        self.size, self.colore, self.stile = float(size), colore, _normalizza_stile(stile)
        self.box = [float(box[0]), float(box[1])] if box else None   # None = si adatta al testo
        self.originale = originale       # dati del testo che si sta modificando (None = nuovo)
        self._chiuso = False
        self._modale = False             # menu/dialoghi aperti: non confermare per perdita di focus
        self.setFrameShape(QFrame.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setLineWrapMode(QTextEdit.WidgetWidth)
        self.setWordWrapMode(QTextOption.WrapAtWordBoundaryOrAnywhere)
        self.setAcceptRichText(False)
        self.document().setDocumentMargin(0)
        self.setPlainText(testo)
        self.applica_formato()
        self.applica_allineamenti(allin)
        self.textChanged.connect(self.adatta)

    # --- formato -----------------------------------------------------------
    def applica_formato(self):
        sc = self.canvas.scala
        px = max(4, int(round(self.size * sc)))
        f = QFont(_famiglia_font(self.stile))
        f.setStyleHint(QFont.Serif)
        f.setPixelSize(px)
        f.setBold("b" in self.stile)
        f.setItalic("i" in self.stile)
        f.setUnderline("u" in self.stile)
        self.setFont(f)
        r, g, b = (int(c * 255) for c in TESTO_COLORI.get(self.colore, TESTO_COLORI["nero"])[0])
        _sf = _sfondo_rgb(self.stile)
        _co = _cornice_rgb(self.stile)
        _bg_css = (f"rgba({int(_sf[0] * 255)},{int(_sf[1] * 255)},{int(_sf[2] * 255)},255)"
                   if _sf else "rgba(255,255,255,170)")
        _bordo_css = (f"border: 1px solid rgb({int(_co[0] * 255)},{int(_co[1] * 255)},{int(_co[2] * 255)}); "
                      if _co else "")
        self.setStyleSheet(
            f"QTextEdit {{ background: {_bg_css}; {_bordo_css}"
            f"color: rgb({r},{g},{b}); selection-background-color: rgb(90,160,250); "
            "selection-color: white; }")
        # interlinea come nel PDF
        self.blockSignals(True)
        cur = QTextCursor(self.document())
        cur.select(QTextCursor.Document)
        fmt = QTextBlockFormat()
        fmt.setLineHeight(px * INTERLINEA_TESTO, QTextBlockFormat.FixedHeight)
        cur.mergeBlockFormat(fmt)
        self.blockSignals(False)

    # --- allineamento per paragrafo -----------------------------------------
    _FLAG_ALLIN = {"l": Qt.AlignLeft, "c": Qt.AlignHCenter, "r": Qt.AlignRight, "j": Qt.AlignJustify}

    @staticmethod
    def _lettera_da_flag(flag) -> str:
        if flag & Qt.AlignJustify:
            return "j"
        if flag & Qt.AlignHCenter:
            return "c"
        if flag & Qt.AlignRight:
            return "r"
        return "l"

    def applica_allineamenti(self, allin: str):
        allin = "".join(c for c in (allin or "") if c in "lcrj")
        self.blockSignals(True)
        blocco, i = self.document().firstBlock(), 0
        while blocco.isValid():
            fmt = QTextBlockFormat()
            fmt.setAlignment(self._FLAG_ALLIN[allin[i] if i < len(allin) else "l"])
            QTextCursor(blocco).mergeBlockFormat(fmt)
            blocco, i = blocco.next(), i + 1
        self.blockSignals(False)

    def allineamenti(self) -> str:
        """Una lettera per paragrafo (blocco) del testo"""
        lettere, blocco = [], self.document().firstBlock()
        while blocco.isValid():
            lettere.append(self._lettera_da_flag(blocco.blockFormat().alignment()))
            blocco = blocco.next()
        return "".join(lettere)

    def allineamento_corrente(self) -> str:
        return self._lettera_da_flag(self.textCursor().blockFormat().alignment())

    def imposta_allineamento(self, lettera: str, tutto: bool = False):
        flag = self._FLAG_ALLIN[lettera]
        if tutto:
            cur = QTextCursor(self.document())
            cur.select(QTextCursor.Document)
            fmt = QTextBlockFormat()
            fmt.setAlignment(flag)
            cur.mergeBlockFormat(fmt)
        else:
            self.setAlignment(flag)       # paragrafo del cursore, o paragrafi selezionati
        self.adatta()

    # --- geometria ----------------------------------------------------------
    def adatta(self):
        """Dimensiona e posiziona la casella in base a contenuto, box scelto e zoom"""
        c = self.canvas
        if self.indice >= len(c.pagine):
            return
        sc = c.scala
        pagina = c.pagine[self.indice]
        larg_pag, _ = c.dimensioni_logiche(pagina)
        ox, oy = c.offset_x_pagina(pagina), c.offset_y_pagina(self.indice)
        pad = int(round(PAD_TESTO * sc))
        x = int(round(ox + self.x_pdf * sc))
        y = int(round(oy + self.y_pdf * sc))
        doc = self.document()
        if self.box is None:
            doc.setTextWidth(-1)
            w = max(60, min(int(doc.idealWidth()) + 2 * pad + 6, ox + larg_pag - x - 4))
        else:
            w = max(40, int(round(self.box[0] * sc)))
        self.setViewportMargins(pad, 0, pad, 0)
        self.resize(w, max(self.height(), 10))
        doc.setTextWidth(w - 2 * pad)
        contenuto = int(doc.size().height())
        # fa coincidere la linea di base della prima riga con quella che avra' nel PDF
        tm = 0
        lay = doc.firstBlock().layout()
        if lay is not None and lay.lineCount() > 0:
            ln = lay.lineAt(0)
            tm = max(0, int(round(BASE_TESTO * self.size * sc - (ln.y() + ln.ascent()))))
        self.setViewportMargins(pad, tm, pad, 0)
        h_min = int(round(self.box[1] * sc)) if self.box is not None else 0
        h = max(contenuto + tm + 2, int(self.size * sc * 1.3) + tm, h_min)
        self.setGeometry(x, y, w, h)
        c.update()

    def imposta_box_da_geometria(self, geo):
        """Dopo un trascinamento dei bordi: la casella passa a misura scelta dall'utente"""
        c = self.canvas
        sc = c.scala
        pagina = c.pagine[self.indice]
        ox, oy = c.offset_x_pagina(pagina), c.offset_y_pagina(self.indice)
        self.x_pdf = max(0.0, (geo.left() - ox) / sc)
        self.y_pdf = max(0.0, (geo.top() - oy) / sc)
        self.box = [geo.width() / sc, geo.height() / sc]
        self.adatta()

    def box_finale(self):
        """(larghezza, altezza) in punti PDF se la casella e' stata ridimensionata, altrimenti None"""
        if self.box is None:
            return None
        sc = self.canvas.scala
        return (self.width() / sc, self.height() / sc)

    # --- chiusura e tastiera ---------------------------------------------------
    def chiudi(self, conferma: bool, silenzioso: bool = False):
        if self._chiuso:
            return
        self._chiuso = True
        testo = self.toPlainText().rstrip() if conferma else None
        self.canvas.editor_terminato(self, testo, silenzioso)

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self.chiudi(False)
            return
        if e.key() in (Qt.Key_Return, Qt.Key_Enter) and (e.modifiers() & Qt.ControlModifier):
            self.chiudi(True)
            return
        super().keyPressEvent(e)

    def focusOutEvent(self, e):
        super().focusOutEvent(e)
        if self._modale or e.reason() == Qt.PopupFocusReason:
            return
        QTimer.singleShot(0, self._chiudi_se_perso_focus)

    def _chiudi_se_perso_focus(self):
        """Il controllo e' rimandato: afferrare un bordo per ridimensionare toglie il focus alla
        casella (il clic cade sulla pagina), ma in quel caso non va confermata e chiusa"""
        if self._modale or self._chiuso or self.hasFocus():
            return
        self.chiudi(True)

    def contextMenuEvent(self, e):
        self._modale = True
        try:
            menu = QMenu(self)
            a_ok = menu.addAction("✅ Conferma testo (Ctrl+Invio)")
            a_no = menu.addAction("✖ Annulla (Esc)")
            menu.addSeparator()
            ha_sel = self.textCursor().hasSelection()
            a_taglia = menu.addAction("✂️ Taglia")
            a_taglia.setEnabled(ha_sel)
            a_copia = menu.addAction("📋 Copia")
            a_copia.setEnabled(ha_sel)
            a_incolla = menu.addAction("📥 Incolla")
            a_incolla.setEnabled(bool(QApplication.clipboard().text()))
            a_tutto = menu.addAction("🔤 Seleziona tutto")
            menu.addSeparator()
            mappa = aggiungi_voci_formato_testo(menu, self.size, self.colore, self.stile)
            menu.addSeparator()
            mappa.update(aggiungi_voci_allineamento(
                menu, self.allineamento_corrente(), "↔ Allineamento del paragrafo", "allin_par"))
            mappa.update(aggiungi_voci_allineamento(
                menu, "", "↔ Allineamento di tutto il testo", "allin_tutto"))
            scelta = menu.exec_(e.globalPos())
            if scelta is None:
                return
            if scelta is a_taglia:
                self.cut()
            elif scelta is a_copia:
                self.copy()
            elif scelta is a_incolla:
                self.insertPlainText(QApplication.clipboard().text())   # sempre testo semplice
            elif scelta is a_tutto:
                self.selectAll()
            elif scelta is a_ok:
                QTimer.singleShot(0, lambda: self.chiudi(True))
            elif scelta is a_no:
                QTimer.singleShot(0, lambda: self.chiudi(False))
            elif scelta in mappa:
                tipo, valore = mappa[scelta]
                if tipo in ("allin_par", "allin_tutto"):
                    self.imposta_allineamento(valore, tutto=(tipo == "allin_tutto"))
                else:
                    nuovo = applica_scelta_formato(self, mappa[scelta], self.size, self.colore, self.stile)
                    if nuovo:
                        self.size, self.colore, self.stile = nuovo
                        self.applica_formato()
                        self.adatta()
        finally:
            self._modale = False
            if not self._chiuso:
                self.setFocus()


class EditorCampoModulo(QLineEdit):
    """Casella che si sovrappone a un campo di testo di un modulo PDF: si scrive
    direttamente nel campo. Invio conferma, Esc annulla, perdere il fuoco conferma."""
    def __init__(self, canvas, valore: str):
        super().__init__(valore, canvas)
        self._canvas = canvas
        self._finito = False
        self.setFrame(False)
        self.returnPressed.connect(lambda: self.chiudi(True))

    def chiudi(self, conferma: bool):
        if self._finito:
            return
        self._finito = True
        self._canvas._campo_terminato(self, self.testo() if conferma else None)

    def testo(self) -> str:
        return self.text()

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self.chiudi(False)
            return
        super().keyPressEvent(e)

    def focusOutEvent(self, e):
        super().focusOutEvent(e)
        if not self._finito and e.reason() != Qt.PopupFocusReason:
            self.chiudi(True)


class EditorCampoModuloMultiriga(QPlainTextEdit):
    """Come EditorCampoModulo, per i campi su piu' righe (Ctrl+Invio conferma)"""
    def __init__(self, canvas, valore: str):
        super().__init__(valore, canvas)
        self._canvas = canvas
        self._finito = False
        self.setFrameStyle(QFrame.NoFrame)

    def chiudi(self, conferma: bool):
        if self._finito:
            return
        self._finito = True
        self._canvas._campo_terminato(self, self.testo() if conferma else None)

    def testo(self) -> str:
        return self.toPlainText()

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self.chiudi(False)
            return
        if e.key() in (Qt.Key_Return, Qt.Key_Enter) and (e.modifiers() & Qt.ControlModifier):
            self.chiudi(True)
            return
        super().keyPressEvent(e)

    def focusOutEvent(self, e):
        super().focusOutEvent(e)
        if not self._finito and e.reason() != Qt.PopupFocusReason:
            self.chiudi(True)


class CanvasPDF(QWidget):
    """
    Disegna tutte le pagine del documento in verticale (con un po' di
    spazio tra una e l'altra) e gestisce la selezione di porzioni di
    testo tramite trascinamento del mouse. La selezione è puramente
    rettangolare (non segue il flusso del testo carattere per carattere,
    come farebbe un editor): è la stessa logica di un evidenziatore reale
    passato sopra una pagina stampata.

    Le dimensioni di ciascuna pagina (per il posizionamento e per capire
    su quale pagina cade un clic) si calcolano dai metadati
    (larghezza/altezza in punti PDF × scala corrente), non dalla
    dimensione del pixmap: così il layout è corretto anche per le pagine
    non ancora renderizzate (mostrate come rettangolo grigio segnaposto
    finché non diventano visibili e vengono renderizzate pigramente).
    """

    COLORE_SEGNAPOSTO = QColor(235, 235, 235)

    # Stato del tratto di pennarello in corso (vedi mousePressEvent)
    _sott = None                # sottolineatura in corso: {pagina, x0, x1, y} in punti PDF
    _tratto_attivo = False
    _flusso_att = False         # flusso a fine riga gia' attivato nel trascinamento in corso
    _tratto_flusso = None       # pennarello a flusso: [[QPoint, QPoint], ...] un tratto per riga
    _tratto_punti = []
    _tratto_pagina = 0
    _frammento_freccia = None   # porzione indicata dalla freccia (per qualche secondo)
    _freccia_rect = None        # (pagina, rect) indicati dalla freccia (segnalibri nativi)
    _pos_press = None           # dove e' stato premuto il tasto sinistro (per riconoscere un clic)
    _su_link = False            # il mouse e' sopra un collegamento (cursore a mano)
    _freccia_drag = None        # freccia fissata che si sta spostando/allungando
    _su_freccia = None          # parte di freccia sotto il mouse: 'inizio' / 'fine' / 'corpo'
    _freccia_evid = None        # freccia sotto il mouse (se ne mostrano le maniglie)
    RAGGIO_PRESA_FRECCIA = 9    # px: raggio di presa delle estremita'
    _testo_drag = None          # trascinamento di un testo aggiunto (strumento Testo)
    _omissis_drag = None        # rettangolo di omissis che si sta disegnando
    _editor_testo = None        # casella di scrittura diretta sulla pagina (strumento Testo)
    _editor_campo = None        # casella sovrapposta a un campo di modulo PDF
    _ridim = None               # ridimensionamento in corso della casella di testo
    _cursore_ridim = False
    _guida = None               # (indice pagina, fitz.Rect della riga) sotto il cursore
    _guida_tastiera = False     # True = la guida e' stata mossa con le frecce (il mouse non la sposta)
    _pos_mouse_guida = None     # ultima posizione globale del mouse vista dalla guida
    _link_sel = False           # Ctrl+Maiusc+trascina in corso: selezione per un collegamento
    _multi = None               # freccia a piu' segmenti in costruzione: {pagina, punti, corr}
    _copia_ctrl = False         # Ctrl+clic in corso: copia di parole negli appunti
    _copia_stato = None         # ultima copia: {pagina, i (prima parola), n (parole), t}
    _copia_flash = None         # parole appena copiate, evidenziate per un attimo {pagina, rects, t}

    # --- Copia negli appunti con Ctrl+clic -------------------------------
    def _parole_per_copia(self, indice: int) -> list:
        """Parole della pagina (x0, y0, x1, y1, testo, blocco, riga, n) in ordine di lettura"""
        doc = self.finestra.documento
        cache = self.__dict__.setdefault("_cache_parole_copia", {})
        chiave = (id(doc), indice)
        if chiave not in cache:
            try:
                cache[chiave] = [p for p in doc[indice].get_text("words") if str(p[4]).strip()]
            except Exception:
                cache[chiave] = []
            if len(cache) > 40:                      # niente accumulo su documenti lunghi
                cache.pop(next(iter(cache)))
        return cache[chiave]

    @staticmethod
    def _parola_a(parole: list, px: float, py: float):
        """Indice della parola sotto il punto (coordinate PDF); se il punto cade tra due
        parole della stessa riga, quella piu' vicina entro pochi punti"""
        tol = 1.0
        for k, p in enumerate(parole):
            if p[0] - tol <= px <= p[2] + tol and p[1] - tol <= py <= p[3] + tol:
                return k
        migliore, distanza = None, 8.0
        for k, p in enumerate(parole):
            if p[1] <= py <= p[3]:
                d = p[0] - px if px < p[0] else px - p[2]
                if d < distanza:
                    migliore, distanza = k, d
        return migliore

    def _copia_con_clic(self, pos: QPoint):
        """Ctrl+clic: copia negli appunti la parola cliccata; clic ripetuti in rapida
        successione sulla stessa parola aggiungono una parola alla volta verso destra"""
        trovato = self.trova_pagina_e_punto_locale(pos)
        if not trovato or self.scala <= 0:
            return
        indice, locale = trovato
        parole = self._parole_per_copia(indice)
        i = self._parola_a(parole, locale.x() / self.scala, locale.y() / self.scala)
        if i is None:
            self.finestra.mostra_messaggio_temporaneo("Nessuna parola da copiare qui")
            return
        ora = time.monotonic()
        prec = self._copia_stato
        if (prec and prec['pagina'] == indice and prec['i'] == i
                and (ora - prec['t']) * 1000 <= Config.COPIA_CLIC_INTERVALLO_MS):
            richieste = prec['richieste'] + 1
        else:
            richieste = 1
        richieste = min(richieste, Config.COPIA_CLIC_MAX_PAROLE)
        scelte = parole[i:i + richieste]
        self._copia_stato = {'pagina': indice, 'i': i, 'richieste': richieste, 't': ora}
        testo = " ".join(str(p[4]) for p in scelte)
        QApplication.clipboard().setText(testo)

        # rettangoli da lampeggiare: una fascia per riga
        rects, corrente, riga = [], None, None
        for p in scelte:
            r = fitz.Rect(p[0], p[1], p[2], p[3])
            if (p[5], p[6]) == riga and corrente is not None:
                corrente |= r
                rects[-1] = corrente
            else:
                corrente, riga = r, (p[5], p[6])
                rects.append(corrente)
        self._copia_flash = {'pagina': indice, 'rects': rects, 't': ora}
        self.update()
        QTimer.singleShot(Config.COPIA_EVIDENZIA_MS, lambda t=ora: self._togli_flash_copia(t))

        breve = testo if len(testo) <= 60 else testo[:57] + "…"
        n = len(scelte)
        self.finestra.mostra_messaggio_temporaneo(
            f"📋 Copiat{'a' if n == 1 else 'e'} {n} parol{'a' if n == 1 else 'e'}: «{breve}»"
            + ("  (clic ancora per aggiungerne)" if n < Config.COPIA_CLIC_MAX_PAROLE else ""))

    def _togli_flash_copia(self, t):
        if self._copia_flash is not None and self._copia_flash['t'] == t:
            self._copia_flash = None
            self.update()

    def __init__(self, finestra: 'LettorePDF'):
        super().__init__()
        self.finestra = finestra
        self._timer_freccia = QTimer(self)
        self._timer_freccia.setSingleShot(True)
        self._timer_freccia.timeout.connect(self._nascondi_freccia)
        self.pagine: List[PaginaRenderizzata] = []
        self.scala = 1.0
        self.selezione_corrente: Optional[Dict] = None
        self._trascinamento_attivo = False
        self._link_cache: Dict[int, list] = {}   # collegamenti di ogni pagina (in punti PDF)
        self._righe_cache: Dict[int, list] = {}  # righe di testo di ogni pagina (in punti PDF)
        self._campi_cache: Dict[int, list] = {}  # campi compilabili di ogni pagina
        self.setMouseTracking(True)              # per il cursore a mano sui collegamenti
        self.frammento_evidenziato: Optional[Frammento] = None  # voce scelta nell'elenco
        # Layout precalcolato (dimensioni e posizione verticale di ogni
        # pagina): evita di rifare somme su tutte le pagine ad ogni
        # scorrimento, ridisegno o clic
        self._dim: List[Tuple[int, int]] = []
        self._tops: List[int] = []
        # Rotazione puramente visiva del documento, a incrementi di 45°.
        self.rotazione_gradi = 0

        self.setContextMenuPolicy(Qt.CustomContextMenu)
        self.customContextMenuRequested.connect(
            lambda pos: self.finestra.mostra_menu_contestuale(pos)
        )
        self.setSizePolicy(QSizePolicy.Fixed, QSizePolicy.Fixed)

    def imposta_pagine(self, pagine: List[PaginaRenderizzata], scala: float):
        self.chiudi_editor_testo(False, silenzioso=True)
        self.pagine = pagine
        self.selezione_corrente = None
        self._link_cache = {}
        self._righe_cache = {}
        self._campi_cache = {}
        self._guida = None
        self._guida_tastiera = False
        self.imposta_scala(scala)

    def imposta_scala(self, scala: float):
        """Ricalcola una sola volta dimensioni e posizioni di tutte le
        pagine (a ogni apertura file o cambio di zoom)"""
        self.chiudi_editor_campo(True)
        self.scala = scala
        angolo = math.radians(self.rotazione_gradi % 360)
        cos_a, sin_a = abs(math.cos(angolo)), abs(math.sin(angolo))
        self._dim = [
            (
                max(1, round((p.larghezza_pt * cos_a + p.altezza_pt * sin_a) * scala)),
                max(1, round((p.larghezza_pt * sin_a + p.altezza_pt * cos_a) * scala)),
            )
            for p in self.pagine
        ]
        self._tops = []
        y = 0
        for _, altezza in self._dim:
            self._tops.append(y)
            y += altezza + Config.SPAZIO_TRA_PAGINE
        larghezza = max((w for w, _ in self._dim), default=1)
        self.setFixedSize(max(larghezza, 1), max(y, 1))
        if self._editor_testo is not None:
            self._editor_testo.applica_formato()
            self._editor_testo.adatta()
        self.update()

    # --- Scrittura diretta del testo sulla pagina --------------------------
    def avvia_editor_testo(self, indice, x, y, testo, size, colore, stile, originale=None,
                           allin="", box=None):
        self.chiudi_editor_testo(True)
        ed = EditorTestoInline(self, indice, x, y, testo, size, colore, stile, originale, allin, box)
        self._editor_testo = ed
        ed.adatta()
        ed.show()
        ed.setFocus()
        ed.moveCursor(QTextCursor.End)

    # --- Ridimensionamento della casella trascinandone i bordi -----------------
    def _zona_ridim(self, pos):
        """(sinistra, destra, alto, basso) se pos e' sulla fascia attorno ai bordi della
        casella in scrittura, altrimenti None"""
        ed = self._editor_testo
        if ed is None:
            return None
        g = ed.geometry()
        if g.contains(pos) or not g.adjusted(-8, -8, 8, 8).contains(pos):
            return None
        return (pos.x() < g.left(), pos.x() > g.right(), pos.y() < g.top(), pos.y() > g.bottom())

    @staticmethod
    def _cursore_zona(z):
        l, r, t, b = z
        if (l or r) and (t or b):
            return Qt.SizeFDiagCursor if (l and t) or (r and b) else Qt.SizeBDiagCursor
        return Qt.SizeHorCursor if (l or r) else Qt.SizeVerCursor

    def _ridimensiona_editor(self, pos):
        r, ed = self._ridim, self._editor_testo
        if ed is None:
            return
        g0, d = r['geo'], pos - r['start']
        l, rr, t, b = r['z']
        pg = self.pagine[ed.indice]
        ox, larg = self.offset_x_pagina(pg), self.dimensioni_logiche(pg)[0]
        x0, x1 = g0.left(), g0.right() + 1
        y0, y1 = g0.top(), g0.bottom() + 1
        min_w, min_h = 40, int(ed.size * self.scala * 1.3) + 4
        if l:
            x0 = min(max(g0.left() + d.x(), ox), x1 - min_w)
        if rr:
            x1 = max(min(g0.right() + 1 + d.x(), ox + larg), x0 + min_w)
        if t:
            y0 = min(g0.top() + d.y(), y1 - min_h)
        if b:
            y1 = max(g0.bottom() + 1 + d.y(), y0 + min_h)
        ed.imposta_box_da_geometria(QRect(x0, y0, x1 - x0, y1 - y0))

    def avvia_editor_campo(self, indice: int, rect, valore: str, multiriga: bool,
                           corpo_pt: float, max_car: int, callback):
        """Scrittura diretta in un campo di modulo: callback(valore) a conferma"""
        self.chiudi_editor_campo(True)
        self.chiudi_editor_testo(True)
        ed = (EditorCampoModuloMultiriga if multiriga else EditorCampoModulo)(self, valore)
        ed._callback = callback
        if max_car > 0 and not multiriga:
            ed.setMaxLength(max_car)
        ed._indice = indice
        x = self.offset_x_pagina(self.pagine[indice]) + int(rect.x0 * self.scala)
        y = self._tops[indice] + int(rect.y0 * self.scala)
        w = max(20, int(rect.width * self.scala))
        h = max(14, int(rect.height * self.scala))
        ed.setGeometry(x, y, w, h)
        f = ed.font()
        f.setPixelSize(max(8, int(min(corpo_pt, rect.height * 0.7) * self.scala)))
        ed.setFont(f)
        ed.setStyleSheet("background: #fff8c4; color: #000000; border: 1px solid #2b7cd3;")
        self._editor_campo = ed
        ed.show()
        ed.setFocus()
        if not multiriga:
            ed.selectAll()

    def chiudi_editor_campo(self, conferma: bool = True):
        if self._editor_campo is not None:
            self._editor_campo.chiudi(conferma)

    def _campo_terminato(self, ed, valore):
        if self._editor_campo is ed:
            self._editor_campo = None
        callback = getattr(ed, "_callback", None)
        ed.hide()
        ed.deleteLater()
        self.update()
        if valore is not None and callback is not None:
            callback(valore)

    def chiudi_editor_testo(self, conferma: bool = True, silenzioso: bool = False):
        if self._editor_testo is not None:
            self._editor_testo.chiudi(conferma, silenzioso)

    def editor_terminato(self, ed, testo, silenzioso=False):
        if self._editor_testo is ed:
            self._editor_testo = None
        ed.hide()
        ed.deleteLater()
        self.update()
        if not silenzioso:
            self.finestra.fine_modifica_testo(ed, testo)

    def dimensioni_logiche(self, pagina: PaginaRenderizzata) -> Tuple[int, int]:
        """Dimensioni (larghezza, altezza) in pixel alla scala corrente,
        note subito dai metadati anche se la pagina non e' ancora renderizzata"""
        return self._dim[pagina.indice]

    def offset_y_pagina(self, indice: int) -> int:
        return self._tops[indice]

    def offset_x_pagina(self, pagina: PaginaRenderizzata) -> int:
        larghezza, _ = self._dim[pagina.indice]
        return max(0, (self.width() - larghezza) // 2)

    def indice_pagina_a_y(self, y: int) -> int:
        """Indice della pagina che contiene la coordinata y (o di quella
        che la precede, se y cade nello spazio tra due pagine).
        Ricerca binaria: O(log n) invece di scorrere tutte le pagine."""
        if not self._tops:
            return 0
        return max(0, min(len(self._tops) - 1, bisect_right(self._tops, y) - 1))

    def indice_pagina_corrente(self, y: int, altezza_vista: int = 0) -> int:
        """Pagina 'corrente' per l'indicatore. Con altezza_vista > 0 e' la pagina
        di cui e' visibile la porzione maggiore nell'intervallo [y, y + altezza_vista]
        (cosi' l'indicatore cambia appena la pagina successiva occupa piu' spazio);
        senza, la prima il cui bordo inferiore sta sotto la coordinata y."""
        if not self._tops:
            return 0
        i = self.indice_pagina_a_y(y)
        if altezza_vista > 0:
            fondo = y + altezza_vista
            migliore, max_visibile = i, -1
            j = i
            while j < len(self._tops) and self._tops[j] < fondo:
                visibile = min(fondo, self._tops[j] + self._dim[j][1]) - max(y, self._tops[j])
                if visibile > max_visibile:
                    migliore, max_visibile = j, visibile
                j += 1
            return migliore
        if y >= self._tops[i] + self._dim[i][1] and i + 1 < len(self._tops):
            i += 1
        return i

    def aggiorna_area_pagina(self, indice: int):
        """Ridisegna solo la zona occupata da una pagina (non tutto il widget)"""
        if 0 <= indice < len(self._tops):
            self.update(QRect(0, self._tops[indice], self.width(), self._dim[indice][1]))

    def _aggancia_testo_trascinato(self, d: dict, pos) -> None:
        """Allinea il testo che si sta spostando agli altri testi aggiunti della pagina sotto il
        cursore (bordo sinistro/centro/bordo destro, alto/linea di base/centro/basso): corregge
        d['dx'], d['dy'] e prepara in d['guide'] le linee da disegnare (coordinate PDF della pagina)."""
        doc = self.finestra.documento
        sc = self.scala
        if doc is None or sc <= 0:
            return
        dest = self.indice_pagina_a_y(pos.y())
        if not (0 <= dest < doc.page_count) or d['indice'] >= len(self.pagine) or dest >= len(self.pagine):
            return
        r = d['rect']
        # posizione attuale dell'angolo in alto a sinistra, nel sistema della pagina di destinazione
        tl_x = (self.offset_x_pagina(self.pagine[d['indice']]) + (r.x0 + d['dx']) * sc
                - self.offset_x_pagina(self.pagine[dest])) / sc
        tl_y = (self.offset_y_pagina(d['indice']) + (r.y0 + d['dy']) * sc
                - self.offset_y_pagina(dest)) / sc
        w, h = r.x1 - r.x0, r.y1 - r.y0
        base = BASE_TESTO * d['size']
        mie_x = (tl_x, tl_x + w / 2, tl_x + w)
        mie_y = (tl_y, tl_y + base, tl_y + h / 2, tl_y + h)
        altri = []
        pagina = doc[dest]            # da tenere in vita: le annotazioni la referenziano debolmente
        for a in annotazioni_testo_aggiunto(pagina):
            ra = rect_annot_visuale(a, pagina)
            if (dest == d['indice'] and abs(ra.x0 - r.x0) < 0.05 and abs(ra.y0 - r.y0) < 0.05
                    and abs(ra.x1 - r.x1) < 0.05 and abs(ra.y1 - r.y1) < 0.05):
                continue                                   # il testo stesso
            sz = dati_annotazione_testo(a)["size"]
            altri.append((ra, (ra.x0, (ra.x0 + ra.x1) / 2, ra.x1),
                          (ra.y0, ra.y0 + BASE_TESTO * sz, (ra.y0 + ra.y1) / 2, ra.y1)))
        # testo originale del PDF: una voce per ogni riga (calcolata una volta per pagina e trascinamento)
        cache = d.setdefault('_righe_pdf', {})
        if dest not in cache:
            righe_pdf = []
            if Config.GUIDE_TESTO_CON_TESTO_PDF:
                try:
                    # i testi aggiunti compaiono anche nell'estrazione del testo: si escludono (sono gia' tra gli altri)
                    zone_aggiunte = [rect_annot_visuale(a, pagina) + (-1, -1, 1, 1) for a in annotazioni_testo_aggiunto(pagina)]
                    for blocco in pagina.get_text("dict").get("blocks", []):
                        for riga in blocco.get("lines", []):
                            spans = [sp for sp in riga.get("spans", []) if sp.get("text", "").strip()]
                            dx_, dy_ = riga.get("dir", (1, 0))
                            if not spans or abs(dy_) > 0.01 or dx_ < 0.99:
                                continue                           # solo righe orizzontali non vuote
                            x0_, y0_, x1_, y1_ = riga["bbox"]
                            if any(z.contains(fitz.Point((x0_ + x1_) / 2, (y0_ + y1_) / 2)) for z in zone_aggiunte):
                                continue
                            base_y = spans[0]["origin"][1]
                            righe_pdf.append((fitz.Rect(x0_, y0_, x1_, y1_),
                                              (x0_ - PAD_TESTO, (x0_ + x1_) / 2, x1_ + PAD_TESTO),   # bordi della casella = bordi delle lettere
                                              (y0_, base_y, (y0_ + y1_) / 2, y1_)))
                except Exception:
                    righe_pdf = []
            cache[dest] = righe_pdf
        altri += cache[dest]
        if not altri:
            return
        soglia = Config.GUIDE_TESTO_SOGLIA_PX / sc

        def miglior(mie, indice):
            migliore = None
            for _ra, ax, ay in altri:
                for k, v in enumerate((ax, ay)[indice]):
                    delta = v - mie[k]
                    if abs(delta) <= soglia and (migliore is None or abs(delta) < abs(migliore)):
                        migliore = delta
            return migliore

        sx, sy = miglior(mie_x, 0), miglior(mie_y, 1)
        if sx is not None:
            tl_x += sx
            d['dx'] += sx
        if sy is not None:
            tl_y += sy
            d['dy'] += sy
        mie_x = (tl_x, tl_x + w / 2, tl_x + w)
        mie_y = (tl_y, tl_y + base, tl_y + h / 2, tl_y + h)
        tol = 0.3
        vert, orizz = {}, {}      # una sola linea per coordinata, estesa fino agli elementi allineati
        for ra, ax, ay in altri:
            if sx is not None:
                for k in range(3):
                    if abs(ax[k] - mie_x[k]) <= tol:
                        v = vert.setdefault(round(mie_x[k], 1), [mie_x[k], tl_y - 6, tl_y + h + 6])
                        v[1], v[2] = min(v[1], ra.y0 - 6), max(v[2], ra.y1 + 6)
            if sy is not None:
                for k in range(4):
                    if abs(ay[k] - mie_y[k]) <= tol:
                        o = orizz.setdefault(round(mie_y[k], 1), [mie_y[k], tl_x - 6, tl_x + w + 6])
                        o[1], o[2] = min(o[1], ra.x0 - 6), max(o[2], ra.x1 + 6)
        verticali, orizzontali = [tuple(v) for v in vert.values()], [tuple(o) for o in orizz.values()]
        if verticali or orizzontali:
            d['guide'] = {'dest': dest, 'v': verticali, 'h': orizzontali}

    def trova_pagina_e_punto_locale(self, punto_widget: QPoint):
        """Trova su quale pagina cade un punto del widget, restituendo
        (indice_pagina, punto_locale_rispetto_all_angolo_della_pagina)"""
        if not self.pagine:
            return None
        i = self.indice_pagina_a_y(punto_widget.y())
        larghezza, altezza = self._dim[i]
        x_offset = self.offset_x_pagina(self.pagine[i])
        y = self._tops[i]
        if QRect(x_offset, y, larghezza, altezza).contains(punto_widget):
            return i, QPoint(punto_widget.x() - x_offset, punto_widget.y() - y)
        return None

    def rettangoli_widget_di_frammento(self, frammento: Frammento) -> List[QRect]:
        if frammento.pagina >= len(self.pagine):
            return []
        pagina = self.pagine[frammento.pagina]
        x_offset = self.offset_x_pagina(pagina)
        y_offset = self.offset_y_pagina(frammento.pagina)
        return [QRect(
            int(r.x0 * self.scala) + x_offset,
            int(r.y0 * self.scala) + y_offset,
            max(1, int((r.x1 - r.x0) * self.scala)),
            max(1, int((r.y1 - r.y0) * self.scala)),
        ) for r in frammento.rettangoli_testo()]

    def parti_per_colore(self, f: Frammento) -> Dict[str, QPainterPath]:
        """Sagome della voce (tratti e rettangoli) raggruppate per colore; dove
        le parti dello stesso colore si sovrappongono il colore non raddoppia"""
        risultato: Dict[str, QPainterPath] = {}
        if f.pagina >= len(self.pagine):
            return risultato

        def sagoma_di(colore):
            if colore not in risultato:
                p = QPainterPath()
                p.setFillRule(Qt.WindingFill)
                risultato[colore] = p
            return risultato[colore]

        if f.tratto:
            pagina = self.pagine[f.pagina]
            ox, oy, sc = self.offset_x_pagina(pagina), self.offset_y_pagina(f.pagina), self.scala
            spessore_px = (f.spessore or Config.SPESSORE_EVIDENZIATORE_PT) * sc
            for t, c in zip(f.tutti_tratti(), f.colori_tratti()):
                punti = [QPointF(x * sc + ox, y * sc + oy) for x, y in t]
                par = bool(f.parentesi)
                if colore_bicolore(c):
                    alto, basso = self._path_tratto_meta(punti, spessore_px, par)
                    sagoma_di(c + ("#alto_par" if par else "#alto")).addPath(alto)
                    sagoma_di(c + ("#basso_par" if par else "#basso")).addPath(basso)
                else:
                    sagoma_di(c).addPath(self._path_tratto(punti, spessore_px, par))
        for r, c in zip(self.rettangoli_widget_di_frammento(f), f.colori_rettangoli()):
            if colore_bicolore(c):
                rf = QRectF(r)
                meta = rf.height() / 2
                sagoma_di(c + "#alto").addRect(QRectF(rf.x(), rf.y(), rf.width(), meta))
                sagoma_di(c + "#basso").addRect(QRectF(rf.x(), rf.y() + meta, rf.width(), meta))
            else:
                sagoma_di(c).addRect(QRectF(r))
        return risultato

    def rect_widget_di_frammento(self, frammento: Frammento) -> Optional[QRect]:
        """Rettangolo che racchiude tutta la voce"""
        rects = self.rettangoli_widget_di_frammento(frammento)
        if not rects:
            return None
        totale = rects[0]
        for r in rects[1:]:
            totale = totale.united(r)
        return totale

    # --- Evidenziatore a pennarello -------------------------------------
    @staticmethod
    def _path_tratto(punti, spessore_px: float, angoli_vivi: bool = False) -> QPainterPath:
        """Sagoma di un tratto di pennarello: la spezzata percorsa dal mouse,
        ispessita (un'unica forma, cosi' le sovrapposizioni dello stesso tratto
        non scuriscono). Con angoli_vivi (parentesi quadra, 4 punti) la sagoma ha le
        due estremita' a punta di freccia."""
        if angoli_vivi and len(punti) == 4:
            contorno = contorno_parentesi([(q.x(), q.y()) for q in punti], spessore_px)
            sagoma = QPainterPath()
            sagoma.addPolygon(QPolygonF([QPointF(x, y) for x, y in contorno]))
            sagoma.closeSubpath()
            return sagoma
        path = QPainterPath()
        path.moveTo(punti[0])
        if len(punti) == 1:
            path.lineTo(QPointF(punti[0].x() + 0.1, punti[0].y()))
        for q in punti[1:]:
            path.lineTo(q)
        stroker = QPainterPathStroker()
        stroker.setWidth(max(1.0, spessore_px))
        stroker.setCapStyle(Qt.FlatCap)
        stroker.setJoinStyle(Qt.MiterJoin if angoli_vivi else Qt.RoundJoin)
        return stroker.createStroke(path)

    @classmethod
    def _path_tratto_meta(cls, punti, spessore_px: float, angoli_vivi: bool = False):
        """Le due meta' (alto, basso) di un tratto a colore doppio, come sagome.
        Tratto normale: due strisce larghe meta' una sopra e una sotto la linea percorsa.
        Parentesi (angoli_vivi): meta' alta e meta' bassa della parentesi."""
        if angoli_vivi:
            intero = cls._path_tratto(punti, spessore_px, True)
            y_mezzo = intero.boundingRect().center().y()
            box = intero.boundingRect().adjusted(-2, -2, 2, 2)
            sopra = QPainterPath()
            sopra.addRect(QRectF(box.left(), box.top(), box.width(), y_mezzo - box.top()))
            sotto = QPainterPath()
            sotto.addRect(QRectF(box.left(), y_mezzo, box.width(), box.bottom() - y_mezzo))
            return intero.intersected(sopra), intero.intersected(sotto)
        coord = [(q.x(), q.y()) for q in punti]
        quarto = spessore_px / 4
        alto = [QPointF(x, y) for x, y in polilinea_spostata(coord, quarto)]
        basso = [QPointF(x, y) for x, y in polilinea_spostata(coord, -quarto)]
        return (cls._path_tratto(alto, spessore_px / 2),
                cls._path_tratto(basso, spessore_px / 2))

    def path_di_frammento(self, f: Frammento) -> Optional[QPainterPath]:
        if not f.tratto or f.pagina >= len(self.pagine):
            return None
        pagina = self.pagine[f.pagina]
        ox, oy, s = self.offset_x_pagina(pagina), self.offset_y_pagina(f.pagina), self.scala
        spessore_px = (f.spessore or Config.SPESSORE_EVIDENZIATORE_PT) * s
        unione = QPainterPath()
        unione.setFillRule(Qt.WindingFill)
        for t in f.tutti_tratti():
            punti = [QPointF(x * s + ox, y * s + oy) for x, y in t]
            unione.addPath(self._path_tratto(punti, spessore_px, f.parentesi))
        return unione

    def _path_tratto_in_corso(self) -> Optional[QPainterPath]:
        dati = self._dati_tratto_in_corso()
        return None if dati is None else self._path_tratto(*dati)

    def _dati_tratto_in_corso(self):
        """(punti, spessore in px, angoli vivi) del tratto che si sta tracciando"""
        if (not self._tratto_attivo or not self._tratto_punti or self._tratto_flusso
                or self._tratto_pagina >= len(self.pagine)):
            return None
        pagina = self.pagine[self._tratto_pagina]
        ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(self._tratto_pagina)
        locali = [(q.x(), q.y()) for q in self._tratto_punti]
        spessore_pt = Config.SPESSORE_EVIDENZIATORE_PT
        angoli_vivi = False
        if Config.TRATTI_VERTICALI_A_PARENTESI and _tratto_verticale(locali):
            # anteprima gia' a parentesi quadra, come sara' una volta rilasciato il tasto
            larghezza_px = self.dimensioni_logiche(pagina)[0]
            locali = _punti_parentesi(locali, larghezza_px, Config.BRACCIO_PARENTESI_PT * self.scala)
            spessore_pt = Config.SPESSORE_PARENTESI_PT
            angoli_vivi = True
        punti = [QPointF(x + ox, y + oy) for x, y in locali]
        return punti, spessore_pt * self.scala, angoli_vivi

    def _muovi_tratto(self, event):
        pagina = self.pagine[self._tratto_pagina]
        larghezza, altezza = self.dimensioni_logiche(pagina)
        locale = QPoint(
            min(max(event.pos().x() - self.offset_x_pagina(pagina), 0), larghezza),
            min(max(event.pos().y() - self.offset_y_pagina(self._tratto_pagina), 0), altezza),
        )
        if not self.finestra.tratto_libero:
            # Arrivati a fine riga e scesi: le righe sotto vengono evidenziate per intero
            righe_f = self._righe_flusso(self._tratto_pagina, self._tratto_punti[0], locale)
            if righe_f:
                sc_f = self.scala
                self._tratto_flusso = [
                    [QPoint(int(x0 * sc_f), int((y0 + y1) / 2 * sc_f)),
                     QPoint(int(x1 * sc_f), int((y0 + y1) / 2 * sc_f))]
                    for x0, y0, x1, y1 in righe_f]
                self.update()
                return
            if self._tratto_flusso is not None:
                self._tratto_flusso = None
                self.update()
            # Modo "linea dritta": riga dritta, come col righello. La direzione e' quella
            # in cui ci si e' mossi di piu' dal punto di partenza: orizzontale se
            # ci si muove soprattutto in orizzontale, verticale se in verticale.
            # (Con Maiusc, invece, si evidenzia a mano libera: vedi sotto.)
            inizio = self._tratto_punti[0]
            if abs(locale.y() - inizio.y()) > abs(locale.x() - inizio.x()):
                locale.setX(inizio.x())     # verticale
            else:
                locale.setY(inizio.y())     # orizzontale
            vecchi = list(self._tratto_punti)
            if locale == inizio:
                self._tratto_punti[:] = [inizio]
            else:
                self._tratto_punti[:] = [inizio, locale]
            ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(self._tratto_pagina)
            spessore = int(Config.SPESSORE_EVIDENZIATORE_PT * self.scala) + 4
            xs = [q.x() for q in vecchi] + [locale.x()]
            ys = [q.y() for q in vecchi] + [locale.y()]
            zona = QRect(QPoint(min(xs), min(ys)), QPoint(max(xs), max(ys))).normalized()
            self.update(zona.adjusted(-spessore, -spessore, spessore, spessore).translated(ox, oy))
            return
        # Maiusc: mano libera. Tornando indietro sul tratto gia' fatto lo si accorcia (come una gomma):
        # se il mouse ripassa vicino a un punto precedente, si taglia tutto cio'
        # che veniva dopo
        punti = self._tratto_punti
        if len(punti) > 2:
            tol = max(4.0, Config.SPESSORE_EVIDENZIATORE_PT * self.scala * 0.35)
            lung = 0.0
            for i in range(len(punti) - 2, -1, -1):
                lung += ((punti[i + 1].x() - punti[i].x()) ** 2
                         + (punti[i + 1].y() - punti[i].y()) ** 2) ** 0.5
                dist = ((locale.x() - punti[i].x()) ** 2 + (locale.y() - punti[i].y()) ** 2) ** 0.5
                if lung > 3 * tol and dist < tol:
                    del punti[i + 1:]
                    self.update(QRect(self.offset_x_pagina(pagina),
                                      self.offset_y_pagina(self._tratto_pagina),
                                      larghezza, altezza))
                    return
        ultimo = self._tratto_punti[-1]
        if abs(locale.x() - ultimo.x()) + abs(locale.y() - ultimo.y()) < 2:
            return
        self._tratto_punti.append(locale)
        ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(self._tratto_pagina)
        spessore = int(Config.SPESSORE_EVIDENZIATORE_PT * self.scala) + 4
        zona = QRect(ultimo, locale).normalized().adjusted(-spessore, -spessore, spessore, spessore)
        self.update(zona.translated(ox, oy))

    _shift_press = False        # Maiusc premuto all'inizio dell'evidenziazione

    def _shift_attivo(self, event) -> bool:
        return bool(event.modifiers() & Qt.ShiftModifier) or self._shift_press

    def _termina_tratto(self, event):
        punti = self._tratto_punti
        pagina = self._tratto_pagina
        flusso = self._tratto_flusso
        self._tratto_attivo = False
        self._tratto_flusso = None
        self._tratto_punti = []
        if flusso:
            # un tratto per riga: le righe contigue si uniscono nella stessa voce
            s = self.scala
            nuova = self._shift_attivo(event)
            try:
                for i_f, (a_f, b_f) in enumerate(flusso):
                    # Maiusc: solo il primo tratto apre una nuova voce, gli altri si uniscono a lei
                    self.finestra.forza_nuova_voce = nuova and i_f == 0
                    self.finestra.aggiungi_tratto_a_raccolta(
                        pagina, [[a_f.x() / s, a_f.y() / s], [b_f.x() / s, b_f.y() / s]])
            finally:
                self.finestra.forza_nuova_voce = False
            self.update()
            return
        lunghezza = sum(
            abs(b.x() - a.x()) + abs(b.y() - a.y()) for a, b in zip(punti, punti[1:])
        )
        if lunghezza >= Config.LUNGHEZZA_MINIMA_TRATTO_PX:
            s = self.scala
            self.finestra.forza_nuova_voce = self._shift_attivo(event)
            try:
                self.finestra.aggiungi_tratto_a_raccolta(pagina, [[q.x() / s, q.y() / s] for q in punti])
            finally:
                self.finestra.forza_nuova_voce = False
        self.update()

    # --- Segno di segnalibro accanto all'inizio del rigo ------------------
    def _geometria_segnalibro(self, f: Frammento):
        """(x0, y0, y1) in punti PDF: inizio e altezza della prima riga della voce"""
        g = f.__dict__.get('_geo_segn')
        if g is not None:
            return g
        try:
            doc = self.finestra.documento
            if doc is not None and 0 <= f.pagina < doc.page_count:
                parole = doc[f.pagina].get_text("words")
                cand = [parole[i] for i in _indici_frammento(parole, f)]
                if cand:
                    alta = min(cand, key=lambda w: (w[1], w[0]))
                    riga = [w for w in cand if abs(w[1] - alta[1]) < 0.5 * max(1.0, alta[3] - alta[1])]
                    g = (min(w[0] for w in riga), min(w[1] for w in riga), max(w[3] for w in riga))
        except Exception:
            g = None
        if g is None:                      # nessun testo (scansione/immagine): angolo della voce
            r = f.rect_pdf
            g = (r.x0, r.y0, min(r.y1, r.y0 + 12.0))
        f._geo_segn = g
        return g

    def rect_simbolo_segnalibro(self, f: Frammento) -> Optional[QRect]:
        if f.pagina >= len(self.pagine):
            return None
        x0, y0, y1 = self._geometria_segnalibro(f)
        return self._rect_simbolo_da_geo(f.pagina, x0, y0, y1)

    def _rect_simbolo_da_geo(self, indice: int, x0: float, y0: float, y1: float) -> Optional[QRect]:
        """Segno del segnalibro a sinistra dell'inizio di una riga (coordinate PDF)"""
        if indice >= len(self.pagine):
            return None
        sc = self.scala
        pagina = self.pagine[indice]
        ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(indice)
        h = max(12.0, min(20.0, (y1 - y0) * sc))
        w = h * 0.6
        x = ox + max(2.0, x0 * sc - w - 3.0)
        y = oy + y0 * sc + ((y1 - y0) * sc - h) / 2.0
        return QRect(int(x), int(y), int(w) + 1, int(h) + 1)

    @staticmethod
    def _disegna_simbolo_segnalibro(painter, r: QRect, chiave=None):
        x, y, w, h = float(r.x()), float(r.y()), float(r.width() - 1), float(r.height() - 1)
        forma = QPainterPath()
        forma.moveTo(x, y)
        forma.lineTo(x + w, y)
        forma.lineTo(x + w, y + h)
        forma.lineTo(x + w / 2.0, y + h * 0.72)
        forma.lineTo(x, y + h)
        forma.closeSubpath()
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        if isinstance(chiave, QColor):
            base = QColor(chiave)
        else:
            base = QColor(Config.COLORI_SEGNALIBRO.get(
                chiave or Config.COLORE_SEGNALIBRO_PREDEFINITO,
                Config.COLORI_SEGNALIBRO[Config.COLORE_SEGNALIBRO_PREDEFINITO])["colore"])
        painter.setPen(QPen(base.darker(190), 1.0))
        painter.setBrush(QBrush(base))
        painter.drawPath(forma)
        painter.restore()

    # --- Freccia indicatrice nel margine sinistro ------------------------
    def mostra_freccia(self, f: Frammento):
        """Mostra per qualche secondo una freccia nel margine sinistro della
        pagina, all'altezza della porzione indicata"""
        self._frammento_freccia = f
        self._timer_freccia.start(Config.DURATA_FRECCIA_MS)
        self.update()

    def mostra_freccia_rect(self, indice: int, rect_pdf):
        """Come mostra_freccia, ma per una posizione qualunque (pagina, rettangolo in
        punti PDF): usata dai segnalibri gia' presenti nel PDF"""
        self._freccia_rect = (indice, rect_pdf)
        self._timer_freccia.start(Config.DURATA_FRECCIA_MS)
        self.update()

    def _nascondi_freccia(self):
        self._frammento_freccia = None
        self._freccia_rect = None
        self.update()

    def _poligono_freccia(self, f: Frammento) -> Optional[QPolygonF]:
        if f is None:
            return None
        return self._poligono_freccia_da(f.pagina, f.rect_pdf)

    def _poligono_freccia_da(self, indice: int, rect_pdf) -> Optional[QPolygonF]:
        """Freccia nel margine sinistro all'altezza del rettangolo (punti PDF) indicato"""
        if indice >= len(self.pagine):
            return None
        pagina = self.pagine[indice]
        s = self.scala
        ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(indice)
        sinistra = rect_pdf.x0 * s          # px dal bordo sinistro della pagina
        altezza = (rect_pdf.y1 - rect_pdf.y0) * s
        y = oy + rect_pdf.y0 * s + min(altezza / 2, 11)
        punta = max(6.0, min(sinistra - 3, 36.0))
        lung = max(8.0, min(26.0, punta - 1))
        testa = lung * 0.5
        mezza = 7.0
        x0 = ox + punta - lung
        xp = ox + punta
        return QPolygonF([
            QPointF(x0, y - mezza * 0.4), QPointF(xp - testa, y - mezza * 0.4),
            QPointF(xp - testa, y - mezza), QPointF(xp, y),
            QPointF(xp - testa, y + mezza), QPointF(xp - testa, y + mezza * 0.4),
            QPointF(x0, y + mezza * 0.4),
        ])

    def _poligoni_frecce_guida(self, indice: int, rect_pdf) -> list:
        """Due frecce affacciate al rigo: una a sinistra (punta a destra) e una a destra
        (punta a sinistra), entrambe a pochi millimetri dal testo, alla stessa distanza"""
        if indice >= len(self.pagine):
            return []
        pagina = self.pagine[indice]
        s = self.scala
        ox, oy = self.offset_x_pagina(pagina), self.offset_y_pagina(indice)
        larghezza = self._dim[indice][0]
        gap = Config.GUIDA_DISTANZA_FRECCIA_MM * 72.0 / 25.4 * s
        y = oy + (rect_pdf.y0 + rect_pdf.y1) / 2 * s
        mezza = 7.0
        risultato = []
        for direzione in (1, -1):
            if direzione == 1:
                xp = ox + rect_pdf.x0 * s - gap
                xp = max(xp, ox + 8.0)
                lung = max(8.0, min(26.0, xp - ox))
            else:
                xp = ox + rect_pdf.x1 * s + gap
                xp = min(xp, ox + larghezza - 8.0)
                lung = max(8.0, min(26.0, ox + larghezza - xp))
            testa = lung * 0.5
            coda = xp - direzione * lung
            collo = xp - direzione * testa
            risultato.append(QPolygonF([
                QPointF(coda, y - mezza * 0.4), QPointF(collo, y - mezza * 0.4),
                QPointF(collo, y - mezza), QPointF(xp, y),
                QPointF(collo, y + mezza), QPointF(collo, y + mezza * 0.4),
                QPointF(coda, y + mezza * 0.4),
            ]))
        return risultato

    def _righe_flusso(self, indice: int, origine: QPoint, locale: QPoint):
        r_ = self._righe_flusso_calc(indice, origine, locale, self._flusso_att)
        self._flusso_att = r_ is not None
        return r_

    def _righe_flusso_calc(self, indice: int, origine: QPoint, locale: QPoint, sticky: bool):
        """Se il mouse e' arrivato alla fine della riga di partenza ed e' sceso sotto di
        essa: elenco di (x0, y0, x1, y1) in punti PDF, una per riga, dall'alto in basso.
        La prima e' la riga di partenza (dal punto di partenza in poi), le altre sono le
        righe sotto, della stessa colonna, per intero fino a quella del mouse.
        None = nessun flusso (selezione rettangolare normale)."""
        if not Config.SELEZIONE_A_FLUSSO_FINE_RIGA or self.scala <= 0:
            return None
        parole = self._parole_per_copia(indice)
        if not parole:
            return None
        sc = self.scala
        ax, ay = origine.x() / sc, origine.y() / sc
        bx, by = locale.x() / sc, locale.y() / sc
        k0, dmin = None, None
        for k, w in enumerate(parole):
            if w[1] - 1.0 <= ay <= w[3] + 1.0:
                d = 0.0 if w[0] <= ax <= w[2] else min(abs(ax - w[0]), abs(ax - w[2]))
                if dmin is None or d < dmin:
                    k0, dmin = k, d
        if k0 is None:
            return None
        righe = {}
        for w in parole:
            righe.setdefault((w[5], w[6]), []).append(w)
        chiave0 = (parole[k0][5], parole[k0][6])
        r0 = righe[chiave0]
        lx0, ly0 = min(w[0] for w in r0), min(w[1] for w in r0)
        lx1, ly1 = max(w[2] for w in r0), max(w[3] for w in r0)
        ultima = max(r0, key=lambda w: w[2])
        # attivazione: mouse sotto la riga di partenza e arrivato (almeno) a meta' dell'ultima parola
        # (una volta attivato il flusso resta attivo: spostandosi a sinistra l'ultima riga si accorcia)
        if by <= ly1:
            return None
        blocco = [w for w in parole if w[5] == parole[k0][5]]
        banda0 = min(min(w[0] for w in blocco), lx0)
        banda1 = max(max(w[2] for w in blocco), lx1)
        sotto = []
        for chiave, ws in righe.items():
            if chiave == chiave0:
                continue
            x0, y0 = min(w[0] for w in ws), min(w[1] for w in ws)
            x1, y1 = max(w[2] for w in ws), max(w[3] for w in ws)
            cy = (y0 + y1) / 2
            if cy <= ly1 or cy > by:
                continue
            sovrapp = min(x1, banda1) - max(x0, banda0)
            if sovrapp < 0.5 * min(x1 - x0, banda1 - banda0):
                continue                       # altra colonna
            sotto.append((x0, y0, x1, y1))
        sotto.sort(key=lambda r: (r[1], r[0]))
        if sotto and bx < sotto[-1][2]:
            # il mouse e' dentro l'ultima riga: la si evidenzia solo fino al mouse
            x0l, y0l, x1l, y1l = sotto[-1]
            if bx <= x0l:
                sotto.pop()
            else:
                sotto[-1] = (x0l, y0l, bx, y1l)
        if not sotto and not sticky:
            return None
        return [(ax, ly0, lx1, ly1)] + sotto

    def _rects_flusso(self, indice: int, origine: QPoint, locale: QPoint) -> Optional[List[QRect]]:
        """Selezione col mouse "a flusso": un rettangolo (pixel, locali alla pagina) per riga"""
        righe = self._righe_flusso(indice, origine, locale)
        if not righe:
            return None
        sc = self.scala
        rects = []
        for i, (x0, y0, x1, y1) in enumerate(righe):
            if i == 0:
                rects.append(QRect(int(x0 * sc), int(y0 * sc),
                                   max(1, int((x1 + 1.0 - x0) * sc)), max(1, int((y1 - y0) * sc))))
            else:
                rects.append(QRect(int((x0 - 1.0) * sc), int(y0 * sc),
                                   max(1, int((x1 - x0 + 2.0) * sc)), max(1, int((y1 - y0) * sc))))
        return rects

    def _rect_selezione_widget(self) -> Optional[QRect]:
        if not self.selezione_corrente:
            return None
        indice = self.selezione_corrente['pagina']
        return self.selezione_corrente['rect'].translated(
            self.offset_x_pagina(self.pagine[indice]), self._tops[indice]
        )

    def _disegna_evidenziazione(self, painter, sagoma: QPainterPath, chiave_colore: str,
                                indice_pagina: int):
        """Evidenziazione "a pennarello vero": il colore si moltiplica con la pagina
        (il testo nero resta nero, non si schiarisce) e il testo sotto viene
        riscurito leggermente per risaltare meglio sullo sfondo colorato.
        Lo scurimento ridisegna la pagina dentro la sagoma come "texture" (bordi
        antialiasati) e con opacita' parziale, cosi' le lettere mantengono le
        loro sfumature invece di diventare seghettate."""
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        painter.setCompositionMode(QPainter.CompositionMode_Multiply)
        intensita = max(0.0, min(1.0, float(Config.INTENSITA_NERO_TESTO_EVIDENZIATO)))
        if intensita > 0 and 0 <= indice_pagina < len(self.pagine):
            p = self.pagine[indice_pagina]
            pm = p.pixmap
            if pm is not None and pm.width() > 0 and pm.height() > 0:
                larghezza, altezza = self._dim[indice_pagina]
                pennello = QBrush(pm)
                trasformazione = QTransform()
                trasformazione.translate(self.offset_x_pagina(p), self._tops[indice_pagina])
                trasformazione.scale(larghezza / pm.width(), altezza / pm.height())
                pennello.setTransform(trasformazione)
                painter.setOpacity(intensita)
                painter.fillPath(sagoma, pennello)
                painter.setOpacity(1.0)
        painter.fillPath(sagoma, QBrush(info_colore(chiave_colore)["schermo"]))
        painter.restore()

    def _frammento_del_documento(self, f: Frammento) -> bool:
        """True se la porzione appartiene al PDF di questo tab. Il confronto usa il
        percorso normalizzato: lo stesso file puo' avere scritture diverse (barre,
        maiuscole) a seconda di come e' stato aperto (dialogo, Recenti, trascinamento)"""
        if f.percorso_documento is None:
            return True
        corrente = self.finestra.percorso_corrente
        if not corrente:
            return False
        chiave = self.finestra.finestra._chiave_percorso
        return chiave(f.percorso_documento) == chiave(corrente)

    def paintEvent(self, event):
        if not self.pagine:
            return
        painter = QPainter(self)
        area = event.rect()
        if getattr(self, "sfondo", None) is not None:
            painter.fillRect(area, self.sfondo)     # spazio attorno/tra le pagine (schermo intero)

        # Disegna solo le pagine che toccano l'area da ridisegnare
        # (prima venivano percorse e disegnate tutte ad ogni evento)
        prima = self.indice_pagina_a_y(area.top())
        ultima = self.indice_pagina_a_y(area.bottom())
        for i in range(prima, ultima + 1):
            p = self.pagine[i]
            larghezza, altezza = self._dim[i]
            rect_pagina = QRect(self.offset_x_pagina(p), self._tops[i], larghezza, altezza)
            if not rect_pagina.intersects(area):
                continue
            if p.pixmap is not None:
                # drawPixmap con QRect di destinazione ridimensiona al volo:
                # se il pixmap e' di una scala precedente (zoom cambiato ma
                # pagina non ancora ri-renderizzata) mostra subito
                # un'anteprima meno nitida invece di un vuoto; verra'
                # sostituita appena la pagina viene ri-renderizzata.
                painter.drawPixmap(rect_pagina, p.pixmap)
            else:
                painter.fillRect(rect_pagina, self.COLORE_SEGNAPOSTO)

        for frammento in self.finestra.frammenti_raccolta:
            # La raccolta e' cumulativa tra PDF diversi, ma le evidenziazioni
            # vanno mostrate solo quando il frammento appartiene al PDF
            # attualmente aperto.
            if not self._frammento_del_documento(frammento):
                continue
            if frammento.segnalibro or frammento.sottolineatura or frammento.collegamento:
                continue
            for chiave_colore, sagoma in self.parti_per_colore(frammento).items():
                if not sagoma.boundingRect().intersects(QRectF(area)):
                    continue
                self._disegna_evidenziazione(painter, sagoma, chiave_colore, frammento.pagina)

        for frammento in self.finestra.frammenti_raccolta:
            if not frammento.segnalibro:
                continue
            if not self._frammento_del_documento(frammento):
                continue
            rs = self.rect_simbolo_segnalibro(frammento)
            if rs is not None and rs.intersects(area.adjusted(-4, -4, 4, 4)):
                self._disegna_simbolo_segnalibro(painter, rs, frammento.segn_colore)

        for frammento in self.finestra.frammenti_raccolta:
            if (frammento.sottolineatura and frammento.tratto and len(frammento.tratto) >= 2
                    and self._frammento_del_documento(frammento)):
                if frammento.forma:
                    self._disegna_forma(painter, frammento.pagina, frammento.forma, frammento.tratto,
                                        colore_sottolineatura_qt(frammento.colore_sott))
                    continue
                (ux0, uy), (ux1, uy1) = frammento.tratto[0], frammento.tratto[1]
                self._disegna_sottolineatura(painter, frammento.pagina, ux0, ux1, uy,
                                             colore_sottolineatura_qt(frammento.colore_sott), uy1,
                                             frammento.freccia)
        f_ev = self._freccia_evid
        if f_ev is not None:
            if (any(x is f_ev for x in self.finestra.frammenti_raccolta)
                    and f_ev.pagina < len(self.pagine) and f_ev.tratto and len(f_ev.tratto) >= 2):
                painter.save()
                painter.setRenderHint(QPainter.Antialiasing, True)
                col_ev = colore_sottolineatura_qt(f_ev.colore_sott)
                painter.setPen(QPen(col_ev, 1.6))
                painter.setBrush(QBrush(QColor(255, 255, 255, 230)))
                if f_ev.forma in ("rett", "cerchio", "multi"):
                    ox = self.offset_x_pagina(self.pagine[f_ev.pagina])
                    oy = self.offset_y_pagina(f_ev.pagina)
                    maniglie = [(ox + x * self.scala, oy + y * self.scala)
                                for x, y in f_ev.tratto]
                else:
                    maniglie = self._punti_widget_freccia(f_ev)
                for pt in maniglie:
                    painter.drawEllipse(QPointF(*pt), 4.5, 4.5)
                painter.restore()
            else:
                self._freccia_evid = None
        for frammento in self.finestra.frammenti_raccolta:
            if (frammento.collegamento and frammento.pagina < len(self.pagine)
                    and self._frammento_del_documento(frammento)):
                self._disegna_collegamento(painter, frammento)
        att_l = self.finestra.finestra.collegamento_in_attesa
        if att_l is not None and att_l['pagina'] < len(self.pagine):
            lw = self.finestra.finestra
            if lw._chiave_percorso(att_l['id']) == lw._chiave_percorso(
                    self.finestra.percorso_originale or self.finestra.percorso_corrente or ""):
                self._disegna_collegamento_rects(painter, att_l['pagina'], att_l['rects'])
        if self._sott is not None:
            s_ = self._sott
            col_s = colore_sottolineatura_qt(self.finestra.finestra.sottolinea_colore)
            if s_.get('forma'):
                self._disegna_forma(painter, s_['pagina'], s_['forma'],
                                    [(s_['x0'], s_['y']), (s_['x1'], s_['y1'])], col_s)
            else:
                self._disegna_sottolineatura(
                    painter, s_['pagina'], s_['x0'], s_['x1'], s_['y'], col_s, s_['y1'],
                    bool(s_.get('freccia')))
        if self._multi is not None:
            m_ = self._multi
            pts_m = list(m_['punti']) + ([m_['corr']] if m_['corr'] else [])
            self._disegna_forma(painter, m_['pagina'], 'multi', pts_m,
                                colore_sottolineatura_qt(self.finestra.finestra.sottolinea_colore))

        flash = self._copia_flash
        if flash is not None and flash['pagina'] < len(self.pagine):
            sc_f = self.scala
            ox_f = self.offset_x_pagina(self.pagine[flash['pagina']])
            oy_f = self.offset_y_pagina(flash['pagina'])
            painter.save()
            painter.setPen(Qt.NoPen)
            painter.setBrush(QColor(30, 120, 255, 90))
            for r in flash['rects']:
                painter.drawRoundedRect(QRectF(ox_f + r.x0 * sc_f - 1, oy_f + r.y0 * sc_f - 1,
                                               (r.x1 - r.x0) * sc_f + 2, (r.y1 - r.y0) * sc_f + 2),
                                        2, 2)
            painter.restore()

        ev_ricerca = self.finestra.evidenziazioni_ricerca()
        if ev_ricerca:
            attivo = self.finestra.finestra.risultato_attivo
            sc = self.scala
            painter.save()
            painter.setCompositionMode(QPainter.CompositionMode_Multiply)
            for i in range(prima, ultima + 1):
                ox, oy = self.offset_x_pagina(self.pagine[i]), self._tops[i]
                for ris in ev_ricerca.get(i, ()):
                    colore = (Config.COLORE_RICERCA_ATTIVA if ris is attivo
                              else Config.COLORE_RICERCA)
                    for rc in ris['rects']:
                        painter.fillRect(QRectF(rc.x0 * sc + ox, rc.y0 * sc + oy,
                                                (rc.x1 - rc.x0) * sc, (rc.y1 - rc.y0) * sc),
                                         colore)
            painter.restore()

        # Frase che si sta leggendo ad alta voce
        lettura = getattr(self.finestra.finestra, "lettura_vocale", None)
        frase_l = None
        if lettura is not None and lettura.parti_evidenziate(self.finestra) is not None:
            frase_l = lettura.frase_corrente()
        if frase_l is not None:
            sc = self.scala
            unite = frase_l.parti_unite()
            painter.save()
            painter.setRenderHint(QPainter.Antialiasing, True)
            painter.setPen(Qt.NoPen)
            for i in range(prima, ultima + 1):
                rects_l = unite.get(i)
                if not rects_l:
                    continue
                ox, oy = self.offset_x_pagina(self.pagine[i]), self._tops[i]
                for rc in rects_l:
                    rr = QRectF(rc.x0 * sc + ox - 2, rc.y0 * sc + oy - 1,
                                (rc.x1 - rc.x0) * sc + 4, (rc.y1 - rc.y0) * sc + 2)
                    painter.setBrush(Config.COLORE_LETTURA)
                    painter.drawRoundedRect(rr, 3, 3)
                    painter.fillRect(QRectF(rr.left(), rr.bottom() - 1.5, rr.width(), 2),
                                     Config.COLORE_LETTURA_LINEA)
            painter.restore()

        if self._guida is not None and self._guida[0] < len(self.pagine):
            gi = self._guida[0]
            rg = self._rect_widget_guida(self._guida)
            painter.save()
            if Config.GUIDA_OSCURA_ALPHA > 0:
                pagina_rect = QRect(self.offset_x_pagina(self.pagine[gi]), self._tops[gi],
                                    self._dim[gi][0], self._dim[gi][1])
                fuori = QPainterPath()
                fuori.addRect(QRectF(pagina_rect))
                dentro = QPainterPath()
                dentro.addRect(QRectF(rg))
                painter.fillPath(fuori.subtracted(dentro), QColor(0, 0, 0, Config.GUIDA_OSCURA_ALPHA))
            modo = self.finestra.finestra.guida_modo
            if modo in ("fascia", "entrambe"):
                painter.setCompositionMode(QPainter.CompositionMode_Multiply)
                painter.fillRect(rg, Config.GUIDA_COLORE)
                painter.setCompositionMode(QPainter.CompositionMode_SourceOver)
            if modo in ("freccia", "entrambe"):
                painter.setRenderHint(QPainter.Antialiasing, True)
                painter.setPen(QPen(QColor(90, 0, 0), 1.2))
                painter.setBrush(QBrush(Config.COLORE_FRECCIA))
                for poligono_g in self._poligoni_frecce_guida(gi, self._guida[1]):
                    painter.drawPolygon(poligono_g)
            painter.restore()

        dati_in_corso = self._dati_tratto_in_corso()
        if dati_in_corso is not None:
            chiave_in_corso = self.finestra.colore_evidenziazione
            if colore_bicolore(chiave_in_corso):
                alto, basso = self._path_tratto_meta(*dati_in_corso)
                sfx = "_par" if dati_in_corso[2] else ""
                self._disegna_evidenziazione(painter, alto, chiave_in_corso + "#alto" + sfx, self._tratto_pagina)
                self._disegna_evidenziazione(painter, basso, chiave_in_corso + "#basso" + sfx, self._tratto_pagina)
            else:
                self._disegna_evidenziazione(
                    painter, self._path_tratto(*dati_in_corso), chiave_in_corso, self._tratto_pagina)

        if self._tratto_flusso and self._tratto_pagina < len(self.pagine):
            chiave_f = self.finestra.colore_evidenziazione
            ox_f = self.offset_x_pagina(self.pagine[self._tratto_pagina])
            oy_f = self.offset_y_pagina(self._tratto_pagina)
            for a_f, b_f in self._tratto_flusso:
                pf = [QPointF(a_f.x() + ox_f, a_f.y() + oy_f), QPointF(b_f.x() + ox_f, b_f.y() + oy_f)]
                sp_f = Config.SPESSORE_EVIDENZIATORE_PT * self.scala
                if colore_bicolore(chiave_f):
                    alto_f, basso_f = self._path_tratto_meta(pf, sp_f, False)
                    self._disegna_evidenziazione(painter, alto_f, chiave_f + "#alto", self._tratto_pagina)
                    self._disegna_evidenziazione(painter, basso_f, chiave_f + "#basso", self._tratto_pagina)
                else:
                    self._disegna_evidenziazione(painter, self._path_tratto(pf, sp_f, False),
                                                 chiave_f, self._tratto_pagina)

        rect_sel = self._rect_selezione_widget()
        if rect_sel:
            rects_sel = self.selezione_corrente.get('rects')
            if rects_sel:
                dx_s = rect_sel.x() - self.selezione_corrente['rect'].x()
                dy_s = rect_sel.y() - self.selezione_corrente['rect'].y()
                for rc_s in rects_sel:
                    painter.fillRect(rc_s.translated(dx_s, dy_s), Config.COLORE_SELEZIONE_CORRENTE)
            else:
                painter.fillRect(rect_sel, Config.COLORE_SELEZIONE_CORRENTE)

        if self._editor_testo is not None:
            painter.save()
            painter.setPen(QPen(QColor(30, 110, 220), 1, Qt.DashLine))
            painter.setBrush(Qt.NoBrush)
            painter.drawRect(self._editor_testo.geometry().adjusted(-2, -2, 1, 1))
            # maniglie di ridimensionamento: angoli e punti medi dei lati
            g = self._editor_testo.geometry().adjusted(-2, -2, 2, 2)
            cx, cy = g.center().x(), g.center().y()
            painter.setPen(QPen(QColor(30, 110, 220), 1))
            painter.setBrush(QColor(255, 255, 255))
            for px_, py_ in ((g.left(), g.top()), (cx, g.top()), (g.right(), g.top()),
                             (g.left(), cy), (g.right(), cy),
                             (g.left(), g.bottom()), (cx, g.bottom()), (g.right(), g.bottom())):
                painter.drawRect(px_ - 3, py_ - 3, 6, 6)
            painter.restore()

        # Omissis: rettangoli bianchi con la scritta «... OMISSIS ...» (solo a video: si applicano
        # nella copia «con omissis»)
        om_tutti = getattr(self.finestra, "omissis", None)
        d_om = self._omissis_drag
        if om_tutti or (d_om is not None and d_om['mosso']):
            sc_o = self.scala
            painter.save()
            for i_o, lista_o in (om_tutti or {}).items():
                if i_o >= len(self.pagine):
                    continue
                ox_o, oy_o = self.offset_x_pagina(self.pagine[i_o]), self.offset_y_pagina(i_o)
                for r_o in lista_o:
                    rc_o = QRectF(ox_o + r_o.x0 * sc_o, oy_o + r_o.y0 * sc_o,
                                  r_o.width * sc_o, r_o.height * sc_o)
                    painter.fillRect(rc_o, QColor(255, 255, 255))
                    painter.setPen(QPen(QColor(170, 170, 170), 1))       # bordo solo a video
                    painter.drawRect(rc_o)
                    dim_o = dimensione_omissis(r_o.width, r_o.height)
                    if dim_o > 0:
                        f_o = QFont("Times New Roman")
                        f_o.setStyleHint(QFont.Serif)
                        f_o.setPixelSize(max(2, int(round(dim_o * sc_o))))
                        painter.setFont(f_o)
                        painter.setPen(QColor(0, 0, 0))
                        painter.drawText(rc_o, int(Qt.AlignCenter), TESTO_OMISSIS)
            if d_om is not None and d_om['mosso']:
                rc_d = QRect(d_om['p0'], d_om['p1']).normalized()
                painter.fillRect(rc_d, QColor(255, 255, 255, 215))
                painter.setPen(QPen(QColor(230, 40, 40), 1.2, Qt.DashLine))
                painter.drawRect(rc_d)
            painter.restore()

        d = self._testo_drag
        if d is not None and d['mosso'] and d['indice'] < len(self.pagine):
            sc = self.scala
            pg = self.pagine[d['indice']]
            ox, oy = self.offset_x_pagina(pg), self.offset_y_pagina(d['indice'])
            r = d['rect']
            rc = QRectF((r.x0 + d['dx']) * sc + ox, (r.y0 + d['dy']) * sc + oy,
                        (r.x1 - r.x0) * sc, (r.y1 - r.y0) * sc)
            painter.save()
            painter.setRenderHint(QPainter.Antialiasing, True)
            _sf_d = _sfondo_rgb(d.get('stile', ''))
            painter.fillRect(rc, QColor(int(_sf_d[0] * 255), int(_sf_d[1] * 255), int(_sf_d[2] * 255))
                             if _sf_d else QColor(255, 255, 255, 200))
            painter.setPen(QPen(QColor(30, 110, 220), 1.2, Qt.DashLine))
            painter.drawRect(rc)
            _co_d = _cornice_rgb(d.get('stile', ''))
            if _co_d:
                painter.setPen(QPen(QColor(int(_co_d[0] * 255), int(_co_d[1] * 255), int(_co_d[2] * 255)), 1.0))
                painter.drawRect(rc)
            rgb = TESTO_COLORI.get(d['colore'], TESTO_COLORI["nero"])[0]
            painter.setPen(QColor(int(rgb[0] * 255), int(rgb[1] * 255), int(rgb[2] * 255)))
            font = painter.font()
            font.setPixelSize(max(4, int(d['size'] * sc)))
            font.setBold('b' in d.get('stile', ''))
            font.setItalic('i' in d.get('stile', ''))
            font.setUnderline('u' in d.get('stile', ''))
            painter.setFont(font)
            painter.drawText(rc.adjusted(3 * sc, 0, 0, 0),
                             int(Qt.TextWordWrap | Qt.AlignLeft | Qt.AlignTop), d['testo'])
            painter.restore()
            guide = d.get('guide')
            if guide and guide['dest'] < len(self.pagine):
                gx0 = self.offset_x_pagina(self.pagine[guide['dest']])
                gy0 = self.offset_y_pagina(guide['dest'])
                painter.save()
                penna_g = QPen(Config.GUIDE_TESTO_COLORE, 1.0, Qt.DashLine)
                penna_g.setCosmetic(True)
                painter.setPen(penna_g)
                for x_g, ya, yb in guide['v']:
                    painter.drawLine(QPointF(gx0 + x_g * sc, gy0 + ya * sc), QPointF(gx0 + x_g * sc, gy0 + yb * sc))
                for y_g, xa, xb in guide['h']:
                    painter.drawLine(QPointF(gx0 + xa * sc, gy0 + y_g * sc), QPointF(gx0 + xb * sc, gy0 + y_g * sc))
                painter.restore()

        f_freccia = self._frammento_freccia
        if f_freccia is not None:
            if not any(x is f_freccia for x in self.finestra.frammenti_raccolta):
                self._frammento_freccia = None      # nel frattempo eliminata
            else:
                poligono = self._poligono_freccia(f_freccia)
                if poligono is not None:
                    painter.setRenderHint(QPainter.Antialiasing, True)
                    painter.setPen(QPen(QColor(90, 0, 0), 1.2))
                    painter.setBrush(QBrush(Config.COLORE_FRECCIA))
                    painter.drawPolygon(poligono)
                    painter.setRenderHint(QPainter.Antialiasing, False)
        if self._freccia_rect is not None:
            poligono = self._poligono_freccia_da(*self._freccia_rect)
            if poligono is not None:
                painter.setRenderHint(QPainter.Antialiasing, True)
                painter.setPen(QPen(QColor(90, 0, 0), 1.2))
                painter.setBrush(QBrush(Config.COLORE_FRECCIA))
                painter.drawPolygon(poligono)
                painter.setRenderHint(QPainter.Antialiasing, False)

    # --- Collegamenti (link) presenti nel PDF -----------------------------
    def _link_della_pagina(self, indice: int) -> list:
        """Collegamenti della pagina (letti una sola volta e tenuti in memoria)"""
        if indice not in self._link_cache:
            elenco = []
            try:
                doc = self.finestra.documento
                if doc is not None:
                    elenco = [l for l in doc[indice].get_links() if l.get("from") is not None]
            except Exception:
                elenco = []
            self._link_cache[indice] = elenco
        return self._link_cache[indice]

    def _collegamento_in_posizione(self, punto_widget: QPoint):
        """La porzione-collegamento (tra documenti) sotto il punto, o None"""
        trovato = self.trova_pagina_e_punto_locale(punto_widget)
        if not trovato or self.scala <= 0:
            return None
        indice, locale = trovato
        x, y = locale.x() / self.scala, locale.y() / self.scala
        for f in reversed(self.finestra.frammenti_raccolta):
            if f.collegamento and f.pagina == indice and self._frammento_del_documento(f):
                for r in f.rettangoli():
                    if r.x0 <= x <= r.x1 and r.y0 <= y <= r.y1:
                        return f
        return None

    def _disegna_collegamento(self, painter, f: Frammento):
        self._disegna_collegamento_rects(painter, f.pagina, f.rettangoli())

    def _disegna_collegamento_rects(self, painter, indice: int, rects: list):
        pagina = self.pagine[indice]
        ox, oy, sc = self.offset_x_pagina(pagina), self.offset_y_pagina(indice), self.scala
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        for r in rects:
            rc = QRectF(ox + r.x0 * sc, oy + r.y0 * sc, (r.x1 - r.x0) * sc, (r.y1 - r.y0) * sc)
            painter.setCompositionMode(QPainter.CompositionMode_Multiply)
            painter.fillRect(rc, Config.COLORE_COLLEGAMENTO_SFONDO)
            painter.setCompositionMode(QPainter.CompositionMode_SourceOver)
            painter.setPen(QPen(Config.COLORE_COLLEGAMENTO, max(1.0, 0.9 * sc)))
            painter.drawLine(QPointF(rc.left(), rc.bottom() - 0.5), QPointF(rc.right(), rc.bottom() - 0.5))
        painter.restore()

    def evidenzia_temporaneo(self, indice: int, rects: list, durata_ms: int):
        """Fa lampeggiare per un attimo le parti indicate (rettangoli in punti PDF)"""
        t = time.monotonic()
        self._copia_flash = {'pagina': indice, 'rects': list(rects), 't': t}
        self.update()
        QTimer.singleShot(durata_ms, lambda: self._togli_flash_copia(t))

    def _link_su_punto(self, punto_widget: QPoint):
        """Il collegamento che si trova sotto il punto (o None)"""
        f_app = self._collegamento_in_posizione(punto_widget)
        if f_app is not None:
            return {"kind": "collegamento_app", "frammento": f_app}
        trovato = self.trova_pagina_e_punto_locale(punto_widget)
        if not trovato or self.scala <= 0:
            return None
        indice, locale = trovato
        x, y = locale.x() / self.scala, locale.y() / self.scala
        for l in self._link_della_pagina(indice):
            r = l["from"]
            if r.x0 <= x <= r.x1 and r.y0 <= y <= r.y1:
                return l
        if not self.finestra.btn_testo.isChecked():
            for c in self._campi_della_pagina(indice):
                r = c["rect"]
                if r.x0 <= x <= r.x1 and r.y0 <= y <= r.y1:
                    return {"kind": "campo_modulo", "indice": indice, "x": x, "y": y}
            for r in self._righe_modulo(indice):
                if r.x0 <= x <= r.x1 and r.y0 - 14 <= y <= r.y1 + 3:
                    return {"kind": "riga_modulo", "indice": indice, "x": x, "y": y,
                            "y_riga": r.y1}
        return None

    def _righe_modulo(self, indice: int) -> list:
        """Righe da riempire a mano di un modulo senza campo (sequenze di _ _ _ o
        linee sottili), come rettangoli alti 0 in punti PDF; solo se il PDF e' un modulo"""
        chiave = ("righe", indice)
        if chiave in self._campi_cache:
            return self._campi_cache[chiave]
        righe = []
        try:
            doc = self.finestra.documento
            if doc is not None and doc.is_form_pdf:
                pagina = doc[indice]
                campi = [fitz.Rect(w.rect) for w in pagina.widgets()]

                def libera(r):
                    return not any(r.intersects(c) and (r & c).get_area() > 0.3 * r.get_area()
                                   for c in campi) if r.get_area() > 0 else not any(
                        c.x0 <= r.x0 <= c.x1 and c.y0 - 2 <= r.y1 <= c.y1 + 2 for c in campi)

                gruppi = {}
                for w in pagina.get_text("words"):
                    t = w[4]
                    if t and set(t) <= set("_.…") and (set(t) == {"_"} or len(t) >= 3):
                        k = (w[5], w[6])
                        g = gruppi.setdefault(k, [w[0], w[1], w[2], w[3]])
                        g[0], g[1] = min(g[0], w[0]), min(g[1], w[1])
                        g[2], g[3] = max(g[2], w[2]), max(g[3], w[3])
                for x0, y0, x1, y1 in gruppi.values():
                    r = fitz.Rect(x0, y1 - 2, x1, y1 - 2)
                    if x1 - x0 >= 30 and libera(r):
                        righe.append(r)
                for d in pagina.get_drawings():
                    r = d["rect"]
                    if r.height <= 1.5 and r.width >= 40:
                        rr = fitz.Rect(r.x0, r.y1, r.x1, r.y1)
                        if libera(rr):
                            righe.append(rr)
        except Exception:
            righe = []
        self._campi_cache[chiave] = righe
        return righe

    def _campi_della_pagina(self, indice: int) -> list:
        """Campi compilabili del modulo PDF nella pagina (letti una sola volta)"""
        if indice not in self._campi_cache:
            elenco = []
            try:
                doc = self.finestra.documento
                if doc is not None and doc.is_form_pdf:
                    tipi = (fitz.PDF_WIDGET_TYPE_TEXT, fitz.PDF_WIDGET_TYPE_CHECKBOX,
                            fitz.PDF_WIDGET_TYPE_RADIOBUTTON, fitz.PDF_WIDGET_TYPE_COMBOBOX,
                            fitz.PDF_WIDGET_TYPE_LISTBOX)
                    pagina = doc[indice]
                    for w in pagina.widgets():
                        if w.field_type in tipi:
                            elenco.append({"rect": fitz.Rect(w.rect), "tipo": w.field_type})
            except Exception:
                elenco = []
            self._campi_cache[indice] = elenco
        return self._campi_cache[indice]

    def _disegna_sottolineatura(self, painter, indice, x0, x1, y, colore, y1=None, freccia=False):
        if indice >= len(self.pagine):
            return
        sc = self.scala
        ox, oy = self.offset_x_pagina(self.pagine[indice]), self.offset_y_pagina(indice)
        yf = y if y1 is None else y1
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        penna = QPen(colore, max(1.0, Config.SPESSORE_SOTTOLINEATURA_PT * sc))
        penna.setCapStyle(Qt.FlatCap)
        painter.setPen(penna)
        geo = geometria_freccia(x0, y, x1, yf, Config.SPESSORE_SOTTOLINEATURA_PT) if freccia else None
        if geo is not None:
            (bx, by), triangolo = geo
            painter.drawLine(QPointF(ox + x0 * sc, oy + y * sc), QPointF(ox + bx * sc, oy + by * sc))
            painter.setPen(Qt.NoPen)
            painter.setBrush(QBrush(colore))
            painter.drawPolygon(QPolygonF([QPointF(ox + px * sc, oy + py * sc) for px, py in triangolo]))
        else:
            painter.drawLine(QPointF(ox + x0 * sc, oy + y * sc), QPointF(ox + x1 * sc, oy + yf * sc))
        painter.restore()

    def sottolineatura_contiene(self, f, pos: QPoint) -> bool:
        """True se il punto (coordinate widget) e' vicino alla sottolineatura o al contorno della forma"""
        if f.pagina >= len(self.pagine) or not f.tratto or len(f.tratto) < 2:
            return False
        sc = self.scala
        ox, oy = self.offset_x_pagina(self.pagine[f.pagina]), self.offset_y_pagina(f.pagina)

        def P(x, y):
            return (ox + x * sc, oy + y * sc)

        if f.forma in ("rett", "cerchio"):
            (xa, ya), (xb, yb) = f.tratto[0], f.tratto[1]
            x0, x1, y0, y1 = min(xa, xb), max(xa, xb), min(ya, yb), max(ya, yb)
            if f.forma == "rett":
                punti = [P(x0, y0), P(x1, y0), P(x1, y1), P(x0, y1), P(x0, y0)]
            else:
                cx, cy, rx, ry = (x0 + x1) / 2, (y0 + y1) / 2, (x1 - x0) / 2, (y1 - y0) / 2
                punti = [P(cx + rx * math.cos(t * math.pi / 24), cy + ry * math.sin(t * math.pi / 24))
                         for t in range(49)]
        elif f.forma == "multi":
            punti = [P(x, y) for x, y in f.tratto]
        else:
            punti = [P(x, y) for x, y in f.tratto[:2]]
        return _distanza_da_polilinea(pos.x(), pos.y(), punti) <= max(6.0, Config.SPESSORE_SOTTOLINEATURA_PT * sc)

    def _disegna_forma(self, painter, indice, forma, punti, colore):
        """Rettangolo, ellisse o freccia a piu' segmenti (punti in coordinate PDF)"""
        if indice >= len(self.pagine) or len(punti) < 2:
            return
        sc = self.scala
        ox, oy = self.offset_x_pagina(self.pagine[indice]), self.offset_y_pagina(indice)
        spess = Config.SPESSORE_SOTTOLINEATURA_PT
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        penna = QPen(colore, max(1.0, spess * sc))
        penna.setJoinStyle(Qt.MiterJoin if forma == 'rett' else Qt.RoundJoin)
        penna.setCapStyle(Qt.FlatCap)
        painter.setPen(penna)
        painter.setBrush(Qt.NoBrush)
        if forma in ('rett', 'cerchio'):
            (xa, ya), (xb, yb) = punti[0], punti[1]
            r = QRectF(ox + min(xa, xb) * sc, oy + min(ya, yb) * sc, abs(xb - xa) * sc, abs(yb - ya) * sc)
            if forma == 'rett':
                painter.drawRect(r)
            else:
                painter.drawEllipse(r)
        else:
            geo = geometria_freccia(punti[-2][0], punti[-2][1], punti[-1][0], punti[-1][1], spess)
            linea = list(punti[:-1]) + ([geo[0]] if geo else [punti[-1]])
            painter.drawPolyline(QPolygonF([QPointF(ox + x * sc, oy + y * sc) for x, y in linea]))
            if geo:
                painter.setPen(Qt.NoPen)
                painter.setBrush(QBrush(colore))
                painter.drawPolygon(QPolygonF([QPointF(ox + x * sc, oy + y * sc) for x, y in geo[1]]))
        painter.restore()

    def _muovi_multi(self, event):
        m = self._multi
        if m['pagina'] >= len(self.pagine):
            return
        pagina = self.pagine[m['pagina']]
        larg, alt = self.dimensioni_logiche(pagina)
        x = min(max(event.pos().x() - self.offset_x_pagina(pagina), 0), larg) / self.scala
        y = min(max(event.pos().y() - self.offset_y_pagina(m['pagina']), 0), alt) / self.scala
        if (event.modifiers() & Qt.ShiftModifier) and m['punti']:
            px, py = m['punti'][-1]          # Maiusc: direzioni a multipli di 45 gradi
            dx, dy = x - px, y - py
            ang = round(math.atan2(dy, dx) / (math.pi / 4)) * (math.pi / 4)
            d = math.hypot(dx, dy)
            x, y = px + d * math.cos(ang), py + d * math.sin(ang)
        m['corr'] = (x, y)
        self.aggiorna_area_pagina(m['pagina'])

    def termina_multi(self):
        """Conclude la freccia a piu' segmenti (doppio clic, Invio o tasto destro)"""
        m = self._multi
        self._multi = None
        if m is not None:
            punti = []
            for p in m['punti']:
                if not punti or math.hypot(p[0] - punti[-1][0], p[1] - punti[-1][1]) * self.scala >= 4:
                    punti.append(p)
            if len(punti) >= 2:
                self.finestra.aggiungi_sottolineatura(
                    m['pagina'], punti[0][0], punti[0][1], punti[-1][0], punti[-1][1],
                    forma='multi', punti=punti)
        self.update()

    def annulla_multi(self):
        self._multi = None
        self.update()

    def mouseDoubleClickEvent(self, event):
        if self._multi is not None and event.button() == Qt.LeftButton:
            self.termina_multi()
            return
        super().mouseDoubleClickEvent(event)

    def _cursore_base(self):
        if self.finestra.btn_testo.isChecked():
            return Qt.IBeamCursor
        if self.finestra.omissis_attivo():
            return Qt.CrossCursor
        return Qt.CrossCursor if self.finestra.btn_evidenziatore.isChecked() else Qt.ArrowCursor

    def _punti_widget_freccia(self, f):
        """Origine e punta di una freccia in coordinate del widget"""
        sc = self.scala
        ox, oy = self.offset_x_pagina(self.pagine[f.pagina]), self.offset_y_pagina(f.pagina)
        (x0, y0), (x1, y1) = f.tratto[0], f.tratto[1]
        return (ox + x0 * sc, oy + y0 * sc), (ox + x1 * sc, oy + y1 * sc)

    def _freccia_hit(self, pos: QPoint):
        """(frammento, parte) della freccia fissata sotto il punto: 'fine' = punta,
        'inizio' = origine, 'corpo' = tratto centrale. None se non ce n'e'."""
        r = self.RAGGIO_PRESA_FRECCIA
        for f in reversed(self.finestra.frammenti_raccolta):
            if not (f.freccia and f.forma is None and f.sottolineatura and f.tratto and len(f.tratto) >= 2):
                continue
            if f.pagina >= len(self.pagine) or not self._frammento_del_documento(f):
                continue
            (ax, ay), (bx, by) = self._punti_widget_freccia(f)
            if math.hypot(pos.x() - bx, pos.y() - by) <= r:
                return f, 'fine'
            r_o = min(r, math.hypot(bx - ax, by - ay) / 3.0)
            if math.hypot(pos.x() - ax, pos.y() - ay) <= r_o:
                return f, 'inizio'
            if self.sottolineatura_contiene(f, pos):
                return f, 'corpo'
        return None

    @staticmethod
    def _cursore_freccia(parte):
        return Qt.SizeAllCursor if parte == 'corpo' else Qt.SizeBDiagCursor

    def _muovi_freccia(self, pos: QPoint):
        d = self._freccia_drag
        f = d['f']
        delta = pos - d['start']
        if not d['mosso'] and delta.manhattanLength() < 3:
            return
        sc = self.scala
        dx, dy = delta.x() / sc, delta.y() / sc
        pr = self.finestra.documento[f.pagina].rect
        W, H = pr.width, pr.height
        (x0, y0), (x1, y1) = d['orig']
        def lim(v, m):
            return min(max(v, 0.0), m)
        parte = d['parte']
        if parte == 'corpo':
            dx = min(max(dx, -min(x0, x1)), W - max(x0, x1))
            dy = min(max(dy, -min(y0, y1)), H - max(y0, y1))
            nx0, ny0, nx1, ny1 = x0 + dx, y0 + dy, x1 + dx, y1 + dy
        elif parte == 'fine':          # l'origine resta fissa: la punta si sposta (allunga/ruota)
            nx0, ny0 = x0, y0
            nx1, ny1 = lim(x1 + dx, W), lim(y1 + dy, H)
        else:                          # origine mossa, punta ferma
            nx0, ny0 = lim(x0 + dx, W), lim(y0 + dy, H)
            nx1, ny1 = x1, y1
        if parte != 'corpo' and math.hypot(nx1 - nx0, ny1 - ny0) * sc < Config.LUNGHEZZA_MINIMA_TRATTO_PX:
            return
        d['mosso'] = True
        f.tratto = [[round(nx0, 2), round(ny0, 2)], [round(nx1, 2), round(ny1, 2)]]
        f.aggiorna_bbox()
        self.aggiorna_area_pagina(f.pagina)

    def _forma_hit(self, pos: QPoint):
        """Individua una forma fissata: maniglie per ridimensionare i vertici, corpo per spostarla."""
        r = self.RAGGIO_PRESA_FRECCIA
        for f in reversed(self.finestra.frammenti_raccolta):
            if (f.forma not in ("rett", "cerchio", "multi") or not f.tratto
                    or len(f.tratto) < 2 or f.pagina >= len(self.pagine)
                    or not self._frammento_del_documento(f)):
                continue
            ox = self.offset_x_pagina(self.pagine[f.pagina])
            oy = self.offset_y_pagina(f.pagina)
            pts = [(ox + x * self.scala, oy + y * self.scala) for x, y in f.tratto]
            if f.forma in ("rett", "cerchio"):
                # Le due maniglie sono gli angoli opposti del riquadro.
                for i, pt in enumerate(pts[:2]):
                    if math.hypot(pos.x() - pt[0], pos.y() - pt[1]) <= r:
                        return f, ("vertice", i)
            else:
                for i, pt in enumerate(pts):
                    if math.hypot(pos.x() - pt[0], pos.y() - pt[1]) <= r:
                        return f, ("vertice", i)
            if self.sottolineatura_contiene(f, pos):
                return f, ("corpo", None)
        return None

    def _muovi_forma(self, pos: QPoint):
        d = self._freccia_drag
        f = d["f"]
        delta = pos - d["start"]
        if not d["mosso"] and delta.manhattanLength() < 3:
            return
        dx, dy = delta.x() / self.scala, delta.y() / self.scala
        rect = self.finestra.documento[f.pagina].rect
        W, H = rect.width, rect.height
        orig = d["orig"]
        parte, indice = d["parte"]
        punti = [list(p) for p in orig]
        if parte == "corpo":
            dx = min(max(dx, -min(p[0] for p in orig)), W - max(p[0] for p in orig))
            dy = min(max(dy, -min(p[1] for p in orig)), H - max(p[1] for p in orig))
            punti = [[x + dx, y + dy] for x, y in orig]
        else:
            x, y = orig[indice]
            punti[indice] = [min(max(x + dx, 0.0), W), min(max(y + dy, 0.0), H)]
            if f.forma in ("rett", "cerchio") and math.hypot(
                    punti[1][0] - punti[0][0], punti[1][1] - punti[0][1]) * self.scala < 4:
                return
        d["mosso"] = True
        f.tratto = [[round(x, 2), round(y, 2)] for x, y in punti]
        f.aggiorna_bbox()
        self.aggiorna_area_pagina(f.pagina)

    def _aggiorna_cursore_link(self, punto_widget: QPoint):
        hit = None if self.finestra.btn_testo.isChecked() else (
            self._freccia_hit(punto_widget) or self._forma_hit(punto_widget))
        parte = hit[1] if hit else None
        nuova = hit[0] if hit else None
        if nuova is not self._freccia_evid:
            vecchia, self._freccia_evid = self._freccia_evid, nuova
            for x in (vecchia, nuova):
                if x is not None:
                    self.aggiorna_area_pagina(x.pagina)
        if parte != self._su_freccia:
            self._su_freccia = parte
            self._su_link = False
            self.setCursor((Qt.SizeAllCursor if parte[0] == "corpo" else Qt.SizeFDiagCursor)
                           if isinstance(parte, tuple) else
                           (self._cursore_freccia(parte) if parte else self._cursore_base()))
        if parte:
            return
        link = self._link_su_punto(punto_widget)
        su_link = link is not None
        if su_link != self._su_link:
            self._su_link = su_link
            self.setCursor(Qt.PointingHandCursor if su_link else self._cursore_base())

        # Tooltip con la destinazione effettiva del collegamento PDF.
        descrizione = ""
        if link:
            if link.get("kind") == "collegamento_app":
                descrizione = "Collegamento interno all'applicazione"
            elif link.get("kind") == "campo_modulo":
                descrizione = "Campo del modulo: clic per compilarlo"
            elif link.get("kind") == "riga_modulo":
                descrizione = "Riga del modulo: clic per scriverci sopra"
            else:
                uri = str(link.get("uri") or "").strip()
                if uri:
                    descrizione = uri
                elif link.get("page") is not None:
                    descrizione = f"Collegamento interno — pagina {int(link['page']) + 1}"
                else:
                    descrizione = "Collegamento interno al documento"
        precedente = getattr(self, "_tooltip_link_corrente", "")
        if descrizione != precedente:
            self._tooltip_link_corrente = descrizione
            if descrizione:
                QToolTip.showText(QCursor.pos(), descrizione, self)
            else:
                QToolTip.hideText()

    # --- Guida di lettura: evidenzia la riga sotto il cursore -------------
    def _righe_della_pagina(self, indice: int) -> list:
        """Righe di testo della pagina come rettangoli (punti PDF), lette una sola volta"""
        if indice not in self._righe_cache:
            righe = {}
            try:
                doc = self.finestra.documento
                if doc is not None:
                    for x0, y0, x1, y1, _t, blocco, riga, _n in doc[indice].get_text("words"):
                        r = fitz.Rect(x0, y0, x1, y1)
                        k = (blocco, riga)
                        righe[k] = (righe[k] | r) if k in righe else r
            except Exception:
                righe = {}
            # Frammenti dello stesso rigo visivo (celle di una tabella, blocchi
            # affiancati, parole isolate) vengono fusi in un'unica riga
            grezze = list(righe.values())
            if grezze:
                # Scarta il testo ruotato (timbri o scritte verticali a margine): ha
                # riquadri altissimi che coprirebbero molte righe vere
                altezze = sorted(r.height for r in grezze)
                mediana = altezze[len(altezze) // 2]
                normali = [r for r in grezze
                           if not (r.height > 2.5 * mediana and r.height > 1.5 * r.width)]
                grezze = normali or grezze
            # Ordine dall'alto in basso: l'ordine interno del PDF non coincide sempre
            # con quello visivo, e seguirlo faceva "saltare" le righe con le frecce
            grezze.sort(key=lambda r: (r.y0, r.x0))
            fuse = []
            for r in grezze:
                if fuse:
                    ultima = fuse[-1]
                    # stesso rigo visivo = i centri verticali quasi coincidono
                    if abs((ultima.y0 + ultima.y1) / 2 - (r.y0 + r.y1) / 2) < \
                            0.4 * min(ultima.height, r.height):
                        fuse[-1] = ultima | r
                        continue
                fuse.append(fitz.Rect(r))
            # La guida copre sempre l'intero rigo: da margine a margine del testo
            # della pagina (si ignorano le righe molto corte, come numeri di pagina
            # o segni isolati, per calcolare i margini), e non solo le parole di quel rigo
            if fuse:
                larghe = [r for r in fuse if r.width > 40] or fuse
                xmin = min(r.x0 for r in larghe)
                xmax = max(r.x1 for r in larghe)
                fuse = [fitz.Rect(min(r.x0, xmin), r.y0, max(r.x1, xmax), r.y1) for r in fuse]
            self._righe_cache[indice] = fuse
        return self._righe_cache[indice]

    def _riga_sotto_punto(self, punto_widget: QPoint):
        """(indice pagina, rettangolo PDF) della riga di testo piu' vicina al punto, oppure None"""
        if not self.pagine or self.scala <= 0:
            return None
        i = self.indice_pagina_a_y(punto_widget.y())
        larghezza, altezza = self._dim[i]
        ox, oy = self.offset_x_pagina(self.pagine[i]), self._tops[i]
        # Conta l'altezza: in orizzontale vale tutta la pagina, margini bianchi compresi
        if not (oy <= punto_widget.y() < oy + altezza):
            return None
        x = (punto_widget.x() - ox) / self.scala
        y = (punto_widget.y() - oy) / self.scala
        migliore, chiave_migliore = None, None
        for r in self._righe_della_pagina(i):
            dy = 0.0 if r.y0 <= y <= r.y1 else min(abs(y - r.y0), abs(y - r.y1))
            if dy > max(2.0, r.height * Config.GUIDA_RAPPORTO_TOLLERANZA_Y):
                continue
            dx = 0.0 if r.x0 <= x <= r.x1 else min(abs(x - r.x0), abs(x - r.x1))
            # prima il rigo piu' vicino in verticale; a parita' (es. piu' colonne
            # alla stessa altezza) quello piu' vicino in orizzontale
            chiave = (round(dy / 2.0), dx)
            if chiave_migliore is None or chiave < chiave_migliore:
                migliore, chiave_migliore = r, chiave
        return (i, migliore) if migliore is not None else None

    def _rect_widget_guida(self, guida) -> QRect:
        i, r = guida
        sc = self.scala
        ox, oy = self.offset_x_pagina(self.pagine[i]), self._tops[i]
        m = Config.GUIDA_MARGINE_ORIZZONTALE_PT
        return QRect(int((r.x0 - m) * sc) + ox, int(r.y0 * sc) + oy,
                     max(1, int((r.width + 2 * m) * sc)), max(2, int(r.height * sc)))

    def _aggiorna_guida(self, punto_widget: Optional[QPoint]):
        """Ricalcola la riga evidenziata dalla guida e ridisegna solo cio' che serve"""
        nuova = None
        if (punto_widget is not None and getattr(self.finestra.finestra, "guida_attiva", False)
                and self.finestra.documento is not None):
            nuova = self._riga_sotto_punto(punto_widget)
        self._imposta_guida(nuova)

    def _imposta_guida(self, nuova):
        """Cambia la riga evidenziata dalla guida e ridisegna solo cio' che serve"""
        vecchia = self._guida
        if (vecchia is None and nuova is None) or (
                vecchia is not None and nuova is not None
                and vecchia[0] == nuova[0] and vecchia[1] == nuova[1]):
            return
        self._guida = nuova
        regione = QRect()
        for g in (vecchia, nuova):
            if g is None:
                continue
            if Config.GUIDA_OSCURA_ALPHA > 0:
                regione = regione.united(QRect(0, self._tops[g[0]], self.width(), self._dim[g[0]][1]))
            else:
                regione = regione.united(self._rect_widget_guida(g).adjusted(-3, -3, 3, 6))
                for freccia in self._poligoni_frecce_guida(g[0], g[1]):
                    regione = regione.united(freccia.boundingRect().toAlignedRect().adjusted(-3, -3, 3, 3))
        self.update(regione)

    # --- Guida di lettura mossa con i tasti freccia -----------------------
    def rilascia_guida_tastiera(self):
        """Il controllo della guida torna al mouse"""
        self._guida_tastiera = False

    def _prima_riga_visibile(self):
        """(pagina, rettangolo) della prima riga di testo visibile nella finestra"""
        barra = self.finestra.scroll.verticalScrollBar()
        y_top = barra.value()
        altezza_vista = self.finestra.scroll.viewport().height()
        for p in range(self.indice_pagina_a_y(y_top), len(self.pagine)):
            oy = self._tops[p]
            if oy > y_top + altezza_vista:
                break
            candidate = [r for r in self._righe_della_pagina(p) if oy + r.y1 * self.scala >= y_top]
            if candidate:
                return p, min(candidate, key=lambda r: (r.y0, r.x0))
        return None

    def sposta_guida(self, passo: int) -> bool:
        """Sposta la guida di una riga (passo = +1 giu', -1 su), in ordine di lettura,
        passando alla pagina successiva/precedente quando serve. Se la guida non e'
        ancora visibile, compare sulla prima riga in vista. Restituisce False se
        non c'e' nulla da guidare (es. pagina senza testo)."""
        if not self.pagine or self.finestra.documento is None:
            return False
        if self._guida is None:
            nuova = self._prima_riga_visibile()
            if nuova is None:
                return False
        else:
            pagina, corrente = self._guida
            righe = self._righe_della_pagina(pagina)
            try:
                k = righe.index(corrente)
            except ValueError:
                k = min(range(len(righe)), key=lambda j: abs(righe[j].y0 - corrente.y0)) if righe else 0
            k += passo
            nuova = None
            while True:
                righe = self._righe_della_pagina(pagina)
                if 0 <= k < len(righe):
                    nuova = (pagina, righe[k])
                    break
                pagina += 1 if passo > 0 else -1
                if not (0 <= pagina < len(self.pagine)):
                    break
                k = 0 if passo > 0 else len(self._righe_della_pagina(pagina)) - 1
            if nuova is None:
                return True        # inizio/fine del documento: la guida resta dov'e'
        self._guida_tastiera = True
        self._imposta_guida(nuova)
        self._mostra_guida_in_vista(nuova)
        return True

    def _mostra_guida_in_vista(self, guida):
        """Scorre la pagina quanto basta perche' la riga della guida resti ben visibile"""
        barra = self.finestra.scroll.verticalScrollBar()
        altezza_vista = self.finestra.scroll.viewport().height()
        margine = min(120, altezza_vista // 3)
        rg = self._rect_widget_guida(guida)
        alto = barra.value()
        if rg.top() < alto + margine:
            barra.setValue(max(0, rg.top() - margine))
        elif rg.bottom() > alto + altezza_vista - margine:
            barra.setValue(rg.bottom() - altezza_vista + margine)

    def aggiorna_guida_da_cursore(self):
        """Dopo uno scorrimento il mouse e' fermo ma sotto di esso c'e' un'altra riga"""
        if self._guida_tastiera:
            return
        p = self.mapFromGlobal(QCursor.pos())
        if self.rect().contains(p) and self.underMouse():
            self._aggiorna_guida(p)
        else:
            self._aggiorna_guida(None)

    def leaveEvent(self, event):
        if not self._guida_tastiera:
            self._aggiorna_guida(None)
        if self._su_link or self._su_freccia:
            self._su_link = False
            self._su_freccia = None
            self.setCursor(self._cursore_base())
        if self._freccia_evid is not None and self._freccia_drag is None:
            f_old, self._freccia_evid = self._freccia_evid, None
            self.aggiorna_area_pagina(f_old.pagina)
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        # tasti laterali del mouse: indietro / avanti nella cronologia dei collegamenti
        if event.button() == Qt.BackButton:
            self.finestra.naviga_indietro()
            return
        if event.button() == Qt.ForwardButton:
            self.finestra.naviga_avanti()
            return
        self._flusso_att = False
        if self._editor_campo is not None:
            self.chiudi_editor_campo(True)       # il clic fuori conferma soltanto il campo
            return
        if event.button() == Qt.LeftButton and self._editor_testo is not None:
            z = self._zona_ridim(event.pos())
            if z:       # bordo della casella: inizia il ridimensionamento
                self._ridim = {'z': z, 'start': event.pos(), 'geo': self._editor_testo.geometry()}
                self._editor_testo._modale = True      # niente chiusura per perdita di focus
                return
        if self._editor_testo is not None:
            # un clic fuori dalla casella conferma soltanto il testo scritto: non ne crea un'altra
            self.chiudi_editor_testo(True)
            if self.finestra.btn_testo.isChecked():
                return
        if self._multi is not None and (
                getattr(self.finestra.finestra, "tratto_modo", "") != "freccia_multi"
                or not self.finestra.btn_evidenziatore.isChecked()):
            self._multi = None               # strumento cambiato: la freccia in corso viene scartata
        self._guida_tastiera = False         # il mouse riprende il controllo della guida
        if event.button() != Qt.LeftButton:
            return
        if self.finestra.omissis_attivo() and self.finestra.documento is not None:
            # Strumento Omissis: il trascinamento disegna un rettangolo, il clic su un
            # rettangolo esistente lo toglie
            self.selezione_corrente = None
            trovato_o = self.trova_pagina_e_punto_locale(event.pos())
            if trovato_o:
                self._omissis_drag = {'indice': trovato_o[0], 'p0': event.pos(),
                                      'p1': event.pos(), 'mosso': False}
            return
        # Ctrl+Maiusc+trascina (o clic su una parola): stringa di partenza/destinazione di un collegamento
        if ((event.modifiers() & Qt.ControlModifier) and (event.modifiers() & Qt.ShiftModifier)
                and not self.finestra.btn_testo.isChecked() and self.finestra.documento is not None):
            trovato_l = self.trova_pagina_e_punto_locale(event.pos())
            if trovato_l:
                self._copia_ctrl = False
                self._link_sel = True
                self._pos_press = event.pos()
                self._trascinamento_attivo = True
                self.selezione_corrente = {'pagina': trovato_l[0], 'origine': trovato_l[1],
                                           'rect': QRect(trovato_l[1], trovato_l[1])}
                self.update()
            return
        # Ctrl+clic: copia la parola (o piu' parole con clic rapidi) negli appunti
        if ((event.modifiers() & Qt.ControlModifier) and not self.finestra.btn_testo.isChecked()
                and self.finestra.documento is not None):
            self._copia_ctrl = True
            self._copia_con_clic(event.pos())
            return
        self._copia_ctrl = False
        self._pos_press = event.pos()
        self._shift_press = bool(event.modifiers() & Qt.ShiftModifier)
        if not self.finestra.btn_testo.isChecked() and self.finestra.documento is not None:
            hit_f = self._freccia_hit(event.pos()) or self._forma_hit(event.pos())
            if hit_f is not None:
                # Freccia gia' fissata: trascinando il corpo la si sposta, trascinando la
                # punta la si allunga/ruota tenendo ferma l'origine (o viceversa dall'origine)
                f_, parte_ = hit_f
                self._freccia_drag = {'f': f_, 'parte': parte_, 'start': event.pos(),
                                      'orig': [list(p) for p in f_.tratto], 'mosso': False}
                self._freccia_evid = f_
                self.selezione_corrente = None
                is_corpo = parte_ == 'corpo' or (isinstance(parte_, tuple) and parte_[0] == 'corpo')
                self.setCursor(Qt.ClosedHandCursor if is_corpo else
                               (Qt.SizeFDiagCursor if isinstance(parte_, tuple) else self._cursore_freccia(parte_)))
                self.update()
                return
        if self.finestra.btn_testo.isChecked() and self.finestra.documento is not None:
            # Strumento "Testo": il clic scrive (o modifica) un testo in quel punto
            trovato_t = self.trova_pagina_e_punto_locale(event.pos())
            if trovato_t:
                self.selezione_corrente = None
                px, py = trovato_t[1].x() / self.scala, trovato_t[1].y() / self.scala
                info = self.finestra.info_testo_in(trovato_t[0], px, py)
                if info is not None:
                    # Su un testo gia' aggiunto: tenendo premuto lo si sposta,
                    # con un semplice clic si apre la finestra di modifica
                    self._testo_drag = dict(info, indice=trovato_t[0], px=px, py=py,
                                            dx=0.0, dy=0.0, mosso=False)
                    self.setCursor(Qt.ClosedHandCursor)
                    self.update()
                else:
                    self.finestra.testo_clic(trovato_t[0], px, py)
            return
        if self.finestra.sottolinea_attiva and self.finestra.documento is not None:
            trovato_s = self.trova_pagina_e_punto_locale(event.pos())
            if trovato_s:
                indice_s, loc_s = trovato_s
                x_s = loc_s.x() / self.scala
                y_s = loc_s.y() / self.scala
                freccia_s = self.finestra.freccia_attiva
                forma_s = self.finestra.forma_attiva
                if forma_s == 'multi':
                    # Freccia a piu' segmenti: ogni clic aggiunge un vertice
                    self.selezione_corrente = None
                    if self._multi is None:
                        self._multi = {'pagina': indice_s, 'punti': [(x_s, y_s)], 'corr': None}
                    elif self._multi['pagina'] == indice_s:
                        if (event.modifiers() & Qt.ShiftModifier) and self._multi['corr']:
                            x_s, y_s = self._multi['corr']
                        ult = self._multi['punti'][-1]
                        if math.hypot(x_s - ult[0], y_s - ult[1]) * self.scala >= 4:
                            self._multi['punti'].append((x_s, y_s))
                    self.update()
                    return
                riga_s = None if (freccia_s or forma_s) else self._riga_sotto_punto(event.pos())
                if riga_s is not None and riga_s[0] == indice_s:
                    y_s = riga_s[1].y1 - Config.SOTTOLINEATURA_OFFSET_PT
                self.selezione_corrente = None
                self._sott = {'pagina': indice_s, 'x0': x_s, 'x1': x_s, 'y': y_s, 'y1': y_s,
                              'freccia': freccia_s, 'forma': forma_s}
                self.update()
            return
        trovato_h = self.trova_pagina_e_punto_locale(event.pos())
        if trovato_h and self.finestra.usa_evidenziatore(trovato_h[0]):
            # Modalita' pennarello: il trascinamento disegna un tratto evidenziatore
            self._tratto_attivo = True
            self._tratto_flusso = None
            self._tratto_pagina = trovato_h[0]
            self._tratto_punti = [trovato_h[1]]
            self.selezione_corrente = None
            self.update()
            return
        trovato = self.trova_pagina_e_punto_locale(event.pos())
        if trovato:
            indice, locale = trovato
            self._trascinamento_attivo = True
            self.selezione_corrente = {
                'pagina': indice, 'origine': locale, 'rect': QRect(locale, locale)
            }
            self.update()

    def mouseMoveEvent(self, event):
        if self._ridim is not None:
            self._ridimensiona_editor(event.pos())
            return
        if self._omissis_drag is not None:
            d_o = self._omissis_drag
            d_o['p1'] = event.pos()
            if d_o['mosso'] or (d_o['p1'] - d_o['p0']).manhattanLength() >= 4:
                d_o['mosso'] = True
            self.update()
            return
        if self._editor_testo is not None and event.buttons() == Qt.NoButton:
            z = self._zona_ridim(event.pos())
            if z:
                self.setCursor(self._cursore_zona(z))
                self._cursore_ridim = True
                return
            if self._cursore_ridim:
                self._cursore_ridim = False
                self.setCursor(self._cursore_base())
        if self._testo_drag is not None:
            d = self._testo_drag
            delta = event.pos() - self._pos_press
            if d['mosso'] or delta.manhattanLength() >= 4:
                d['mosso'] = True
                d['dx'] = delta.x() / self.scala
                d['dy'] = delta.y() / self.scala
                d['guide'] = None
                if Config.GUIDE_TESTO_ATTIVE and not (event.modifiers() & Qt.AltModifier):
                    self._aggancia_testo_trascinato(d, event.pos())
                self.update()
            return
        if self._freccia_drag is not None:
            if isinstance(self._freccia_drag['parte'], tuple):
                self._muovi_forma(event.pos())
            else:
                self._muovi_freccia(event.pos())
            return
        pos_g = event.globalPos()
        if self._pos_mouse_guida is None or (pos_g - self._pos_mouse_guida).manhattanLength() >= 2:
            self._guida_tastiera = False     # il mouse si e' mosso davvero: torna a guidare lui
        self._pos_mouse_guida = pos_g
        if self._guida_tastiera:
            pass
        elif event.buttons() == Qt.NoButton and not self.finestra.btn_testo.isChecked():
            self._aggiorna_guida(event.pos())
        elif self._guida is not None:
            self._aggiorna_guida(None)
        if self._sott is not None:
            s_ = self._sott
            larg_s = self._dim[s_['pagina']][0]
            ox_s = self.offset_x_pagina(self.pagine[s_['pagina']])
            alt_s = self._dim[s_['pagina']][1]
            oy_s = self.offset_y_pagina(s_['pagina'])
            s_['x1'] = min(max(event.pos().x() - ox_s, 0), larg_s) / self.scala
            if s_.get('freccia') or s_.get('forma') or (event.modifiers() & Qt.ShiftModifier):
                # Freccia/forme (sempre) o Maiusc: linea inclinata, con l'origine fissa e l'altra estremita' sul mouse
                s_['y1'] = min(max(event.pos().y() - oy_s, 0), alt_s) / self.scala
            else:
                s_['y1'] = s_['y']
            if s_.get('forma') in ('rett', 'cerchio') and (event.modifiers() & Qt.ShiftModifier):
                dx_ = s_['x1'] - s_['x0']
                dy_ = s_['y1'] - s_['y']
                lato = max(abs(dx_), abs(dy_))
                s_['x1'] = s_['x0'] + (lato if dx_ >= 0 else -lato)
                s_['y1'] = s_['y'] + (lato if dy_ >= 0 else -lato)
            self.update()
            return
        if self._multi is not None:
            self._muovi_multi(event)
            return
        if (event.buttons() == Qt.NoButton and self.finestra.btn_testo.isChecked()
                and self.finestra.documento is not None):
            t = self.trova_pagina_e_punto_locale(event.pos())
            su_testo = (t is not None and self.finestra.info_testo_in(
                t[0], t[1].x() / self.scala, t[1].y() / self.scala) is not None)
            self.setCursor(Qt.OpenHandCursor if su_testo else Qt.IBeamCursor)
            return
        if self._tratto_attivo:
            self._muovi_tratto(event)
            return
        if not self._trascinamento_attivo or not self.selezione_corrente:
            if event.buttons() == Qt.NoButton:
                self._aggiorna_cursore_link(event.pos())
            return
        indice_atteso = self.selezione_corrente['pagina']
        pagina = self.pagine[indice_atteso]
        larghezza, altezza = self.dimensioni_logiche(pagina)
        x_offset = self.offset_x_pagina(pagina)
        y_offset = self.offset_y_pagina(indice_atteso)
        # Vincola il trascinamento alla pagina di partenza, anche se il
        # mouse esce dai suoi bordi (evita selezioni ambigue a cavallo
        # tra due pagine diverse)
        locale = QPoint(
            min(max(event.pos().x() - x_offset, 0), larghezza),
            min(max(event.pos().y() - y_offset, 0), altezza),
        )
        origine = self.selezione_corrente['origine']
        vecchio = self._rect_selezione_widget()
        self.selezione_corrente['rect'] = QRect(origine, locale).normalized()
        rects_flusso = None if self._link_sel else self._rects_flusso(indice_atteso, origine, locale)
        if rects_flusso:
            # selezione "a flusso": 'rect' diventa il rettangolo che le racchiude tutte
            self.selezione_corrente['rects'] = rects_flusso
            tutto = rects_flusso[0]
            for rc_ in rects_flusso[1:]:
                tutto = tutto.united(rc_)
            self.selezione_corrente['rect'] = tutto
        else:
            self.selezione_corrente.pop('rects', None)
        nuovo = self._rect_selezione_widget()
        self.update(vecchio.united(nuovo).adjusted(-2, -2, 2, 2))

    def _e_un_clic(self, event) -> bool:
        """Rilascio del tasto sinistro quasi nello stesso punto della pressione"""
        return (event.button() == Qt.LeftButton and self._pos_press is not None
                and (event.pos() - self._pos_press).manhattanLength() < 4)

    def mouseReleaseEvent(self, event):
        if self._omissis_drag is not None:
            d_o, self._omissis_drag = self._omissis_drag, None
            i_o = d_o['indice']
            if 0 <= i_o < len(self.pagine):
                sc = self.scala
                ox, oy = self.offset_x_pagina(self.pagine[i_o]), self._tops[i_o]
                larg, alt = self._dim[i_o]

                def locale(pt):
                    return (min(max(pt.x() - ox, 0), larg) / sc, min(max(pt.y() - oy, 0), alt) / sc)
                x0, y0 = locale(d_o['p0'])
                x1, y1 = locale(d_o['p1'])
                if d_o['mosso'] and abs(x1 - x0) * sc >= 3 and abs(y1 - y0) * sc >= 3:
                    self.finestra.omissis_aggiungi(i_o, fitz.Rect(min(x0, x1), min(y0, y1),
                                                                  max(x0, x1), max(y0, y1)))
                elif not d_o['mosso']:
                    self.finestra.omissis_togli_in(i_o, x0, y0)
            self.update()
            return
        if self._multi is not None:          # freccia a piu' segmenti in costruzione
            return
        if self._copia_ctrl:                  # rilascio di un Ctrl+clic di copia: niente altro
            self._copia_ctrl = False
            return
        if self._link_sel:
            self._link_sel = False
            self._trascinamento_attivo = False
            sel, self.selezione_corrente = self.selezione_corrente, None
            self.update()
            if sel is not None:
                if sel['rect'].width() < 4 and sel['rect'].height() < 4:
                    # semplice clic: si prende la parola sotto il cursore
                    px, py = sel['origine'].x() / self.scala, sel['origine'].y() / self.scala
                    parole = self._parole_per_copia(sel['pagina'])
                    k = self._parola_a(parole, px, py)
                    if k is None:
                        self.finestra.mostra_messaggio_temporaneo(
                            "Nessuna parola qui: trascina sulla stringa da collegare")
                        return
                    p = parole[k]
                    sc = self.scala
                    sel['rect'] = QRect(int(p[0] * sc), int(p[1] * sc),
                                        max(2, int((p[2] - p[0]) * sc)), max(2, int((p[3] - p[1]) * sc)))
                self.finestra.collegamento_da_selezione(sel)
            return
        if self._ridim is not None:
            self._ridim = None
            if self._editor_testo is not None:
                self._editor_testo._modale = False
                self._editor_testo.setFocus()
            self.update()
            return
        if self._freccia_drag is not None:
            d = self._freccia_drag
            self._freccia_drag = None
            self._su_freccia = None
            self._su_link = False
            self.setCursor(self._cursore_base())
            self._aggiorna_cursore_link(event.pos())
            self.update()
            if d['mosso']:
                if isinstance(d['parte'], tuple):
                    self.finestra.forma_modificata(d['parte'][0])
                else:
                    self.finestra.freccia_modificata(d['parte'])
            return
        if self._testo_drag is not None:
            d = self._testo_drag
            self._testo_drag = None
            self.setCursor(self._cursore_base())
            self.update()
            if d['mosso']:
                # La pagina di destinazione e' quella sotto il cursore (anche diversa da
                # quella di partenza); la posizione e' l'angolo in alto a sinistra del testo
                sc = self.scala
                r = d['rect']
                tl_x = self.offset_x_pagina(self.pagine[d['indice']]) + (r.x0 + d['dx']) * sc
                tl_y = self.offset_y_pagina(d['indice']) + (r.y0 + d['dy']) * sc
                dest = self.indice_pagina_a_y(event.pos().y())
                nx = (tl_x - self.offset_x_pagina(self.pagine[dest])) / sc
                ny = (tl_y - self.offset_y_pagina(dest)) / sc
                self.finestra.sposta_testo(d['indice'], d['px'], d['py'], dest, nx, ny)
            else:
                self.finestra.testo_clic(d['indice'], d['px'], d['py'])
            return
        if self._sott is not None:
            s_ = self._sott
            self._sott = None
            if s_.get('forma'):
                abbastanza = (abs(s_['x1'] - s_['x0']) * self.scala >= 4
                              and abs(s_['y1'] - s_['y']) * self.scala >= 4)
            else:
                abbastanza = (math.hypot(s_['x1'] - s_['x0'], s_['y1'] - s_['y']) * self.scala
                              >= Config.LUNGHEZZA_MINIMA_TRATTO_PX)
            if abbastanza:
                self.finestra.aggiungi_sottolineatura(
                    s_['pagina'], s_['x0'], s_['y'], s_['x1'], s_['y1'],
                    freccia=bool(s_.get('freccia')), forma=s_.get('forma'))
            else:
                link_s = self._link_su_punto(event.pos())
                if link_s is not None:
                    self.finestra.attiva_link(link_s)
            self.update()
            return
        if self.finestra.btn_testo.isChecked():
            return
        clic = self._e_un_clic(event)
        if self._tratto_attivo:
            self._termina_tratto(event)
            if clic:
                link = self._link_su_punto(event.pos())
                if link is not None:
                    self.finestra.attiva_link(link)
            return
        era_trascinamento = self._trascinamento_attivo
        self._trascinamento_attivo = False
        if self.selezione_corrente:
            r = self.selezione_corrente['rect']
            if r.width() < 4 and r.height() < 4:
                # trascinamento trascurabile (praticamente un click): annulla
                self.selezione_corrente = None
        self.update()
        if clic:
            # Un semplice clic su un collegamento (interno o esterno) lo attiva
            link = self._link_su_punto(event.pos())
            if link is not None:
                self.selezione_corrente = None
                self.update()
                self.finestra.attiva_link(link)
                return
        if (era_trascinamento and event.button() == Qt.LeftButton
                and self.selezione_corrente and Config.EVIDENZIA_AUTOMATICAMENTE):
            self.finestra.forza_nuova_voce = self._shift_attivo(event)
            try:
                self.finestra.evidenzia_selezione_corrente()
            finally:
                self.finestra.forza_nuova_voce = False


class AreaScorrimentoPDF(QScrollArea):
    """Area di scorrimento che, con la guida di lettura attiva, usa le frecce
    su/giu' per spostare la guida di una riga alla volta (senza la guida le
    frecce scorrono la pagina come al solito). La rotella restituisce la
    guida al mouse."""
    def __init__(self, visualizzatore):
        super().__init__()
        self.visualizzatore = visualizzatore

    def keyPressEvent(self, e):
        mod = int(e.modifiers()) & ~int(Qt.KeypadModifier)
        if e.key() in (Qt.Key_Up, Qt.Key_Down) and mod == 0:
            if self.visualizzatore.guida_da_tastiera(-1 if e.key() == Qt.Key_Up else 1):
                e.accept()
                return
        super().keyPressEvent(e)

    def wheelEvent(self, e):
        self.visualizzatore.canvas.rilascia_guida_tastiera()
        super().wheelEvent(e)


# ============================================================================
# VISUALIZZATORE DI UN SINGOLO PDF (il contenuto di ogni tab)
# ============================================================================
class VisualizzatorePDF(QWidget):
    """Mostra un singolo PDF: barra zoom/pagine, area di scorrimento con il
    canvas, riga di stato. Ogni tab ha la propria istanza, quindi documento,
    zoom, posizione di scorrimento e coda di rendering sono indipendenti.
    La raccolta di porzioni, invece, e' unica e condivisa (vive nella
    finestra principale): si possono raccogliere porzioni da PDF diversi
    passando da un tab all'altro."""

    def __init__(self, finestra: 'LettorePDF'):
        super().__init__()
        self.finestra = finestra
        self.documento = None  # fitz.Document
        self._rotazioni_originali = []
        self._orientamento_ruotato = False
        self.percorso_corrente: Optional[str] = None
        self.nome_visualizzato: Optional[str] = None   # es. nome dell'EPUB di origine
        self.zoom = Config.ZOOM_DEFAULT  # percentuale (puo' essere decimale in modalita' adatta-larghezza)
        self.adatta_larghezza = Config.ADATTA_LARGHEZZA_DEFAULT
        self._larghezza_max_pt = 1.0
        self._testo_stato_base = ""
        self.forza_nuova_voce = False   # True = la prossima evidenziazione crea una nuova voce (Maiusc)

        # Cronologia dei salti fatti cliccando collegamenti interni e voci dell'indice:
        # posizioni (pagina, frazione di pagina) cosi' restano valide anche cambiando zoom
        # (la cronologia vive nella finestra principale: vale anche tra documenti diversi)
        self.percorso_originale: Optional[str] = None   # file scelto dall'utente (es. l'EPUB)

        # Coda di rendering: le pagine da disegnare vengono prodotte UNA
        # alla volta, a distanza di un ciclo di eventi, cosi' l'interfaccia
        # resta reattiva (scorrimento, clic) anche mentre si renderizza
        self._coda_rendering: List[int] = []
        self._finestra_visibile = (0, 0)
        self._timer_rendering = QTimer(self)
        self._timer_rendering.setSingleShot(True)
        self._timer_rendering.timeout.connect(self._renderizza_prossima)

        self.init_ui()

    @property
    def frammenti_raccolta(self) -> List[Frammento]:
        """La raccolta e' condivisa tra tutti i tab"""
        return self.finestra.frammenti_raccolta

    @property
    def colore_evidenziazione(self) -> str:
        """Colore con cui si evidenzia ora (unico per tutti i tab)"""
        return self.finestra.colore_evidenziazione

    def evidenziazioni_ricerca(self) -> dict:
        """Risultati della ricerca testuale in questo PDF: {pagina: [risultati]}"""
        if not self.percorso_corrente:
            return {}
        return self.finestra.ricerca_per_pdf.get(
            self.finestra._chiave_percorso(self.percorso_corrente), {})

    @property
    def sottolinea_attiva(self) -> bool:
        return (self.btn_evidenziatore.isChecked()
                and getattr(self.finestra, "tratto_modo", "") in Config.TRATTO_MODI_LINEA)

    @property
    def forma_attiva(self):
        """'rett', 'cerchio', 'multi' se e' attivo uno strumento di disegno di forme, altrimenti None"""
        if not self.btn_evidenziatore.isChecked():
            return None
        return Config.FORME_DA_MODO.get(getattr(self.finestra, "tratto_modo", ""))

    @property
    def freccia_attiva(self) -> bool:
        return (self.btn_evidenziatore.isChecked()
                and getattr(self.finestra, "tratto_modo", "") == "freccia")

    def _scegli_colore_sott(self, chiave: str):
        self.finestra.imposta_sottolinea_colore(chiave)
        if getattr(self.finestra, "tratto_modo", "") not in Config.TRATTO_MODI_LINEA:
            self.finestra.imposta_tratto_modo("sottolinea")
        self.btn_evidenziatore.setChecked(True)

    def aggiorna_pulsante_colore_sott(self):
        c = colore_sottolineatura_qt(getattr(self.finestra, "sottolinea_colore", None))
        pm = QPixmap(16, 16)
        pm.fill(c)
        self.btn_colore_sott.setIcon(QIcon(pm))

    def aggiungi_sottolineatura(self, indice: int, x0: float, y0: float, x1: float, y1: float,
                                freccia: bool = False, forma=None, punti=None):
        """Salva una sottolineatura (linea retta, anche inclinata) o, con freccia=True, una linea
        con punta di freccia alla fine: resta sul PDF ma senza voce nell'elenco"""
        if self.documento is None or not (0 <= indice < self.documento.page_count):
            return
        pr = self.documento[indice].rect
        def lim(v, m):
            return min(max(v, 0.0), m)
        x0, x1 = lim(x0, pr.width), lim(x1, pr.width)
        y0, y1 = lim(y0, pr.height), lim(y1, pr.height)
        f = Frammento(indice, fitz.Rect(min(x0, x1), min(y0, y1), max(x0, x1), max(y0, y1)),
                      "", "", self.percorso_corrente)
        if forma == 'multi' and punti and len(punti) >= 2:
            f.tratto = [[round(lim(x, pr.width), 2), round(lim(y, pr.height), 2)] for x, y in punti]
        else:
            f.tratto = [[round(x0, 2), round(y0, 2)], [round(x1, 2), round(y1, 2)]]
        f.spessore = Config.SPESSORE_SOTTOLINEATURA_PT
        f.senza_voce = True
        f.sottolineatura = True
        f.freccia = bool(freccia) and not forma
        f.forma = forma
        f.colore_sott = self.finestra.sottolinea_colore
        f.aggiorna_bbox()
        self.frammenti_raccolta.append(f)
        self.canvas.selezione_corrente = None
        self.finestra.raccolta_modificata()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        if forma:
            self.mostra_messaggio_temporaneo("✔ " + Config.NOMI_FORMA[forma].capitalize() + " aggiunto")
        else:
            self.mostra_messaggio_temporaneo("➤ Freccia aggiunta" if freccia else "▁ Sottolineatura aggiunta")

    def forma_modificata(self, parte: str = 'corpo'):
        """Una forma fissata e' stata spostata o ridimensionata: aggiorna elenco e salvataggio.

        Come freccia_modificata(), delega alla finestra principale: raccolta_modificata
        e _richiedi_salvataggio appartengono a LettorePDF, non a VisualizzatorePDF.
        """
        self.finestra.raccolta_modificata()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo("Forma spostata" if parte == 'corpo'
                                         else "Forma modificata")

    def freccia_modificata(self, parte: str = 'corpo'):
        """Una freccia fissata e' stata spostata o allungata: aggiorna elenco e salvataggio"""
        self.finestra.raccolta_modificata()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo("➤ Freccia spostata" if parte == 'corpo'
                                         else "➤ Freccia modificata")

    def _testo_attivato(self, attivo: bool):
        if not attivo:
            self.canvas.chiudi_editor_testo(True)
        if attivo:
            self.btn_evidenziatore.setChecked(False)
            self.canvas.setCursor(Qt.IBeamCursor)
        else:
            self.canvas.setCursor(Qt.CrossCursor if self.btn_evidenziatore.isChecked()
                                  else Qt.ArrowCursor)

    # --- Annulla / Ripristina (testi aggiunti e omissis) ---------------------------
    LIMITE_ANNULLA = 60

    def _stato_per_annulla(self, indici, con_omissis: bool, desc: str) -> dict:
        stato = {"pagine": {i: istantanea_testi_pagina(self.documento, i) for i in indici},
                 "om": ({i: [fitz.Rect(r) for r in lst] for i, lst in self.omissis.items()}
                        if con_omissis else None), "desc": desc}
        return stato

    def _registra_annulla(self, indici, desc: str, con_omissis: bool = False, extra=None):
        """Da chiamare PRIMA di modificare i testi delle pagine 'indici' (o gli omissis):
        memorizza com'erano. 'extra' = (pagina, tuple dei testi) da aggiungere all'istantanea
        (un testo che l'editor ha gia' tolto dalla pagina)"""
        if self.documento is None:
            return
        if not hasattr(self, "_annulla"):
            self._annulla, self._ripristina = [], []
        stato = self._stato_per_annulla(sorted(set(indici)), con_omissis, desc)
        if extra is not None:
            stato["pagine"].setdefault(extra[0], []).append(extra[1])
        self._annulla.append(stato)
        del self._annulla[:-self.LIMITE_ANNULLA]
        self._ripristina.clear()

    def _applica_stato_annulla(self, stato: dict):
        for i, testi in stato["pagine"].items():
            ripristina_testi_pagina(self.documento, i, testi)
            if 0 <= i < len(self.canvas.pagine) and self.canvas.pagine[i].pixmap is not None:
                self._rirenderizza_pagina(i)
        if stato["om"] is not None:
            self.omissis = {i: [fitz.Rect(r) for r in lst] for i, lst in stato["om"].items() if lst}
            self.canvas.update()

    def annulla_modifica(self, ripristina: bool = False):
        """Ctrl+Z / Ctrl+Y (o Ctrl+Maiusc+Z): annulla o ripristina l'ultima modifica ai testi
        aggiunti a mano (aggiunta, modifica, spostamento, formato, eliminazione, timbri) o agli omissis"""
        if self.documento is None:
            return
        self.canvas.chiudi_editor_testo(True)
        if not hasattr(self, "_annulla"):
            self._annulla, self._ripristina = [], []
        pila, altra = (self._ripristina, self._annulla) if ripristina else (self._annulla, self._ripristina)
        if not pila:
            self.mostra_messaggio_temporaneo("Niente da ripristinare" if ripristina else "Niente da annullare")
            return
        stato = pila.pop()
        altra.append(self._stato_per_annulla(list(stato["pagine"]), stato["om"] is not None, stato["desc"]))
        self._applica_stato_annulla(stato)
        if stato["pagine"]:
            self._testo_cambiato(("↪ Ripristinato: " if ripristina else "↩ Annullato: ") + stato["desc"])
        else:
            self.mostra_messaggio_temporaneo(("↪ Ripristinato: " if ripristina else "↩ Annullato: ") + stato["desc"])

    def _aggiorna_menu_annulla(self):
        a = getattr(self, "_annulla", [])
        r = getattr(self, "_ripristina", [])
        self.act_annulla.setEnabled(bool(a))
        self.act_ripristina.setEnabled(bool(r))
        self.act_annulla.setText("↩ Annulla: " + a[-1]["desc"] + "  (Ctrl+Z)" if a else "↩ Annulla  (Ctrl+Z)")
        self.act_ripristina.setText("↪ Ripristina: " + r[-1]["desc"] + "  (Ctrl+Y)" if r else "↪ Ripristina  (Ctrl+Y)")

    # --- Numerazione / timbro ------------------------------------------------
    def timbra_pagine(self):
        if self.documento is None:
            return
        self.canvas.chiudi_editor_testo(True)
        nome = Path(self.percorso_corrente).name if self.percorso_corrente else ""
        dlg = FinestraTimbro(self, self.documento.page_count, nome)
        if dlg.exec_() != QDialog.Accepted:
            return
        v = dlg.valori()
        self._registra_annulla(v["indici"], "numerazione / timbro delle pagine")
        try:
            fatte = applica_timbro_pagine(self.documento, v["indici"], v["modello"], v["size"],
                                          v["colore"], v["stile"], v["posizione"], v["margine"],
                                          v["inizio"], v["cifre"], nome, v["sostituisci"])
        except Exception as e:
            QMessageBox.warning(self, "Numerazione", f"Impossibile completare l'operazione:\n{e}")
            return
        for i in v["indici"]:
            if 0 <= i < len(self.canvas.pagine) and self.canvas.pagine[i].pixmap is not None:
                self._rirenderizza_pagina(i)
        self._testo_cambiato(f"🔢 Testo aggiunto a {fatte} pagine")

    # --- Omissis ---------------------------------------------------------------
    def omissis_attivo(self) -> bool:
        a = getattr(self, "act_omissis", None)
        return a is not None and a.isChecked()

    def _omissis_attivato(self, attivo: bool):
        if attivo:
            self.btn_evidenziatore.setChecked(False)
            self.btn_testo.setChecked(False)
            self.canvas.setCursor(Qt.CrossCursor)
            self.mostra_messaggio_temporaneo(
                "⬛ Omissis: trascina per oscurare · clic su un rettangolo per toglierlo · "
                "poi «Atti → Salva copia con omissis applicati»", 7000)
        else:
            self.canvas._omissis_drag = None
            self.canvas.setCursor(self.canvas._cursore_base())

    def _omissis_cambiati(self):
        self.canvas.update()

    def omissis_aggiungi(self, indice: int, rect):
        self._registra_annulla([], "omissis aggiunto", con_omissis=True)
        self.omissis.setdefault(indice, []).append(fitz.Rect(rect))
        self._omissis_cambiati()

    def omissis_togli_in(self, indice: int, x: float, y: float):
        lista = self.omissis.get(indice, [])
        for k in range(len(lista) - 1, -1, -1):
            if lista[k].contains(fitz.Point(x, y)):
                self._registra_annulla([], "omissis tolto", con_omissis=True)
                del lista[k]
                if not lista:
                    self.omissis.pop(indice, None)
                self._omissis_cambiati()
                return

    def omissis_togli_pagina(self, indice: int):
        if indice in self.omissis:
            self._registra_annulla([], "omissis tolti dalla pagina", con_omissis=True)
            del self.omissis[indice]
            self.mostra_messaggio_temporaneo(f"Omissis tolti dalla pagina {indice + 1}")
        self._omissis_cambiati()

    def omissis_togli_tutti(self):
        if self.omissis and QMessageBox.question(
                self, "Omissis", "Togliere tutti gli omissis di questo documento?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No) != QMessageBox.Yes:
            return
        if self.omissis:
            self._registra_annulla([], "omissis tolti", con_omissis=True)
        self.omissis.clear()
        self._omissis_cambiati()

    def _omissis_da_ricerca(self, ricerche) -> int:
        """Aggiunge un omissis su ogni occorrenza delle stringhe indicate (in tutto il documento)"""
        n = 0
        self._registra_annulla([], "omissis aggiunti", con_omissis=True)
        for i in range(self.documento.page_count):
            pagina = self.documento[i]
            presenti = self.omissis.setdefault(i, [])
            for stringa in ricerche(pagina):
                for r in pagina.search_for(stringa):
                    # la ricerca da' coordinate della pagina non ruotata: si porta alla pagina come si vede
                    r = (fitz.Rect(r) * pagina.rotation_matrix).normalize() + (-1, -0.5, 1, 0.5)
                    if not any(abs(r.x0 - q.x0) < 0.5 and abs(r.y0 - q.y0) < 0.5 and
                               abs(r.x1 - q.x1) < 0.5 and abs(r.y1 - q.y1) < 0.5 for q in presenti):
                        presenti.append(r)
                        n += 1
            if not presenti:
                self.omissis.pop(i, None)
        self._omissis_cambiati()
        return n

    def omissis_cerca_testo(self):
        if self.documento is None:
            return
        testo, ok = QInputDialog.getText(
            self, "Omissis: oscura il testo",
            "Testo da oscurare in tutto il documento\n(piu' voci separate da «;»; maiuscole/minuscole indifferenti):")
        voci = [t.strip() for t in testo.split(";") if t.strip()] if ok else []
        if not voci:
            return
        n = self._omissis_da_ricerca(lambda pagina: voci)
        self.mostra_messaggio_temporaneo(f"⬛ {n} omissis aggiunti" if n else "Nessuna occorrenza trovata", 5000)

    def omissis_cerca_dati_personali(self):
        if self.documento is None:
            return
        def trovati(pagina):
            return sorted({m.group(0).strip() for m in _RE_DATI_PERSONALI.finditer(pagina.get_text())})
        n = self._omissis_da_ricerca(trovati)
        self.mostra_messaggio_temporaneo(
            f"⬛ {n} omissis su codici fiscali / IBAN" if n else "Nessun codice fiscale o IBAN trovato", 5000)

    def omissis_salva_copia(self):
        """Scrive una COPIA con gli omissis applicati davvero; il file aperto non si tocca"""
        if self.documento is None:
            return
        self.canvas.chiudi_editor_testo(True)
        if not any(self.omissis.values()):
            QMessageBox.information(self, "Omissis", "Non ci sono omissis: attiva «Omissis: disegna "
                                    "rettangoli» o cerca il testo da oscurare.")
            return
        origine = self.percorso_corrente or "documento.pdf"
        suggerito = str(Path(origine).with_name(Path(origine).stem + "-omissis.pdf"))
        dest, _ = QFileDialog.getSaveFileName(self, "Salva copia con omissis", suggerito, "File PDF (*.pdf)")
        if not dest:
            return
        if not dest.lower().endswith(".pdf"):
            dest += ".pdf"
        try:
            if os.path.exists(dest) and os.path.exists(origine) and os.path.samefile(dest, origine):
                QMessageBox.warning(self, "Omissis", "Scegli un nome diverso da quello del file aperto: "
                                    "gli omissis sono irreversibili e l'originale non va sovrascritto.")
                return
        except OSError:
            pass
        pulisci = QMessageBox.question(
            self, "Omissis",
            "Nella copia tolgo anche evidenziazioni, segnalibri, raccolta incorporata e metadati "
            "del lettore (consigliato se il file va consegnato ad altri).\n\nTogliere?",
            QMessageBox.Yes | QMessageBox.No, QMessageBox.Yes) == QMessageBox.Yes
        copia = None
        try:
            copia, n_rett, n_pag = crea_copia_con_omissis(self.documento, self.omissis, pulisci)
            copia.save(dest, garbage=4, deflate=True, clean=True)
            residue = parole_residue_negli_omissis(dest, self.omissis)
        except Exception as e:
            QMessageBox.critical(self, "Omissis", f"Impossibile creare la copia:\n\n{e}")
            return
        finally:
            if copia is not None:
                copia.close()
        esito = (f"Copia salvata: {Path(dest).name}\n{n_rett} omissis applicati su {n_pag} pagine.\n"
                 + ("Controllo: nessun testo rimasto sotto gli omissis." if residue == 0 else
                    f"ATTENZIONE: {residue} parole risultano ancora nell'area degli omissis: "
                    "controlla il file prima di consegnarlo."))
        if QMessageBox.question(self, "Omissis", esito + "\n\nAprire la copia in un nuovo tab?",
                                QMessageBox.Yes | QMessageBox.No, QMessageBox.Yes) == QMessageBox.Yes:
            try:
                self.finestra.apri_pdf(dest)
            except Exception:
                pass

    def _rirenderizza_pagina(self, indice: int):
        """Ridisegna subito una pagina (dopo aver aggiunto/tolto del testo)"""
        if 0 <= indice < len(self.canvas.pagine):
            self._renderizza_pagina(self.canvas.pagine[indice], self.canvas.scala)
            self.canvas.aggiorna_area_pagina(indice)

    def info_testo_in(self, indice: int, x: float, y: float):
        """Dati del testo aggiunto che si trova nel punto (coordinate PDF), o None"""
        if self.documento is None or not (0 <= indice < self.documento.page_count):
            return None
        punto = fitz.Point(x, y)
        pagina = self.documento[indice]   # da tenere in vita: le annotazioni la referenziano debolmente
        for a in annotazioni_testo_aggiunto(pagina):
            ra = rect_annot_visuale(a, pagina)
            if ra.contains(punto):
                d = dati_annotazione_testo(a)
                testo = a.info.get("content", "")
                return {"rect": ra, "testo": testo,
                        "size": d["size"], "colore": d["colore"], "stile": d["stile"],
                        "allin": _pad_allin(d["allin"], len(testo.split("\n"))),
                        "box": (ra.width, ra.height) if d["manuale"] else None}
        return None

    def _rimuovi_testo(self, indice: int, rect) -> bool:
        """Toglie dalla pagina il testo aggiunto che occupa esattamente 'rect'"""
        pagina = self.documento[indice]
        for a in annotazioni_testo_aggiunto(pagina):
            r = rect_annot_visuale(a, pagina)
            if (abs(r.x0 - rect.x0) < 0.05 and abs(r.y0 - rect.y0) < 0.05
                    and abs(r.x1 - rect.x1) < 0.05 and abs(r.y1 - rect.y1) < 0.05):
                pagina.delete_annot(a)
                return True
        return False

    def _testo_cambiato(self, messaggio: str):
        self.finestra.testo_modificato = True
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo(messaggio)

    def sposta_testo(self, indice: int, x: float, y: float, dest: int, nx: float, ny: float):
        """Sposta il testo aggiunto che si trova in (x, y) della pagina 'indice' nella
        posizione (nx, ny) della pagina 'dest' (puo' essere un'altra pagina)"""
        info = self.info_testo_in(indice, x, y)
        if info is None or not (0 <= dest < self.documento.page_count):
            return
        self._registra_annulla([indice, dest], "testo spostato")
        self._rimuovi_testo(indice, info["rect"])
        pagina = self.documento[dest]
        nx = min(max(nx, 0.0), max(0.0, pagina.rect.width - 20))
        ny = min(max(ny, 0.0), max(0.0, pagina.rect.height - 10))
        annotazione_testo(pagina, nx, ny, info["testo"], info["size"], info["colore"], info["stile"],
                          info["allin"], info["box"])
        self._rirenderizza_pagina(indice)
        if dest != indice:
            self._rirenderizza_pagina(dest)
        self._testo_cambiato(f"✏️ Testo spostato a pagina {dest + 1}" if dest != indice
                             else "✏️ Testo spostato")

    SUGGERIMENTO_TESTO = ("✏️ Scrivi sulla pagina · Invio = a capo · trascina i bordi per ridimensionare · "
                          "clic fuori o Ctrl+Invio conferma · Esc annulla · tasto destro = formato e allineamento")

    def testo_clic(self, indice: int, x: float, y: float):
        """Clic con lo strumento Testo: si scrive direttamente sulla pagina nel punto
        indicato (coordinate PDF) o, se c'e' gia' un testo aggiunto, lo si modifica"""
        if self.documento is None:
            return
        info = self.info_testo_in(indice, x, y)
        if info is not None:
            self.modifica_testo(indice, info)
            return
        size, colore, stile = self.finestra.formato_testo_predefinito
        self.canvas.avvia_editor_testo(indice, x, y, "", size, colore, stile, None)
        self.mostra_messaggio_temporaneo(self.SUGGERIMENTO_TESTO, 8000)

    def modifica_testo(self, indice: int, info: dict, originale=None):
        """Riporta un testo gia' aggiunto in scrittura diretta sulla pagina.
        'originale': i dati com'erano prima (se 'info' contiene gia' un testo cambiato)"""
        if self.documento is None:
            return
        originale = originale or info
        self._rimuovi_testo(indice, originale["rect"])     # durante la modifica lo disegna l'editor
        self._rirenderizza_pagina(indice)
        r = info["rect"]
        self.canvas.avvia_editor_testo(indice, r.x0, r.y0, info["testo"], info["size"],
                                       info["colore"], info["stile"], originale=originale,
                                       allin=info["allin"], box=info["box"])
        self.mostra_messaggio_temporaneo(self.SUGGERIMENTO_TESTO, 8000)

    def fine_modifica_testo(self, ed, testo):
        """L'editor sulla pagina e' stato chiuso: testo=None se annullato"""
        if self.documento is None or ed.indice >= self.documento.page_count:
            return
        indice = ed.indice
        pagina = self.documento[indice]
        orig = ed.originale
        # com'era la pagina prima dell'editor (il testo in modifica era stato tolto dalla pagina)
        extra_orig = None if orig is None else (indice, (
            orig["rect"].x0, orig["rect"].y0, orig["testo"], orig["size"], orig["colore"],
            orig["stile"], orig["allin"], orig["box"]))
        if testo is None:                      # annullato: si rimette com'era
            if orig is not None:
                annotazione_testo(pagina, orig["rect"].x0, orig["rect"].y0, orig["testo"],
                                  orig["size"], orig["colore"], orig["stile"], orig["allin"], orig["box"])
                self._rirenderizza_pagina(indice)
            return
        if not testo.strip():                  # svuotato: il testo esistente viene eliminato
            if orig is not None:
                self._registra_annulla([indice], "testo eliminato", extra=extra_orig)
                self._rirenderizza_pagina(indice)
                self._testo_cambiato("✏️ Testo eliminato")
            return
        n_par = len(testo.split("\n"))
        allin = _pad_allin(ed.allineamenti(), n_par)
        box = ed.box_finale()
        uguale = (orig is not None and testo == orig["testo"] and abs(ed.size - orig["size"]) < 0.01
                  and ed.colore == orig["colore"] and ed.stile == orig["stile"]
                  and allin == _pad_allin(orig["allin"], n_par)
                  and (box is None) == (orig["box"] is None)
                  and (box is None or (abs(box[0] - orig["box"][0]) < 0.5
                                       and abs(box[1] - orig["box"][1]) < 0.5)))
        if not uguale:
            self._registra_annulla([indice], "testo modificato" if orig is not None else "testo aggiunto",
                                   extra=extra_orig)
        annotazione_testo(pagina, ed.x_pdf, ed.y_pdf, testo, ed.size, ed.colore, ed.stile, allin, box)
        self._rirenderizza_pagina(indice)
        self.finestra.formato_testo_predefinito = (ed.size, ed.colore, ed.stile)
        if not uguale:
            self._testo_cambiato("✏️ Testo modificato" if orig is not None else "✏️ Testo aggiunto")

    def _riformatta_testo(self, indice: int, info: dict, size: float, colore: str, stile: str,
                          allin=None):
        pagina = self.documento[indice]
        self._registra_annulla([indice], "formato del testo")
        self._rimuovi_testo(indice, info["rect"])
        annotazione_testo(pagina, info["rect"].x0, info["rect"].y0, info["testo"], size, colore, stile,
                          info["allin"] if allin is None else allin, info["box"])
        self._rirenderizza_pagina(indice)
        self.finestra.formato_testo_predefinito = (size, colore, stile)
        self._testo_cambiato("✏️ Formato del testo cambiato")

    def _elimina_testo(self, indice: int, info: dict):
        self._registra_annulla([indice], "testo eliminato")
        self._rimuovi_testo(indice, info["rect"])
        self._rirenderizza_pagina(indice)
        self._testo_cambiato("✏️ Testo eliminato")

    @staticmethod
    def _paragrafo_a_y(info: dict, y: float) -> int:
        """Indice del paragrafo che si trova all'altezza y (coordinate PDF) del testo"""
        r = info["rect"]
        righe = _impagina_testo(_testo_per_helv(info["testo"]), info["size"],
                                r.width - 2 * PAD_TESTO, _fontname_testo(info["stile"]))
        k = int((y - r.y0) / (INTERLINEA_TESTO * info["size"]))
        return righe[max(0, min(len(righe) - 1, k))][1]

    def _menu_testo_aggiunto(self, indice: int, info: dict, pos: QPoint, y_pdf: float = 0.0):
        """Tasto destro su un testo aggiunto: modifica, copia, formato, allineamento, elimina"""
        menu = QMenu(self)
        a_mod = menu.addAction("✏️ Modifica testo")
        a_copia = menu.addAction("📋 Copia testo")
        a_incolla = menu.addAction("📥 Incolla in fondo al testo")
        a_incolla.setEnabled(bool(QApplication.clipboard().text().strip()))
        menu.addSeparator()
        mappa = aggiungi_voci_formato_testo(menu, info["size"], info["colore"], info["stile"])
        menu.addSeparator()
        par = self._paragrafo_a_y(info, y_pdf)
        mappa.update(aggiungi_voci_allineamento(
            menu, info["allin"][par], "↔ Allineamento del paragrafo", "allin_par"))
        mappa.update(aggiungi_voci_allineamento(
            menu, "", "↔ Allineamento di tutto il testo", "allin_tutto"))
        menu.addSeparator()
        a_el = menu.addAction("🗑️ Elimina testo")
        scelta = menu.exec_(self.canvas.mapToGlobal(pos))
        if scelta is None:
            return
        if scelta in mappa and mappa[scelta][0] in ("allin_par", "allin_tutto"):
            tipo, lettera = mappa[scelta]
            lista = list(info["allin"])
            if tipo == "allin_par":
                lista[par] = lettera
            else:
                lista = [lettera] * len(lista)
            self._riformatta_testo(indice, info, info["size"], info["colore"], info["stile"],
                                   "".join(lista))
        elif scelta is a_copia:
            QApplication.clipboard().setText(info["testo"])
            self.mostra_messaggio_temporaneo("📋 Testo copiato negli appunti")
        elif scelta is a_incolla:
            nuovo = dict(info)
            nuovo["testo"] = (info["testo"].rstrip("\n") + "\n" if info["testo"] else "") \
                + QApplication.clipboard().text().strip("\n")
            self.modifica_testo(indice, nuovo, originale=info)
        elif scelta is a_mod:
            self.modifica_testo(indice, info)
        elif scelta is a_el:
            self._elimina_testo(indice, info)
        elif scelta in mappa:
            nuovo = applica_scelta_formato(self, mappa[scelta], info["size"], info["colore"], info["stile"])
            if nuovo:
                self._riformatta_testo(indice, info, *nuovo)

    def guida_da_tastiera(self, passo: int) -> bool:
        """Freccia su/giu' con la guida attiva: sposta la guida di una riga"""
        if (self.documento is None or not self.finestra.guida_attiva
                or self.btn_testo.isChecked()):
            return False
        return self.canvas.sposta_guida(passo)

    @property
    def tratto_libero(self) -> bool:
        return getattr(self.finestra, "tratto_modo", "dritto") == "libero"

    def _scegli_tratto(self, chiave: str):
        self.finestra.imposta_tratto_modo(chiave)
        self.btn_evidenziatore.setChecked(True)

    def aggiorna_menu_tratto(self):
        modo = getattr(self.finestra, "tratto_modo", Config.TRATTO_MODO_DEFAULT)
        for chiave, a in self._azioni_tratto.items():
            a.setChecked(chiave == modo)
        self.btn_tratto.setText("✍ Tratto" + (" ●" if modo == "libero" else
                                              " ▁" if modo == "sottolinea" else
                                              " ➤" if modo == "freccia" else
                                              " ↗" if modo == "freccia_multi" else
                                              " ▭" if modo == "rettangolo" else
                                              " ◯" if modo == "cerchio" else ""))
        if hasattr(self, "btn_colore_sott"):
            self.btn_colore_sott.setVisible(modo in Config.TRATTO_MODI_LINEA)

    def aggiorna_pulsante_schermo_intero(self):
        attivo = bool(getattr(self.finestra, "_schermo_intero", False))
        self.btn_schermo_intero.setText("⛶ Esci (Esc)" if attivo else "⛶ Schermo intero")

    def aggiorna_menu_guida(self):
        modo = getattr(self.finestra, "guida_modo", "off")
        for chiave, a in self._azioni_guida.items():
            a.setChecked(chiave == modo)
        self.btn_guida.setText("👁 Guida" + ("" if modo == "off" else " ●"))

    @staticmethod
    def _icona_colore_evidenziatore(chiave: str) -> QIcon:
        """Quadratino del colore (diviso sopra/sotto per i colori bicolore)"""
        pm = QPixmap(16, 16)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        if colore_bicolore(chiave):
            p.fillRect(0, 0, 16, 8, info_colore(chiave + "#alto")["schermo"])
            p.fillRect(0, 8, 16, 8, info_colore(chiave + "#basso")["schermo"])
        else:
            p.fillRect(0, 0, 16, 16, info_colore(chiave)["schermo"])
        p.setPen(QColor("#555555"))
        p.drawRect(0, 0, 15, 15)
        p.end()
        return QIcon(pm)

    def _scegli_colore_evidenziatore(self, chiave: str):
        self.finestra.imposta_colore(chiave)
        self.btn_evidenziatore.setChecked(True)

    def _aggiorna_pulsanti_colore(self):
        """Segna nel menu dell'evidenziatore il colore in uso"""
        azioni = getattr(self, "_azioni_colore_ev", None)
        if not azioni:
            return
        for chiave, a in azioni.items():
            a.setChecked(chiave == self.colore_evidenziazione)
        corrente = self.colore_evidenziazione
        if corrente in azioni:
            self.btn_evidenziatore.setIcon(self._icona_colore_evidenziatore(corrente))
            nome = Config.COLORI_EVIDENZIAZIONE[corrente]["nome"].lower()
            self.btn_evidenziatore.setToolTip(
                self._tooltip_evidenziatore + f"\n\nColore attuale: {nome}. "
                "Clicca il pulsante per scegliere il colore o attivare/disattivare l'evidenziatore.")

    # ------------------------------------------------------------------
    # Interfaccia
    # ------------------------------------------------------------------
    def init_ui(self):
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, 6, 0, 0)
        layout.setSpacing(8)
        self._layout_viewer = layout

        barra = QHBoxLayout()
        barra.addStretch()

        self.btn_zoom_meno = QPushButton("➖")
        self.btn_zoom_meno.clicked.connect(lambda: self.cambia_zoom(-Config.ZOOM_PASSO))
        self.label_zoom = QLabel("—" if self.adatta_larghezza else f"{self.zoom}%")
        self.label_zoom.setAlignment(Qt.AlignCenter)
        self.label_zoom.setMinimumWidth(55)
        self.btn_zoom_piu = QPushButton("➕")
        self.btn_zoom_piu.clicked.connect(lambda: self.cambia_zoom(Config.ZOOM_PASSO))
        barra.addWidget(self.btn_zoom_meno)
        barra.addWidget(self.label_zoom)
        barra.addWidget(self.btn_zoom_piu)

        self.btn_adatta = QPushButton("↔ Larghezza")
        self.btn_adatta.setCheckable(True)
        self.btn_adatta.setChecked(self.adatta_larghezza)
        self.btn_adatta.setToolTip(
            "Adatta il PDF alla larghezza della finestra e lo mantiene adattato "
            "quando la finestra viene ridimensionata")
        self.btn_adatta.clicked.connect(self.imposta_adatta_larghezza)
        barra.addWidget(self.btn_adatta)

        self.btn_evidenziatore = QPushButton("🖍 Evidenziatore")
        self.btn_evidenziatore.setCheckable(True)
        self.btn_evidenziatore.setToolTip(
            "Evidenziatore: trascina sul documento come con un pennarello. La riga e' "
            "dritta (orizzontale o verticale a seconda della direzione del mouse), oppure a "
            "mano libera scegliendo il modo dal menu «Tratto». Il testo evidenziato si aggiunge "
            "sempre alla stessa voce della raccolta; tieni premuto Maiusc mentre evidenzi per "
            "creare una nuova voce. Sulle pagine senza testo (scansioni) il trascinamento seleziona invece un rettangolo, copiabile come immagine.")
        self.btn_evidenziatore.toggled.connect(
            lambda on: self.canvas.setCursor(Qt.CrossCursor if on else Qt.ArrowCursor))
        self._tooltip_evidenziatore = self.btn_evidenziatore.toolTip()
        # Menu a discesa: attiva/disattiva l'evidenziatore e sceglie il colore
        menu_ev = QMenu(self.btn_evidenziatore)
        self._azione_ev_attivo = menu_ev.addAction("🖍 Evidenziatore attivo")
        self._azione_ev_attivo.setCheckable(True)
        self._azione_ev_attivo.triggered.connect(
            lambda on: self.btn_evidenziatore.setChecked(bool(on)))
        self.btn_evidenziatore.toggled.connect(self._azione_ev_attivo.setChecked)
        menu_ev.addSeparator()
        self._azioni_colore_ev = {}
        for chiave, dati in Config.COLORI_EVIDENZIAZIONE.items():
            a = menu_ev.addAction(self._icona_colore_evidenziatore(chiave), dati["nome"])
            a.setCheckable(True)
            a.setToolTip(f"Evidenzia in {dati['nome'].lower()}")
            a.triggered.connect(lambda _=False, k=chiave: self._scegli_colore_evidenziatore(k))
            self._azioni_colore_ev[chiave] = a
        self.btn_evidenziatore.setMenu(menu_ev)
        barra.addWidget(self.btn_evidenziatore)
        self._aggiorna_pulsanti_colore()

        self.btn_tratto = QPushButton("✍ Tratto")
        self.btn_tratto.setToolTip(
            "Sceglie lo strumento del pennarello: linea dritta (come col righello) oppure "
            "mano libera. La scelta attiva anche l'evidenziatore.")
        menu_tratto = QMenu(self.btn_tratto)
        self._azioni_tratto = {}
        for chiave, nome in Config.TRATTO_MODI:
            a = menu_tratto.addAction(nome)
            a.setCheckable(True)
            a.triggered.connect(lambda _=False, k=chiave: self._scegli_tratto(k))
            self._azioni_tratto[chiave] = a
        self.btn_tratto.setMenu(menu_tratto)
        barra.addWidget(self.btn_tratto)
        self.aggiorna_menu_tratto()

        self.btn_colore_sott = QPushButton("")
        self.btn_colore_sott.setToolTip("Colore della sottolineatura e della freccia (si sceglie lo strumento dal menu «Tratto»)")
        self.btn_colore_sott.setFixedWidth(44)
        menu_sott = QMenu(self.btn_colore_sott)
        for chiave, dati in Config.COLORI_SOTTOLINEATURA.items():
            pm = QPixmap(14, 14)
            pm.fill(dati["colore"])
            a = menu_sott.addAction(QIcon(pm), dati["nome"])
            a.triggered.connect(lambda _=False, k=chiave: self._scegli_colore_sott(k))
        self.btn_colore_sott.setMenu(menu_sott)
        barra.addWidget(self.btn_colore_sott)
        self.aggiorna_pulsante_colore_sott()
        self.aggiorna_menu_tratto()

        # Strumento "T Testo": disponibile solo nell'anteprima dell'esportazione
        self.btn_testo = QPushButton("T Testo")
        self.btn_testo.setCheckable(True)
        self.btn_testo.setToolTip(
            "Aggiungi testo: clicca sulla pagina nel punto dove vuoi scrivere e scrivi "
            "direttamente (Invio = a capo). Trascina i bordi della casella per ridimensionarla. "
            "Clicca fuori per confermare. Tasto destro: dimensione, colore, grassetto, corsivo, "
            "sottolineato, allineamento (sinistra, centro, destra, giustificato) per paragrafo.")
        self.btn_testo.toggled.connect(self._testo_attivato)
        self.btn_evidenziatore.toggled.connect(
            lambda on: self.btn_testo.setChecked(False) if on else None)
        barra.addWidget(self.btn_testo)
        if not getattr(self.finestra, "consente_testo", False):
            self.btn_testo.hide()

        # Menu «Atti»: numerazione/timbro delle pagine e omissis (oscuramento definitivo)
        self.omissis = {}           # {indice pagina: [fitz.Rect]} (solo in memoria)
        self.btn_atti = QPushButton("📑 Atti")
        self.btn_atti.setToolTip(
            "Strumenti per gli atti: numera o timbra le pagine, oscura parti con gli omissis "
            "(il testo sotto viene eliminato davvero nella copia salvata a parte)")
        menu_atti = QMenu(self.btn_atti)
        self.act_annulla = menu_atti.addAction("↩ Annulla  (Ctrl+Z)")
        self.act_annulla.triggered.connect(lambda: self.annulla_modifica(False))
        self.act_ripristina = menu_atti.addAction("↪ Ripristina  (Ctrl+Y)")
        self.act_ripristina.triggered.connect(lambda: self.annulla_modifica(True))
        menu_atti.aboutToShow.connect(self._aggiorna_menu_annulla)
        menu_atti.addSeparator()
        menu_atti.addAction("🔢 Numera / timbra le pagine…").triggered.connect(self.timbra_pagine)
        menu_atti.addSeparator()
        self.act_omissis = menu_atti.addAction("⬛ Omissis: disegna rettangoli")
        self.act_omissis.setCheckable(True)
        self.act_omissis.toggled.connect(self._omissis_attivato)
        menu_atti.addAction("🔎 Omissis: oscura il testo…").triggered.connect(self.omissis_cerca_testo)
        menu_atti.addAction("🆔 Omissis: oscura codici fiscali e IBAN").triggered.connect(
            self.omissis_cerca_dati_personali)
        menu_atti.addSeparator()
        menu_atti.addAction("↩ Togli gli omissis della pagina corrente").triggered.connect(
            lambda: self.omissis_togli_pagina(self._pagina_corrente_stimata()))
        menu_atti.addAction("↩ Togli tutti gli omissis").triggered.connect(self.omissis_togli_tutti)
        menu_atti.addSeparator()
        menu_atti.addAction("💾 Salva copia con omissis applicati…").triggered.connect(
            self.omissis_salva_copia)
        self.btn_atti.setMenu(menu_atti)
        barra.addWidget(self.btn_atti)
        self.btn_testo.toggled.connect(lambda on: self.act_omissis.setChecked(False) if on else None)
        self.btn_evidenziatore.toggled.connect(lambda on: self.act_omissis.setChecked(False) if on else None)
        if not getattr(self.finestra, "consente_testo", False):
            self.btn_atti.hide()

        self.btn_guida = QPushButton("👁 Guida")
        self.btn_guida.setToolTip(
            "Guida di lettura: indica il rigo sotto il cursore con due frecce ai suoi lati "
            "e/o una fascia violetta, cosi' gli occhi restano sul rigo che stai leggendo. "
            "Ctrl+G = attiva/disattiva. Con la guida attiva, le frecce ▲/▼ la spostano di "
            "una riga alla volta, ovunque sia il mouse e senza dover cliccare sul documento "
            "(il mouse sulla pagina o la rotella ne riprendono il controllo).")
        menu_guida = QMenu(self.btn_guida)
        self._azioni_guida = {}
        for chiave, nome in Config.GUIDA_MODI:
            a = menu_guida.addAction(nome)
            a.setCheckable(True)
            a.triggered.connect(lambda _=False, k=chiave: self.finestra.imposta_guida_modo(k))
            self._azioni_guida[chiave] = a
        self.btn_guida.setMenu(menu_guida)
        barra.addWidget(self.btn_guida)
        self.aggiorna_menu_guida()

        # Scelta del colore di evidenziazione (vale per selezione di testo e pennarello)
        # (i colori stanno nel menu a discesa del pulsante Evidenziatore, vedi sotto)

        barra.addStretch()

        self.btn_nav_indietro = QPushButton("↶")
        self.btn_nav_indietro.setToolTip(
            "Torna alla posizione da cui hai cliccato un collegamento (Alt+←, o tasto "
            "indietro del mouse)")
        self.btn_nav_indietro.clicked.connect(self.naviga_indietro)
        self.btn_nav_avanti = QPushButton("↷")
        self.btn_nav_avanti.setToolTip(
            "Rivai avanti, dopo essere tornato indietro (Alt+→, o tasto avanti del mouse)")
        self.btn_nav_avanti.clicked.connect(self.naviga_avanti)
        barra.addWidget(self.btn_nav_indietro)
        barra.addWidget(self.btn_nav_avanti)

        self.btn_schermo_intero = QPushButton("⛶ Schermo intero")
        self.btn_schermo_intero.setToolTip(
            "Lettura a schermo intero (F11; Esc per uscire). Restano visibili solo i documenti, "
            "anche affiancati se la finestra e' divisa, con questa barra: si puo' continuare a "
            "evidenziare, e le evidenziazioni finiscono nella raccolta, che ricompare all'uscita.")
        self.btn_schermo_intero.clicked.connect(self.finestra.commuta_schermo_intero)
        barra.addWidget(self.btn_schermo_intero)
        self.btn_sfondo = QPushButton("🎨 Sfondo")
        self.btn_sfondo.setToolTip(
            "Colore dello spazio attorno al documento a schermo intero: nero per concentrarsi, "
            "seppia per una lettura piu' calda e riposante (si cambia anche col tasto destro "
            "a schermo intero).")
        menu_sfondo = QMenu(self.btn_sfondo)
        self._azioni_sfondo = {}
        for chiave, dati in Config.SFONDI_SCHERMO_INTERO.items():
            pm = QPixmap(14, 14)
            pm.fill(dati["colore"] if dati["colore"] is not None else QColor(200, 200, 200))
            a = menu_sfondo.addAction(QIcon(pm), dati["nome"])
            a.setCheckable(True)
            a.triggered.connect(lambda _=False, k=chiave: self.finestra.imposta_sfondo_schermo_intero(k))
            self._azioni_sfondo[chiave] = a
        self.btn_sfondo.setMenu(menu_sfondo)
        barra.addWidget(self.btn_sfondo)
        self.aggiorna_menu_sfondo()
        self.aggiorna_pulsante_schermo_intero()

        self.btn_pagina_inizio = QPushButton("⏮ Inizio pagina")
        self.btn_pagina_inizio.setToolTip("Vai alla prima pagina del documento")
        self.btn_pagina_inizio.clicked.connect(self.pagina_inizio)
        self.btn_pagina_prec = QPushButton("◀ Pagina")
        self.btn_pagina_prec.clicked.connect(self.pagina_precedente)
        self.btn_pagina_succ = QPushButton("Pagina ▶")
        self.btn_pagina_succ.clicked.connect(self.pagina_successiva)
        self.btn_pagina_fine = QPushButton("Fine pagina ⏭")
        self.btn_pagina_fine.setToolTip("Vai all'ultima pagina del documento")
        self.btn_pagina_fine.clicked.connect(self.pagina_fine)
        barra.addWidget(self.btn_pagina_inizio)
        barra.addWidget(self.btn_pagina_prec)
        barra.addWidget(self.btn_pagina_succ)
        barra.addWidget(self.btn_pagina_fine)

        # La barra e' in un'area scorrevole in orizzontale: cosi' il visualizzatore puo'
        # restringersi (divisione della finestra) senza imporre una larghezza minima enorme
        barra_w = QWidget()
        barra_w.setLayout(barra)
        barra.setContentsMargins(0, 0, 0, 0)
        self.area_barra = QScrollArea()
        self.area_barra.setWidget(barra_w)
        self.area_barra.setWidgetResizable(True)
        self.area_barra.setFrameShape(QFrame.NoFrame)
        self.area_barra.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.area_barra.setHorizontalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        self.area_barra.setFixedHeight(barra_w.sizeHint().height() + 10)
        self.area_barra.setStyleSheet(
            "QScrollBar:horizontal { height: 6px; background: transparent; }"
            "QScrollBar::handle:horizontal { background: palette(mid); border-radius: 3px;"
            " min-width: 24px; }"
            "QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal { width: 0; }")
        layout.addWidget(self.area_barra)

        self.scroll = AreaScorrimentoPDF(self)
        self.scroll.setWidgetResizable(False)
        self.scroll.setAlignment(Qt.AlignHCenter)
        # Barra verticale sempre visibile: cosi' la larghezza utile non cambia
        # quando compare/scompare e l'adattamento alla larghezza non oscilla
        self.scroll.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOn)
        self.canvas = CanvasPDF(self)
        self.scroll.setWidget(self.canvas)
        self.scroll.viewport().installEventFilter(self)
        layout.addWidget(self.scroll)

        self.scroll.verticalScrollBar().valueChanged.connect(self.aggiorna_indicatore_pagina)
        self.scroll.verticalScrollBar().rangeChanged.connect(self.aggiorna_indicatore_pagina)
        self.scroll.verticalScrollBar().valueChanged.connect(self._assicura_pagine_visibili)
        self.scroll.verticalScrollBar().valueChanged.connect(
            lambda _v: self.canvas.aggiorna_guida_da_cursore())

        self.label_stato = QLabel(
            "Seleziona il testo con il mouse, poi tasto destro per raccoglierlo."
        )
        self.label_stato.setStyleSheet(
            "color:#17365d; background-color:#e8f1fb; "
            "border:1px solid #7aa7d9; border-radius:4px; "
            "padding:6px 9px; font-size:13px; font-weight:700;"
        )
        self.label_stato.setWordWrap(True)
        layout.addWidget(self.label_stato)

        self._aggiorna_stato_pulsanti()
        # Un documento aperto mentre si e' a schermo intero nasce gia' senza barre
        self.imposta_modalita_schermo_intero(bool(getattr(self.finestra, "_schermo_intero", False)))

    def aggiorna_menu_sfondo(self):
        scelto = getattr(self.finestra, "sfondo_schermo_intero", Config.SFONDO_SCHERMO_INTERO_DEFAULT)
        for chiave, a in getattr(self, "_azioni_sfondo", {}).items():
            a.setChecked(chiave == scelto)

    def aggiorna_sfondo_schermo_intero(self):
        """A schermo intero colora lo spazio attorno alle pagine; altrimenti ripristina il tema"""
        scelto = getattr(self.finestra, "sfondo_schermo_intero", Config.SFONDO_SCHERMO_INTERO_DEFAULT)
        colore = Config.SFONDI_SCHERMO_INTERO.get(scelto, {}).get("colore")
        if getattr(self.finestra, "_schermo_intero", False) and colore is not None:
            self.canvas.sfondo = QColor(colore)
            pal = self.scroll.viewport().palette()
            pal.setColor(QPalette.Window, colore)
            pal.setColor(QPalette.Base, colore)
            self.scroll.viewport().setPalette(pal)
            self.scroll.viewport().setAutoFillBackground(True)
            self.setAutoFillBackground(True)
            pv = self.palette()
            pv.setColor(QPalette.Window, colore)
            self.setPalette(pv)
        else:
            self.canvas.sfondo = None
            self.scroll.viewport().setPalette(QPalette())
            self.scroll.viewport().setAutoFillBackground(False)
            self.setPalette(QPalette())
            self.setAutoFillBackground(False)
        self.canvas.update()

    def imposta_modalita_schermo_intero(self, attivo: bool):
        """A schermo intero del documento restano solo le pagine: niente barra degli
        strumenti, riga di stato, margini ne' barra di scorrimento (si scorre con
        rotella e tastiera). I comandi utili sono nel menu del tasto destro."""
        self.area_barra.setVisible(not attivo)
        self.label_stato.setVisible(not attivo)
        if attivo:
            self._layout_viewer.setContentsMargins(0, 0, 0, 0)
            self._layout_viewer.setSpacing(0)
            self.scroll.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            self._crea_barra_overlay()
            self._timer_barra.start()
        else:
            if getattr(self, "_timer_barra", None) is not None:
                self._timer_barra.stop()
                self._barra_overlay.hide()
            self._layout_viewer.setContentsMargins(0, 6, 0, 0)
            self._layout_viewer.setSpacing(8)
            self.scroll.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOn)
        self.aggiorna_sfondo_schermo_intero()

    # --- Barra di scorrimento a comparsa (solo a schermo intero) ---------
    ZONA_BARRA_PX = 22      # fascia al bordo destro in cui il mouse fa comparire la barra
    LARGHEZZA_BARRA_PX = 14

    def _crea_barra_overlay(self):
        """Barra verticale sovrapposta al bordo destro, sincronizzata con quella vera
        (nascosta): non sottrae spazio alla pagina e compare solo col mouse in quella zona"""
        if getattr(self, "_barra_overlay", None) is not None:
            return
        reale = self.scroll.verticalScrollBar()
        barra = QScrollBar(Qt.Vertical, self.scroll)
        barra.hide()
        self._barra_overlay = barra

        def da_reale(*_):
            barra.blockSignals(True)
            barra.setRange(reale.minimum(), reale.maximum())
            barra.setPageStep(reale.pageStep())
            barra.setSingleStep(reale.singleStep())
            barra.setValue(reale.value())
            barra.blockSignals(False)

        reale.rangeChanged.connect(da_reale)
        reale.valueChanged.connect(da_reale)
        barra.valueChanged.connect(reale.setValue)
        self._barra_da_reale = da_reale
        self._timer_barra = QTimer(self)
        self._timer_barra.setInterval(80)
        self._timer_barra.timeout.connect(self._controlla_barra_overlay)

    def _controlla_barra_overlay(self):
        barra = self._barra_overlay
        vp = self.scroll.viewport()
        if not self.isVisible():
            barra.hide()
            return
        p = vp.mapFromGlobal(QCursor.pos())
        nella_fascia = (0 <= p.y() < vp.height()
                        and vp.width() - self.ZONA_BARRA_PX <= p.x() <= vp.width() + 2)
        # resta visibile mentre la si trascina, anche se il mouse esce dalla fascia
        if barra.isSliderDown() or (nella_fascia and self.window().isActiveWindow()):
            self._barra_da_reale()
            if barra.maximum() <= barra.minimum():
                barra.hide()
                return
            barra.setGeometry(vp.x() + vp.width() - self.LARGHEZZA_BARRA_PX, vp.y(),
                              self.LARGHEZZA_BARRA_PX, vp.height())
            if not barra.isVisible():
                barra.show()
            barra.raise_()
        else:
            barra.hide()

    def _aggiorna_stato_pulsanti(self):
        ha_documento = self.documento is not None
        self.btn_zoom_meno.setEnabled(ha_documento)
        self.btn_zoom_piu.setEnabled(ha_documento)
        self.btn_adatta.setEnabled(ha_documento)
        self.btn_pagina_prec.setEnabled(ha_documento)
        self.btn_pagina_succ.setEnabled(ha_documento)
        self.btn_nav_indietro.setEnabled(ha_documento and self.finestra.nav_disponibile(-1))
        self.btn_nav_avanti.setEnabled(ha_documento and self.finestra.nav_disponibile(1))

    def eventFilter(self, oggetto, evento):
        # Il viewport dell'area di scorrimento conosce la larghezza realmente
        # disponibile: a ogni suo ridimensionamento si riadatta lo zoom
        if (oggetto is self.scroll.viewport() and evento.type() == QEvent.Resize
                and self.adatta_larghezza):
            self._applica_adatta_larghezza()
        return super().eventFilter(oggetto, evento)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        # Ridimensionare la finestra puo' rendere visibili nuove pagine
        # (viewport piu' alto): assicura che vengano renderizzate
        QTimer.singleShot(0, self._assicura_pagine_visibili)

    def showEvent(self, event):
        super().showEvent(event)
        # Un tab in background non riceve i ridimensionamenti della finestra:
        # quando torna visibile si riallinea larghezza e pagine da disegnare
        QTimer.singleShot(0, self._applica_adatta_larghezza)
        QTimer.singleShot(0, self._assicura_pagine_visibili)

    # ------------------------------------------------------------------
    # Apertura file
    # ------------------------------------------------------------------
    def carica_pdf(self, percorso: str) -> bool:
        """Apre il PDF in questo visualizzatore. True se riuscito."""
        try:
            nuovo_documento = fitz.open(percorso)
        except Exception as e:
            QMessageBox.critical(self, "Errore", f"Impossibile aprire il file:\n\n{e}")
            return False

        self._coda_rendering = []
        if self.documento is not None:
            self.documento.close()

        self.documento = nuovo_documento
        self._rotazioni_originali = [self.documento[i].rotation for i in range(self.documento.page_count)]
        self.canvas.rotazione_gradi = 0
        self.percorso_corrente = percorso

        self.zoom = Config.ZOOM_DEFAULT
        self.adatta_larghezza = Config.ADATTA_LARGHEZZA_DEFAULT
        self.btn_adatta.setChecked(self.adatta_larghezza)

        self._prepara_pagine_documento()
        self._aggiorna_stato_pulsanti()

        nome = self.nome_visualizzato or Path(percorso).name
        self._nome_stato_documento = nome
        self._testo_stato_base = (
            f"{nome} — Pagina 1 di {self.documento.page_count}"
        )
        self.label_stato.setText(self._testo_stato_base)
        return True

    def chiudi(self):
        """Libera risorse: da chiamare quando il tab viene chiuso"""
        lettura = getattr(self.finestra, "lettura_vocale", None)
        if lettura is not None:
            lettura.documento_chiuso(self)
        self._timer_rendering.stop()
        self._coda_rendering = []
        self.canvas.chiudi_editor_testo(False, silenzioso=True)
        self.canvas.pagine = []
        if self.documento is not None:
            self.documento.close()
            self.documento = None

    # ------------------------------------------------------------------
    # Rendering pagine (pigro: solo le pagine visibili vengono
    # effettivamente renderizzate, non l'intero documento in un colpo
    # solo - è questo che rende l'apertura file e lo zoom veloci anche
    # su documenti con molte pagine)
    # ------------------------------------------------------------------
    def _prepara_pagine_documento(self):
        """
        Prepara i soli metadati (dimensioni) di ogni pagina: operazione
        praticamente istantanea, perché non renderizza alcun pixel.
        """
        if not self.documento:
            return

        pagine_info = []
        for i in range(self.documento.page_count):
            rect = self.documento[i].rect
            pagine_info.append(PaginaRenderizzata(i, rect.width, rect.height))

        self._larghezza_max_pt = max((p.larghezza_pt for p in pagine_info), default=1.0)
        if self.adatta_larghezza:
            zoom = self._zoom_adatta_larghezza()
            if zoom is not None:
                self.zoom = zoom
        self.label_zoom.setText(f"{round(self.zoom)}%")

        self.canvas.imposta_pagine(pagine_info, self.zoom / 100.0)
        self._assicura_pagine_visibili()
        self.aggiorna_indicatore_pagina()

    def _renderizza_pagina(self, pagina_info: PaginaRenderizzata, scala: float):
        """Renderizza (o ri-renderizza, se lo zoom e' cambiato) una singola
        pagina direttamente alla risoluzione dello schermo."""
        dpr = max(1.0, self.devicePixelRatioF())
        # Renderizza prima la pagina non ruotata; la rotazione arbitraria viene
        # applicata al pixmap, così sono possibili anche angoli di 45° e 135°.
        w_px = max(1, round(pagina_info.larghezza_pt * scala * dpr))
        h_px = max(1, round(pagina_info.altezza_pt * scala * dpr))
        ss = max(1.0, Config.SUPERCAMPIONAMENTO)

        matrice = fitz.Matrix(
            w_px * ss / pagina_info.larghezza_pt,
            h_px * ss / pagina_info.altezza_pt,
        )
        pagina_fitz = self.documento[pagina_info.indice]
        with nascondi_annotazioni_app(pagina_fitz):
            pix = pagina_fitz.get_pixmap(matrix=matrice, colorspace=fitz.csRGB, alpha=False)

        dati = pix.samples  # deve restare vivo finche' QImage/QPixmap lo leggono
        immagine = QImage(dati, pix.width, pix.height, pix.stride, QImage.Format_RGB888)
        if ss > 1.0 or immagine.width() != w_px or immagine.height() != h_px:
            immagine = immagine.scaled(w_px, h_px, Qt.IgnoreAspectRatio, Qt.SmoothTransformation)
        qpix = QPixmap.fromImage(immagine)
        angolo = self.canvas.rotazione_gradi % 360
        if angolo:
            trasformazione = QTransform()
            trasformazione.rotate(angolo)
            qpix = qpix.transformed(trasformazione, Qt.SmoothTransformation)
        pagina_info.pixmap = qpix
        pagina_info.scala_renderizzata = scala

    def _assicura_pagine_visibili(self, *_):
        """
        Decide quali pagine servono (quelle visibili piu' un margine) e
        le mette in coda; NON renderizza nulla direttamente.
        """
        if not self.documento or not self.canvas.pagine:
            self._coda_rendering = []
            return

        canvas = self.canvas
        scala = canvas.scala
        y_vista = self.scroll.verticalScrollBar().value()
        altezza_vista = self.scroll.viewport().height()
        margine = int(altezza_vista * Config.MARGINE_PRECARICAMENTO)

        prima = canvas.indice_pagina_a_y(max(0, y_vista - margine))
        ultima = canvas.indice_pagina_a_y(y_vista + altezza_vista + margine)
        self._finestra_visibile = (prima, ultima)
        centro = y_vista + altezza_vista / 2

        da_fare = []
        for i in range(prima, ultima + 1):
            pagina = canvas.pagine[i]
            if pagina.pixmap is not None and pagina.scala_renderizzata == scala:
                continue  # gia' pronta alla scala corrente
            top = canvas.offset_y_pagina(i)
            altezza = canvas.dimensioni_logiche(pagina)[1]
            visibile = top < y_vista + altezza_vista and top + altezza > y_vista
            da_fare.append((0 if visibile else 1, abs(top + altezza / 2 - centro), i))

        da_fare.sort()
        self._coda_rendering = [i for _, _, i in da_fare]
        if self._coda_rendering and not self._timer_rendering.isActive():
            self._timer_rendering.start(0)

    def _renderizza_prossima(self):
        """Renderizza una sola pagina dalla coda, poi cede il controllo
        all'interfaccia e si ripianifica se c'e' ancora lavoro"""
        if not self.documento:
            self._coda_rendering = []
            return
        scala = self.canvas.scala
        while self._coda_rendering:
            indice = self._coda_rendering.pop(0)
            if indice >= len(self.canvas.pagine):
                continue
            pagina = self.canvas.pagine[indice]
            if pagina.pixmap is not None and pagina.scala_renderizzata == scala:
                continue
            self._renderizza_pagina(pagina, scala)
            self.canvas.aggiorna_area_pagina(indice)
            self._libera_memoria()
            break
        if self._coda_rendering:
            self._timer_rendering.start(0)

    def _libera_memoria(self):
        """Tiene i pixmap di questo PDF sotto il tetto di memoria scartando
        quelli piu' lontani dalla zona visibile"""
        # Il tetto e' diviso tra i tab aperti, cosi' il totale resta contenuto
        n_tab = max(1, self.finestra.numero_tab())
        limite = (Config.CACHE_MAX_MB * 1024 * 1024) // n_tab
        totale = 0
        presenti = []
        for p in self.canvas.pagine:
            if p.pixmap is not None:
                byte = p.pixmap.width() * p.pixmap.height() * 4
                totale += byte
                presenti.append((p.indice, byte))
        if totale <= limite:
            return
        prima, ultima = self._finestra_visibile
        centro = (prima + ultima) / 2
        presenti.sort(key=lambda t: abs(t[0] - centro), reverse=True)
        for indice, byte in presenti:
            if totale <= limite * 0.8:
                break
            if prima <= indice <= ultima:
                continue
            self.canvas.pagine[indice].pixmap = None
            totale -= byte

    def _zoom_adatta_larghezza(self) -> Optional[float]:
        """Zoom (in %) per cui la pagina piu' larga occupa tutta la larghezza
        utile della finestra. None se la finestra non ha ancora una misura valida."""
        disponibile = self.scroll.viewport().width() - Config.MARGINE_ADATTAMENTO_PX
        if disponibile < 50:
            return None
        zoom = disponibile / self._larghezza_max_pt * 100.0
        return max(Config.ZOOM_MIN, min(Config.ZOOM_MAX, zoom))

    def _applica_adatta_larghezza(self):
        if not (self.adatta_larghezza and self.documento and self.canvas.pagine):
            return
        zoom = self._zoom_adatta_larghezza()
        if zoom is not None:
            self._imposta_zoom(zoom)

    def imposta_adatta_larghezza(self, attivo: bool):
        """Pulsante '↔ Larghezza': attiva/disattiva l'adattamento automatico"""
        self.adatta_larghezza = bool(attivo)
        if attivo:
            self._applica_adatta_larghezza()

    def _imposta_zoom(self, nuovo_zoom: float):
        """Applica un nuovo zoom mantenendo ferma la porzione di documento
        che si sta guardando (stessa pagina, stessa posizione relativa)"""
        nuovo_zoom = max(Config.ZOOM_MIN, min(Config.ZOOM_MAX, nuovo_zoom))
        if abs(nuovo_zoom - self.zoom) < 0.01:
            return

        canvas = self.canvas
        barra = self.scroll.verticalScrollBar()
        ancora = None
        if canvas.pagine:
            y = barra.value()
            i = canvas.indice_pagina_a_y(y)
            altezza = max(1, canvas.dimensioni_logiche(canvas.pagine[i])[1])
            ancora = (i, (y - canvas.offset_y_pagina(i)) / altezza)

        self.zoom = nuovo_zoom
        self.label_zoom.setText(f"{round(self.zoom)}%")
        canvas.imposta_scala(self.zoom / 100.0)

        if ancora:
            i, frazione = ancora
            altezza = canvas.dimensioni_logiche(canvas.pagine[i])[1]
            barra.setValue(int(canvas.offset_y_pagina(i) + frazione * altezza))
        self._assicura_pagine_visibili()
        self.aggiorna_indicatore_pagina()

    def cambia_zoom(self, delta: int):
        if not self.documento:
            return
        # Un clic su ➖/➕ e' una scelta manuale: smette di seguire la finestra
        self.adatta_larghezza = False
        self.btn_adatta.setChecked(False)
        self._imposta_zoom(round(self.zoom) + delta)

    # ------------------------------------------------------------------
    # Navigazione a pagine
    # ------------------------------------------------------------------
    def pagina_inizio(self):
        """Vai alla prima pagina del documento."""
        self._vai_a_pagina(0)

    def pagina_successiva(self):
        self._vai_a_pagina(self._pagina_corrente_stimata() + 1)

    def pagina_precedente(self):
        self._vai_a_pagina(self._pagina_corrente_stimata() - 1)

    def pagina_fine(self):
        """Vai all'ultima pagina del documento."""
        if self.canvas.pagine:
            self._vai_a_pagina(len(self.canvas.pagine) - 1)

    def _pagina_corrente_stimata(self) -> int:
        if not self.canvas.pagine:
            return 0
        return self.canvas.indice_pagina_corrente(self.scroll.verticalScrollBar().value(),
                                                  self.scroll.viewport().height())

    def _vai_a_pagina(self, indice: int):
        if not self.canvas.pagine:
            return
        indice = max(0, min(len(self.canvas.pagine) - 1, indice))
        y = self.canvas.offset_y_pagina(indice)
        self.scroll.verticalScrollBar().setValue(y)

    # ------------------------------------------------------------------
    # Collegamenti (link) del PDF: interni (pagina/destinazione), esterni (URL,
    # e-mail) e verso altri PDF
    # ------------------------------------------------------------------
    def attiva_link(self, link: dict):
        if self.documento is None:
            return
        if link.get("kind") == "collegamento_app":
            self.finestra.segui_collegamento(self, link["frammento"])
            return
        if link.get("kind") == "campo_modulo":
            self.compila_campo_modulo(link["indice"], link["x"], link["y"])
            return
        if link.get("kind") == "riga_modulo":
            self.scrivi_su_riga(link["indice"], link["x"], link["y"], link["y_riga"])
            return
        tipo = link.get("kind")
        uri = str(link.get("uri") or "").strip()
        if tipo == getattr(fitz, "LINK_GOTOR", 5):
            self._apri_pdf_collegato(link)
            return
        if uri and not uri.startswith("#"):
            self._apri_uri(uri)             # indirizzo web / e-mail
            return
        # Tutto il resto e' un collegamento interno: pagina di destinazione, oppure
        # destinazione con nome (che PyMuPDF segnala come LINK_NAMED)
        if self._vai_a_destinazione(link):
            return
        if tipo == getattr(fitz, "LINK_NAMED", 4):
            # azioni predefinite del lettore (pagina successiva, ecc.)
            nome = str(link.get("name") or link.get("nameddest") or "").lower()
            corrente = self._pagina_corrente_stimata()
            azioni = {"nextpage": corrente + 1, "prevpage": corrente - 1,
                      "firstpage": 0, "lastpage": self.documento.page_count - 1}
            if nome in azioni:
                self._vai_a_pagina(azioni[nome])
                return
        self.mostra_messaggio_temporaneo(
            f"Destinazione del collegamento non trovata (tipo {tipo})")

    def scrivi_su_riga(self, indice: int, x: float, y: float, y_riga: float):
        """Clic su una riga del modulo senza campo: si scrive sopra la riga"""
        info = self.info_testo_in(indice, x, y)
        if info is not None:
            self.modifica_testo(indice, info)
            return
        size, colore, stile = self.finestra.formato_testo_predefinito
        self.canvas.avvia_editor_testo(indice, x, max(0.0, y_riga - size * 1.35), "",
                                       size, colore, stile, None)
        self.mostra_messaggio_temporaneo(self.SUGGERIMENTO_TESTO, 8000)

    def _imposta_pulsante(self, campo, acceso: bool):
        """Accende/spegne una casella o un pulsante di scelta scrivendo direttamente lo
        stato nel PDF (campo.update() di PyMuPDF fallisce con nomi di stato come «Sì»)"""
        try:
            nome = campo.on_state()
        except Exception:
            nome = None
        if not isinstance(nome, str) or not nome or nome == "Off":
            nome = "Yes"
        valore = "/" + nome if acceso else "/Off"
        doc = self.documento
        doc.xref_set_key(campo.xref, "AS", valore)
        doc.xref_set_key(campo.xref, "V", valore)
        if campo.field_type == fitz.PDF_WIDGET_TYPE_RADIOBUTTON:
            try:
                doc.xref_set_key(campo.xref, "Parent/V", valore)
            except Exception:
                pass

    def _campo_compilato(self, indice: int):
        self._rirenderizza_pagina(indice)
        if self.percorso_corrente:
            self.finestra._modulo_modificato.add(
                self.finestra._chiave_percorso(self.percorso_corrente))
            self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo("Campo compilato (salva per scriverlo nel PDF)")

    def _applica_testo_campo(self, indice: int, xref: int, nuovo: str):
        try:
            for w in self.documento[indice].widgets():
                if w.xref == xref:
                    if str(w.field_value or "") == nuovo:
                        return
                    w.field_value = nuovo
                    w.update()
                    break
            else:
                return
        except Exception as e:
            QMessageBox.warning(self, "Campo del modulo",
                                f"Impossibile compilare il campo:\n\n{e}")
            return
        self._campo_compilato(indice)

    def compila_campo_modulo(self, indice: int, x: float, y: float):
        """Compila il campo di un modulo PDF che si trova nel punto (coordinate PDF)"""
        if self.documento is None or not (0 <= indice < self.documento.page_count):
            return
        pagina = self.documento[indice]
        punto = fitz.Point(x, y)
        tipi = (fitz.PDF_WIDGET_TYPE_TEXT, fitz.PDF_WIDGET_TYPE_CHECKBOX,
                fitz.PDF_WIDGET_TYPE_RADIOBUTTON, fitz.PDF_WIDGET_TYPE_COMBOBOX,
                fitz.PDF_WIDGET_TYPE_LISTBOX)
        campo = None
        try:
            for w in pagina.widgets():
                if w.field_type in tipi and w.rect.contains(punto):
                    campo = w
                    break
        except Exception:
            campo = None
        if campo is None:
            return
        # Il bit "sola lettura" si ignora: nei moduli INPS lo accende/spegne uno script
        # (in base alla casella scelta) che qui non gira
        nome = campo.field_label or campo.field_name or "Campo"
        if (campo.field_type == fitz.PDF_WIDGET_TYPE_TEXT
                and self.canvas.rotazione_gradi % 360 == 0
                and 0 <= indice < len(self.canvas.pagine)):
            # scrittura direttamente nel campo, senza finestre
            xref = campo.xref
            self.canvas.avvia_editor_campo(
                indice, fitz.Rect(campo.rect), str(campo.field_value or ""),
                bool((campo.field_flags or 0) & 4096),
                float(campo.text_fontsize or 0) or 11.0,
                int(campo.text_maxlen or 0),
                lambda v, i=indice, xr=xref: self._applica_testo_campo(i, xr, v))
            return
        try:
            t = campo.field_type
            if t == fitz.PDF_WIDGET_TYPE_TEXT:
                attuale = str(campo.field_value or "")
                if (campo.field_flags or 0) & 4096:       # testo su piu' righe
                    nuovo, ok = QInputDialog.getMultiLineText(self, "Compila campo", nome, attuale)
                else:
                    nuovo, ok = QInputDialog.getText(
                        self, "Compila campo", nome, QLineEdit.Normal, attuale)
                if not ok or nuovo == attuale:
                    return
                campo.field_value = nuovo
            elif t == fitz.PDF_WIDGET_TYPE_CHECKBOX:
                acceso = campo.field_value not in (False, "Off", "", None, 0)
                self._imposta_pulsante(campo, not acceso)
            elif t == fitz.PDF_WIDGET_TYPE_RADIOBUTTON:
                for w in pagina.widgets():
                    if (w.field_type == t and w.field_name == campo.field_name
                            and w.xref != campo.xref):
                        self.documento.xref_set_key(w.xref, "AS", "/Off")
                self._imposta_pulsante(campo, True)
            else:
                voci = []
                for c in (campo.choice_values or []):
                    voci.append(str(c[-1] if isinstance(c, (list, tuple)) else c))
                if not voci:
                    return
                attuale = str(campo.field_value or "")
                pos = voci.index(attuale) if attuale in voci else 0
                scelta, ok = QInputDialog.getItem(
                    self, "Compila campo", nome, voci, pos, False)
                if not ok or scelta == attuale:
                    return
                campo.field_value = scelta
            if t not in (fitz.PDF_WIDGET_TYPE_CHECKBOX, fitz.PDF_WIDGET_TYPE_RADIOBUTTON):
                campo.update()
        except Exception as e:
            QMessageBox.warning(self, "Campo del modulo",
                                f"Impossibile compilare il campo:\n\n{e}")
            return
        self._campo_compilato(indice)

    def _apri_uri(self, uri: str):
        uri = uri.strip()
        if not uri:
            return
        if uri.lower().startswith("www."):
            uri = "https://" + uri
        url = QUrl(uri)
        # Solo schemi esplicitamente ammessi. I collegamenti esterni richiedono
        # sempre una conferma esplicita prima di essere passati al sistema.
        schemi_ammessi = ("http", "https", "mailto", "ftp", "ftps", "tel")
        if url.isValid() and url.scheme().lower() in schemi_ammessi:
            destinazione = url.toString()
            risposta = QMessageBox.question(
                self, "Conferma apertura collegamento esterno",
                "Il documento contiene un collegamento verso un indirizzo non locale:\n\n"
                f"{destinazione}\n\n"
                "Vuoi consentire l'apertura di questo collegamento?",
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No
            )
            if risposta != QMessageBox.Yes:
                self.mostra_messaggio_temporaneo("Apertura del collegamento rifiutata")
                return
            QDesktopServices.openUrl(url)
            breve = uri if len(uri) <= 80 else uri[:77] + "…"
            self.mostra_messaggio_temporaneo(f"🔗 {breve}")
        else:
            self.mostra_messaggio_temporaneo("Collegamento non aperto (tipo non supportato)")

    def _vai_a_destinazione(self, link: dict) -> bool:
        """Collegamento interno: scorre alla pagina (e alla posizione) di destinazione.
        True se la destinazione e' stata trovata."""
        doc = self.documento
        pagina, punto = -1, None
        # 1) Destinazioni con nome (o "#...") : le risolve MuPDF, che da' anche la
        #    posizione verticale gia' nel sistema di coordinate della pagina
        nomi = []
        for chiave in ("nameddest", "name"):
            if link.get(chiave):
                nomi.append(str(link[chiave]))
        uri = str(link.get("uri") or "")
        if uri.startswith("#"):
            nomi.append(uri[1:])
        for nome in nomi:
            for candidato in dict.fromkeys([nome, unquote(nome)]):
                try:
                    ris = doc.resolve_link("#" + candidato)
                except Exception:
                    ris = None
                if ris and ris[0] is not None and ris[0] >= 0:
                    pagina, punto = ris[0], fitz.Point(ris[1], ris[2])
                    break
            if pagina >= 0:
                break
        # 2) Altrimenti la pagina/posizione indicate direttamente dal collegamento
        if pagina < 0:
            p = link.get("page", -1)
            if p is not None and p >= 0:
                pagina, punto = p, link.get("to")
        if not (0 <= pagina < doc.page_count):
            return False
        y = self.canvas.offset_y_pagina(pagina)
        try:
            if punto is not None and punto.y == punto.y:       # (esclude i NaN)
                altezza_pt = self.canvas.pagine[pagina].altezza_pt
                py = min(max(float(punto.y), 0.0), float(altezza_pt))
                y += max(0, int(py * self.canvas.scala) - 12)
        except Exception:
            pass
        prima = self._posizione_corrente()
        barra = self.scroll.verticalScrollBar()
        vecchio = barra.value()
        barra.setValue(y)
        if barra.value() != vecchio:
            self._registra_salto(prima)
        return True

    # ------------------------------------------------------------------
    # Cronologia dei salti (collegamenti e indice): indietro / avanti
    # ------------------------------------------------------------------
    def _posizione_corrente(self):
        """(indice pagina, frazione di pagina gia' scorsa) di cio' che si vede ora"""
        if not self.canvas.pagine:
            return None
        y = self.scroll.verticalScrollBar().value()
        ip = self.canvas.indice_pagina_corrente(y)
        alt = max(1.0, self.canvas.pagine[ip].altezza_pt * self.canvas.scala)
        return (ip, (y - self.canvas.offset_y_pagina(ip)) / alt)

    def _vai_a_posizione(self, pos):
        ip, frazione = pos
        if not (0 <= ip < len(self.canvas.pagine)):
            return
        alt = self.canvas.pagine[ip].altezza_pt * self.canvas.scala
        self.scroll.verticalScrollBar().setValue(
            int(self.canvas.offset_y_pagina(ip) + frazione * alt))

    def _registra_salto(self, partenza):
        """Ricorda la posizione da cui si e' partiti (cronologia globale della finestra)"""
        self.finestra.registra_salto(self, partenza)

    def naviga_indietro(self):
        self.finestra.naviga_cronologia(-1)

    def naviga_avanti(self):
        self.finestra.naviga_cronologia(1)

    def _apri_pdf_collegato(self, link: dict):
        """Collegamento a un altro PDF: lo apre in un tab (alla pagina indicata)"""
        file = str(link.get("file") or "").strip()
        if not file.lower().endswith(".pdf"):
            self.mostra_messaggio_temporaneo("Collegamento non supportato")
            return
        percorso = Path(file)
        if not percorso.is_absolute() and self.percorso_corrente:
            percorso = Path(self.percorso_corrente).parent / percorso
        if not percorso.exists():
            self.mostra_messaggio_temporaneo(f"File collegato non trovato: {percorso.name}")
            return
        pagina = link.get("page", -1)
        self.finestra.apri_pdf(str(percorso), pagina if pagina and pagina > 0 else None)

    def aggiorna_indicatore_pagina(self, *_args):
        if not self.documento or not self.canvas.pagine:
            return
        indice = self._pagina_corrente_stimata()
        totale = self.documento.page_count
        testo_pagina = f"Pagina {indice + 1} di {totale}"

        # Aggiorna anche la barra inferiore, senza sovrascrivere eventuali
        # messaggi temporanei (che al termine ripristinano questo testo).
        vecchio_testo = getattr(self, "_testo_stato_base", "")
        nome = getattr(self, "_nome_stato_documento", "")
        if nome:
            nuovo_testo = f"{nome} — {testo_pagina}"
            self._testo_stato_base = nuovo_testo
            try:
                if self.label_stato.text() == vecchio_testo:
                    self.label_stato.setText(nuovo_testo)
            except (AttributeError, RuntimeError):
                pass

    # ------------------------------------------------------------------
    # Menu contestuale e raccolta porzioni selezionate
    # ------------------------------------------------------------------
    def mostra_menu_contestuale(self, pos):
        if not self.documento:
            return
        if self.canvas._multi is not None:       # tasto destro = conclude la freccia a piu' segmenti
            self.canvas.termina_multi()
            return

        # Tasto destro su un testo aggiunto a mano: menu di formattazione
        trovato_t = self.canvas.trova_pagina_e_punto_locale(pos)
        if trovato_t is not None and self.canvas.scala > 0:
            info_t = self.info_testo_in(trovato_t[0], trovato_t[1].x() / self.canvas.scala,
                                        trovato_t[1].y() / self.canvas.scala)
            if info_t is not None:
                self._menu_testo_aggiunto(trovato_t[0], info_t, pos,
                                          trovato_t[1].y() / self.canvas.scala)
                return

        selezione = self.canvas.selezione_corrente
        n_frammenti = len(self.finestra.voci_raccolta())

        menu = QMenu(self)

        azione_aggiungi = menu.addAction(
            f"➕ Aggiungi selezione alla raccolta ({n_frammenti} già presenti)"
            if n_frammenti else "➕ Aggiungi selezione alla raccolta"
        )
        azione_aggiungi.setEnabled(selezione is not None)

        # Copia classica negli appunti (per incollare in un'altra applicazione):
        # il testo del rettangolo selezionato o della porzione evidenziata sotto il cursore
        azione_copia_sel = azione_copia_evid = azione_copia_img = azione_copia_evid_img = None
        f_testo = self.frammento_in_posizione(pos)
        if selezione is not None:
            azione_copia_sel = menu.addAction("📋 Copia testo selezionato")
            azione_copia_img = menu.addAction("🖼 Copia selezione come immagine")
        elif f_testo is not None and f_testo.testo:
            azione_copia_evid = menu.addAction("📋 Copia testo evidenziato")
        elif (f_testo is not None and not f_testo.testo and not f_testo.sottolineatura
              and not f_testo.tratto and f_testo.html):
            azione_copia_evid_img = menu.addAction("🖼 Copia porzione come immagine")
        menu.addSeparator() if (azione_copia_sel or azione_copia_evid
                                or azione_copia_evid_img) else None

        menu_lettura = menu.addMenu("🔊 Leggi ad alta voce")
        azione_leggi_sel = azione_leggi_evid = None
        if selezione is not None:
            azione_leggi_sel = menu_lettura.addAction("Leggi il testo selezionato")
        elif f_testo is not None and f_testo.testo:
            azione_leggi_evid = menu_lettura.addAction("Leggi questa porzione evidenziata")
        azione_leggi_qui = menu_lettura.addAction("Leggi da qui")
        azione_leggi_pagina = menu_lettura.addAction("Leggi dall'inizio della pagina")
        azione_leggi_ferma = None
        if self.finestra.lettura_vocale.stato != "fermo":
            azione_leggi_ferma = menu_lettura.addAction("⏹ Ferma la lettura")
        menu.addSeparator()

        azione_incolla_testo = None
        testo_appunti = QApplication.clipboard().text()
        if self.btn_testo.isChecked() and testo_appunti.strip() and trovato_t is not None:
            azione_incolla_testo = menu.addAction("📥 Incolla come nuovo testo qui")

        azione_elimina_evid = None
        azione_segnalibro = azione_segn_togli = azione_segn_evid = azione_segn_testo = None
        azioni_segn_colore = {}
        azioni_colore = {}
        azioni_colore_sott = {}
        f_sotto = self.frammento_in_posizione(pos)
        if f_sotto is not None and f_sotto.sottolineatura:
            menu.addSeparator()
            _nome_s = Config.NOMI_FORMA.get(f_sotto.forma) or ("freccia" if f_sotto.freccia else "sottolineatura")
            azione_elimina_evid = menu.addAction(f"🧽 Elimina {_nome_s}")
            sotto_colore = menu.addMenu(f"🎨 Cambia colore {_nome_s}")
            for chiave, dati in Config.COLORI_SOTTOLINEATURA.items():
                pm = QPixmap(14, 14)
                pm.fill(dati["colore"])
                a = sotto_colore.addAction(QIcon(pm), dati["nome"])
                a.setCheckable(True)
                a.setChecked(chiave == (f_sotto.colore_sott or Config.COLORE_SOTTOLINEATURA_PREDEFINITO))
                azioni_colore_sott[a] = chiave
        elif f_sotto is not None:
            menu.addSeparator()
            azione_elimina_evid = menu.addAction("🧽 Elimina evidenziazione")
            sotto_colore = menu.addMenu("🎨 Cambia colore")
            azioni_colore = {}
            for chiave, dati in Config.COLORI_EVIDENZIAZIONE.items():
                a = sotto_colore.addAction(dati["nome"])
                a.setCheckable(True)
                a.setChecked(chiave == f_sotto.colore)
                azioni_colore[a] = chiave
            if not f_sotto.senza_voce:
                azione_segnalibro = menu.addAction("🔖 Segna come segnalibro")
        f_segn = self.segnalibro_in_posizione(pos)
        if f_segn is not None:
            menu.addSeparator()
            azione_segn_testo = menu.addAction("✏️ Modifica testo del segnalibro…")
            azioni_segn_colore = aggiungi_voci_colore_segnalibro(menu, f_segn.segn_colore)
            azione_segn_togli = menu.addAction("🔖 Rimuovi segnalibro")
            azione_segn_evid = menu.addAction("🖍 Trasforma in evidenziazione")

        azione_vai_link = azione_el_link = azione_annulla_link = None
        f_link = self.collegamento_in_posizione(pos)
        if f_link is not None:
            menu.addSeparator()
            c_ = f_link.collegamento
            dest_breve = c_["testo"] if len(c_["testo"]) <= 40 else c_["testo"][:37] + "…"
            azione_vai_link = menu.addAction(f"🔗 Vai a «{dest_breve}» ({c_.get('nome') or 'documento'})")
            azione_el_link = menu.addAction("🧽 Elimina collegamento")
        if self.finestra.collegamento_in_attesa is not None:
            menu.addSeparator()
            azione_annulla_link = menu.addAction("✖ Annulla partenza del collegamento (Esc)")

        azione_copia = azione_pdf = azione_svuota = None
        if n_frammenti:
            menu.addSeparator()
            azione_copia = menu.addAction(f"📋 Copia raccolta negli appunti ({n_frammenti} porzioni)")
            azione_pdf = menu.addAction(f"📄 Esporta raccolta in PDF ({n_frammenti} porzioni)")
            menu.addSeparator()
            azione_svuota = menu.addAction("🗑️ Svuota raccolta")

        # A schermo intero non ci sono barre: i comandi essenziali stanno qui
        azioni_fs_colore, azioni_fs_zoom, azione_fs_penna, azione_fs_esci = {}, {}, None, None
        azioni_fs_sfondo = {}
        if getattr(self.finestra, "_schermo_intero", False):
            menu.addSeparator()
            sotto_fs = menu.addMenu("🎨 Colore evidenziazione")
            for chiave, dati in Config.COLORI_EVIDENZIAZIONE.items():
                a = sotto_fs.addAction(dati["nome"])
                a.setCheckable(True)
                a.setChecked(chiave == self.colore_evidenziazione)
                azioni_fs_colore[a] = chiave
            azione_fs_penna = menu.addAction("🖍 Evidenziatore a pennarello")
            azione_fs_penna.setCheckable(True)
            azione_fs_penna.setChecked(self.btn_evidenziatore.isChecked())
            azioni_fs_zoom[menu.addAction("➕ Ingrandisci")] = Config.ZOOM_PASSO
            azioni_fs_zoom[menu.addAction("➖ Riduci")] = -Config.ZOOM_PASSO
            azioni_fs_zoom[menu.addAction("↔ Adatta alla larghezza")] = None
            sotto_sfondo = menu.addMenu("🌑 Sfondo attorno al documento")
            azioni_fs_sfondo = {}
            for chiave, dati in Config.SFONDI_SCHERMO_INTERO.items():
                a = sotto_sfondo.addAction(dati["nome"])
                a.setCheckable(True)
                a.setChecked(chiave == self.finestra.sfondo_schermo_intero)
                azioni_fs_sfondo[a] = chiave
            azione_fs_esci = menu.addAction("⛶ Esci dallo schermo intero (Esc)")

        scelta = menu.exec_(self.canvas.mapToGlobal(pos))

        if scelta is None:
            return
        elif scelta == azione_leggi_qui:
            self.finestra.leggi_da_punto(self, pos)
        elif scelta == azione_leggi_pagina:
            trovato_lp = self.canvas.trova_pagina_e_punto_locale(pos)
            self.finestra.avvia_lettura(
                self, trovato_lp[0] if trovato_lp else self._pagina_corrente_stimata(), 0.0)
        elif azione_leggi_sel is not None and scelta == azione_leggi_sel:
            self.finestra.avvia_lettura(
                self, area=[(selezione['pagina'], r_) for r_ in self._rects_pdf_selezione(selezione)])
        elif azione_leggi_evid is not None and scelta == azione_leggi_evid:
            self.finestra.leggi_frammento(self, f_testo)
        elif azione_leggi_ferma is not None and scelta == azione_leggi_ferma:
            self.finestra.lettura_vocale.ferma()
        elif azione_fs_esci is not None and scelta == azione_fs_esci:
            QTimer.singleShot(0, lambda: self.finestra.imposta_schermo_intero(False))
        elif scelta in azioni_fs_sfondo:
            self.finestra.imposta_sfondo_schermo_intero(azioni_fs_sfondo[scelta])
        elif azione_fs_penna is not None and scelta == azione_fs_penna:
            self.btn_evidenziatore.setChecked(azione_fs_penna.isChecked())
        elif scelta in azioni_fs_colore:
            self.finestra.imposta_colore(azioni_fs_colore[scelta])
        elif scelta in azioni_fs_zoom:
            if azioni_fs_zoom[scelta] is None:
                self.btn_adatta.setChecked(True)
                self.imposta_adatta_larghezza(True)
            else:
                self.cambia_zoom(azioni_fs_zoom[scelta])
        elif scelta in azioni_colore_sott:
            self.finestra.cambia_colore_sottolineatura(f_sotto, azioni_colore_sott[scelta])
        elif azione_copia_sel is not None and scelta == azione_copia_sel:
            self._copia_testo_selezione(selezione)
        elif azione_copia_img is not None and scelta == azione_copia_img:
            self._copia_immagine_regione(selezione['pagina'], self._rect_pdf_selezione(selezione))
        elif azione_copia_evid_img is not None and scelta == azione_copia_evid_img:
            self._copia_immagine_regione(f_testo.pagina, f_testo.rect_pdf)
        elif azione_copia_evid is not None and scelta == azione_copia_evid:
            QApplication.clipboard().setText(f_testo.testo)
            self.mostra_messaggio_temporaneo("📋 Testo copiato negli appunti")
        elif azione_incolla_testo is not None and scelta == azione_incolla_testo:
            size, colore, stile = self.finestra.formato_testo_predefinito
            self.canvas.avvia_editor_testo(
                trovato_t[0], trovato_t[1].x() / self.canvas.scala, trovato_t[1].y() / self.canvas.scala,
                testo_appunti.strip("\n"), size, colore, stile, None)
        elif azione_segnalibro is not None and scelta == azione_segnalibro:
            self.finestra.imposta_segnalibro(f_sotto, True)
        elif azione_segn_togli is not None and scelta == azione_segn_togli:
            self.finestra.elimina_segnalibro(f_segn)
        elif azione_segn_evid is not None and scelta == azione_segn_evid:
            self.finestra.imposta_segnalibro(f_segn, False)
        elif azione_segn_testo is not None and scelta == azione_segn_testo:
            self.finestra.modifica_testo_segnalibro(f_segn)
        elif scelta in azioni_segn_colore:
            self.finestra.cambia_colore_segnalibro(f_segn, azioni_segn_colore[scelta])
        elif azione_vai_link is not None and scelta == azione_vai_link:
            self.finestra.segui_collegamento(self, f_link)
        elif azione_el_link is not None and scelta == azione_el_link:
            self.finestra.elimina_collegamento(f_link)
        elif azione_annulla_link is not None and scelta == azione_annulla_link:
            self.finestra.annulla_collegamento_in_attesa()
        elif scelta == azione_aggiungi:
            self.aggiungi_selezione_a_raccolta()
        elif azione_elimina_evid is not None and scelta == azione_elimina_evid:
            self.finestra.elimina_parte_frammento(f_sotto, self, pos)
        elif scelta in azioni_colore:
            self.finestra.cambia_colore_frammento(f_sotto, azioni_colore[scelta])
        elif scelta == azione_copia:
            self.finestra.copia_raccolta_negli_appunti()
        elif scelta == azione_pdf:
            self.finestra.esporta_raccolta_in_pdf()
        elif scelta == azione_svuota:
            self.finestra.svuota_raccolta()

    def _copia_testo_selezione(self, selezione: dict):
        """Mette negli appunti il testo contenuto nel rettangolo selezionato col mouse"""
        scala = self.canvas.scala
        r = selezione['rect']
        rect_pdf = fitz.Rect(r.left() / scala, r.top() / scala, r.right() / scala, r.bottom() / scala)
        rects_pdf = self._rects_pdf_selezione(selezione)
        try:
            _html, testo = estrai_frammento_strutturato(
                self.documento[selezione['pagina']], rects_pdf if len(rects_pdf) > 1 else rect_pdf)
        except Exception:
            testo = ""
        testo = (testo or "").strip()
        if not testo:
            # niente testo (scansione/figura): si copia la porzione come immagine
            self._copia_immagine_regione(selezione['pagina'], rect_pdf)
            return
        QApplication.clipboard().setText(testo)
        self.mostra_messaggio_temporaneo("📋 Testo copiato negli appunti")

    def _rects_pdf_selezione(self, selezione: dict) -> list:
        """Rettangoli (punti PDF) della selezione: uno solo se rettangolare, uno per riga
        se "a flusso" (vedi CanvasPDF._rects_flusso)"""
        scala = self.canvas.scala
        return [fitz.Rect(r.left() / scala, r.top() / scala, r.right() / scala, r.bottom() / scala)
                for r in (selezione.get('rects') or [selezione['rect']])]

    def _rect_pdf_selezione(self, selezione: dict):
        scala = self.canvas.scala
        r = selezione['rect']
        return fitz.Rect(r.left() / scala, r.top() / scala, r.right() / scala, r.bottom() / scala)

    def _copia_immagine_regione(self, indice: int, rect_pdf):
        """Mette negli appunti la regione della pagina come immagine"""
        try:
            img = crea_qimage_regione(self.documento[indice], rect_pdf,
                                      Config.QUALITA_IMMAGINE_RACCOLTA)
        except Exception:
            img = None
        if img is None or img.isNull():
            self.mostra_messaggio_temporaneo("Impossibile copiare la porzione come immagine")
            return
        QApplication.clipboard().setImage(img)
        self.mostra_messaggio_temporaneo("🖼 Porzione copiata negli appunti come immagine")

    def aggiungi_selezione_a_raccolta(self):
        selezione = self.canvas.selezione_corrente
        if not selezione:
            return

        indice_pagina = selezione['pagina']
        rect_widget = selezione['rect']

        # Converte il rettangolo selezionato (in pixel a schermo) in
        # coordinate PDF (punti), dividendo per la scala di rendering
        scala = self.canvas.scala
        rect_pdf = fitz.Rect(
            rect_widget.left() / scala,
            rect_widget.top() / scala,
            rect_widget.right() / scala,
            rect_widget.bottom() / scala,
        )

        pagina_fitz = self.documento[indice_pagina]
        rects_pdf = self._rects_pdf_selezione(selezione)     # piu' di uno = selezione "a flusso"
        sel_pdf = rects_pdf if len(rects_pdf) > 1 else rect_pdf
        html_frammento, testo = estrai_frammento_strutturato(pagina_fitz, sel_pdf)

        if testo and Config.UNISCI_SELEZIONI_CONTIGUE:
            if self._unisci_a_voce_precedente(pagina_fitz, indice_pagina, sel_pdf):
                return

        if not testo:
            # Nessun testo estraibile (es. una figura): ritaglio immagine
            data_uri = crea_data_uri_regione(pagina_fitz, rect_pdf, Config.QUALITA_IMMAGINE_RACCOLTA)
            html_frammento = (
                '<div style="text-align:center;">'
                f'<img src="{data_uri}" style="max-width:100%; height:auto;" />'
                '</div>'
            )
            testo = ""

        if testo and len(rects_pdf) > 1:
            nuovo = Frammento(indice_pagina, rects_pdf[0], html_frammento, testo, self.percorso_corrente)
            nuovo.rect_extra = list(rects_pdf[1:])
        else:
            nuovo = Frammento(indice_pagina, rect_pdf, html_frammento, testo, self.percorso_corrente)
        nuovo.colore = self.colore_evidenziazione
        self.finestra.inserisci_voce_raccolta(nuovo)
        self.canvas.selezione_corrente = None
        self.finestra.raccolta_modificata()
        self.finestra.scorri_a_ultima_voce_raccolta()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})

        self.mostra_messaggio_temporaneo(
            ("🖼 Porzione di immagine" if not testo else "➕ Porzione")
            + f" aggiunta alla raccolta ({len(self.finestra.voci_raccolta())} totali)"
        )

    def _unisci_a_voce_precedente(self, pagina_fitz, indice_pagina: int, rect_pdf) -> bool:
        """Selezione rettangolare contigua all'ultima voce aggiunta (che puo'
        essere a sua volta una selezione o un tratto di pennarello)"""
        parole = pagina_fitz.get_text("words")
        lista = list(rect_pdf) if isinstance(rect_pdf, (list, tuple)) else [rect_pdf]
        nuovi = _indici_parole(parole, lista)
        return self._unisci_generico(pagina_fitz, indice_pagina, parole, nuovi, rect=rect_pdf)

    def _unisci_tratto_a_voce_precedente(self, pagina_fitz, indice_pagina: int,
                                         punti_pdf: list, parole: list, nuovi: set) -> bool:
        """Tratto di pennarello contiguo all'ultima voce aggiunta (che puo' essere
        a sua volta un tratto o una selezione rettangolare)"""
        return self._unisci_generico(pagina_fitz, indice_pagina, parole, nuovi, punti=punti_pdf)

    def _unisci_generico(self, pagina_fitz, indice_pagina: int, parole: list, nuovi: set,
                         rect=None, punti=None) -> bool:
        """Se il testo evidenziato e' contiguo a quello dell'ultima voce aggiunta
        (stesso PDF, stessa pagina, stesso colore, parole consecutive o
        sovrapposte) lo aggiunge a quella voce. Restituisce True se l'ha fatto."""
        if (not self.frammenti_raccolta or not self.percorso_corrente or not nuovi
                or self.forza_nuova_voce):
            return False
        voci = [x for x in self.frammenti_raccolta if not x.senza_voce]
        if not voci:
            return False
        lw_ = self.finestra
        chiave_doc = lw_._chiave_percorso(self.percorso_corrente)
        candidate = [x for x in voci
                     if x.testo and x.percorso_documento
                     and (x.colore == self.colore_evidenziazione or Config.UNISCI_ANCHE_COLORI_DIVERSI)
                     and lw_._chiave_percorso(x.percorso_documento) == chiave_doc]
        if not candidate:
            return False
        # La voce che contiene il testo piu' vicino a quello evidenziato (a parita': l'ultima aggiunta)
        y0n = min(parole[i][1] for i in nuovi)
        y1n = max(parole[i][3] for i in nuovi)
        ultima = lw_.ultima_voce_valida(voci)

        def distanza(x):
            migliore = None
            for parte in [x] + lw_._membri_voce(x):
                for r_ in [parte.rect_pdf] + list(parte.rect_extra) + list(parte.rect_sel):
                    if parte.pagina != indice_pagina:
                        d_ = abs(parte.pagina - indice_pagina) * 100000.0
                    else:
                        d_ = max(0.0, r_.y0 - y1n, y0n - r_.y1)
                    if migliore is None or d_ < migliore:
                        migliore = d_
            return migliore
        prec = min(candidate, key=lambda x: (distanza(x), x is not ultima))
        lw_.ultima_voce_aggiunta = prec
        if prec.pagina != indice_pagina:
            return self._unisci_su_altra_pagina(prec, pagina_fitz, indice_pagina, parole,
                                                nuovi, rect, punti)
        vecchi = _indici_frammento(parole, prec)
        if not vecchi:
            return False
        if (not Config.UNISCI_SEMPRE_ALLA_VOCE_PRECEDENTE
                and not _righe_contigue(parole, vecchi, nuovi)):
            return False   # non contiguo

        self.canvas.selezione_corrente = None
        if nuovi <= vecchi:
            self.canvas.update()
            self.mostra_messaggio_temporaneo("ℹ️ Testo già compreso nella porzione precedente")
            return True
        pos_prima = self.finestra._posizione_voce(prec)
        if punti is not None:
            prec.unisci_tratto(punti, self.colore_evidenziazione)
        else:
            for r_ in (rect if isinstance(rect, (list, tuple)) else [rect]):
                prec.unisci_rect(r_, self.colore_evidenziazione)
        prec.html, prec.testo = estrai_frammento_strutturato(
            pagina_fitz, None, indici=(vecchi | nuovi))
        if self.finestra._posizione_voce(prec) < pos_prima:
            self.finestra.riposiziona_voce(prec)       # ora inizia prima: va prima nell'elenco
        self.finestra.raccolta_modificata()
        self.finestra.scorri_a_ultima_voce_raccolta()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo("➕ Testo aggiunto alla porzione precedente")
        return True

    def _unisci_su_altra_pagina(self, prec, pagina_fitz, indice_pagina: int, parole: list,
                                nuovi: set, rect=None, punti=None) -> bool:
        """Evidenziazione su una pagina diversa da quella della voce precedente: resta
        nella stessa voce dell'elenco. Sulla nuova pagina si crea (o si amplia) una
        porzione di continuazione legata alla voce; il testo della voce comprende
        anche quello delle pagine successive."""
        lw = self.finestra
        if not prec.uid:
            prec.uid = uuid.uuid4().hex
        colore = self.colore_evidenziazione
        self.canvas.selezione_corrente = None
        cont = next((x for x in lw.frammenti_raccolta
                     if x.cont_di == prec.uid and x.pagina == indice_pagina), None)
        if cont is None:
            cont = Frammento(indice_pagina, fitz.Rect(0, 0, 1, 1), "", "", prec.percorso_documento)
            cont.colore = colore
            cont.senza_voce = True
            cont.cont_di = prec.uid
            if punti is not None:
                cont.tratto = [[round(x, 2), round(y, 2)] for x, y in punti]
                cont.spessore = Config.SPESSORE_EVIDENZIATORE_PT
                cont.col_tratti = [colore]
                cont.aggiorna_bbox()
            else:
                lista_r = list(rect) if isinstance(rect, (list, tuple)) else [rect]
                cont.rect_pdf = fitz.Rect(lista_r[0])
                cont.col_rect = [colore]
                for r_ in lista_r[1:]:
                    cont.unisci_rect(r_, colore)
            cont.html, cont.testo = estrai_frammento_strutturato(pagina_fitz, None, indici=nuovi)
            lw.frammenti_raccolta.append(cont)
        else:
            vecchi = _indici_frammento(parole, cont)
            if nuovi <= vecchi:
                self.canvas.update()
                self.mostra_messaggio_temporaneo("ℹ️ Testo già compreso nella porzione precedente")
                return True
            if punti is not None:
                cont.unisci_tratto(punti, colore)
            else:
                for r_ in (rect if isinstance(rect, (list, tuple)) else [rect]):
                    cont.unisci_rect(r_, colore)
            cont.html, cont.testo = estrai_frammento_strutturato(
                pagina_fitz, None, indici=(vecchi | nuovi))
        if indice_pagina < prec.pagina:
            # La nuova parte sta su una pagina precedente: diventa lei la parte principale
            # (la prima del documento) e quella che era principale passa a continuazione
            for campo in lw.CAMPI_PARTE_VOCE:
                a_, b_ = getattr(prec, campo), getattr(cont, campo)
                setattr(prec, campo, b_)
                setattr(cont, campo, a_)
            prec.__dict__.pop('_geo_segn', None)
            cont.__dict__.pop('_geo_segn', None)
            cont.cont_di, cont.uid, cont.senza_voce = prec.uid, None, True
            lw.riposiziona_voce(prec)
        lw.raccolta_modificata()
        lw.scorri_a_ultima_voce_raccolta()
        lw._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo(
            f"➕ Testo aggiunto alla porzione precedente (pagina {indice_pagina + 1})")
        return True

    def _pagina_ha_testo(self, indice_pagina: int) -> bool:
        """True se la pagina ha un livello di testo selezionabile (in cache)"""
        cache = self.__dict__.setdefault("_cache_testo_pagine", {})
        if indice_pagina not in cache:
            try:
                cache[indice_pagina] = bool(self.documento[indice_pagina].get_text("words"))
            except Exception:
                cache[indice_pagina] = True
        return cache[indice_pagina]

    def usa_evidenziatore(self, indice_pagina: int) -> bool:
        """Pennarello a mano libera se il pulsante e' attivo oppure se la pagina
        non ha testo (PDF scansionato), a meno che sia attiva la selezione
        rettangolare delle scansioni (Config.SCANSIONI_SELEZIONE_RETTANGOLARE)"""
        if self.documento is None:
            return False
        if self.btn_evidenziatore.isChecked():
            return True
        if Config.SCANSIONI_SELEZIONE_RETTANGOLARE:
            return False
        return not self._pagina_ha_testo(indice_pagina)

    def aggiungi_tratto_a_raccolta(self, indice_pagina: int, punti_pdf: list):
        """Salva un tratto di pennarello come evidenziazione persistente. Il
        contenuto per copia/esportazione e' il testo sotto il tratto, se c'e',
        altrimenti il ritaglio dell'immagine."""
        if self.documento is None or not punti_pdf:
            return
        pagina_fitz = self.documento[indice_pagina]
        verticale = _tratto_verticale(punti_pdf)
        parentesi = Config.TRATTI_VERTICALI_A_PARENTESI and verticale
        spessore = Config.SPESSORE_EVIDENZIATORE_PT
        if parentesi:
            # Tratto verticale: parentesi quadra con spessore dimezzato
            punti_pdf = _punti_parentesi(punti_pdf, pagina_fitz.rect.width,
                                         Config.BRACCIO_PARENTESI_PT)
            spessore = Config.SPESSORE_PARENTESI_PT
        meta = spessore / 2
        xs = [x for x, _ in punti_pdf]
        ys = [y for _, y in punti_pdf]
        rect_pdf = fitz.Rect(min(xs) - meta, min(ys) - meta, max(xs) + meta, max(ys) + meta)
        rect_pdf = rect_pdf & pagina_fitz.rect
        if rect_pdf.is_empty:
            return

        # Tratto verticale: si evidenzia ma non si aggiunge una voce all'elenco
        if Config.TRATTI_VERTICALI_SENZA_VOCE and verticale:
            f = Frammento(indice_pagina, rect_pdf, "", "", self.percorso_corrente)
            f.tratto = [[round(x, 2), round(y, 2)] for x, y in punti_pdf]
            f.spessore = spessore
            f.parentesi = parentesi
            f.colore = self.colore_evidenziazione
            f.senza_voce = True
            self.frammenti_raccolta.append(f)
            self.canvas.selezione_corrente = None
            self.finestra.raccolta_modificata()
            self.finestra._richiedi_salvataggio({self.percorso_corrente})
            self.mostra_messaggio_temporaneo("🖍 Evidenziazione verticale (non aggiunta all'elenco)")
            return

        # Il testo e' quello delle parole che stanno davvero sotto il tratto
        parole = pagina_fitz.get_text("words")
        nuovi = _indici_parole_sotto_tratti(parole, [punti_pdf], spessore)
        if nuovi:
            html_frammento, testo = estrai_frammento_strutturato(pagina_fitz, None, indici=nuovi)
            if Config.UNISCI_SELEZIONI_CONTIGUE and not parentesi and self._unisci_tratto_a_voce_precedente(
                    pagina_fitz, indice_pagina, punti_pdf, parole, nuovi):
                return
        else:
            html_frammento, testo = estrai_frammento_strutturato(pagina_fitz, rect_pdf)
        if not testo:
            data_uri = crea_data_uri_regione(pagina_fitz, rect_pdf, 2)
            html_frammento = (
                '<div style="text-align:center;">'
                f'<img src="{data_uri}" style="max-width:100%; height:auto;" />'
                '</div>'
            )
            testo = ""

        f = Frammento(indice_pagina, rect_pdf, html_frammento, testo, self.percorso_corrente)
        f.tratto = [[round(x, 2), round(y, 2)] for x, y in punti_pdf]
        f.spessore = spessore
        f.parentesi = parentesi
        f.colore = self.colore_evidenziazione
        self.finestra.inserisci_voce_raccolta(f)
        self.canvas.selezione_corrente = None
        self.finestra.raccolta_modificata()
        self.finestra.scorri_a_ultima_voce_raccolta()
        self.finestra._richiedi_salvataggio({self.percorso_corrente})
        self.mostra_messaggio_temporaneo(
            f"🖍 Evidenziazione aggiunta ({len(self.finestra.voci_raccolta())} totali)"
        )

    def evidenzia_selezione_corrente(self):
        """Trasforma la selezione appena fatta col mouse in evidenziazione gialla
        (persistente). Se nel rettangolo non c'e' testo (es. spazio bianco)
        la selezione resta azzurra, e' ancora possibile raccoglierla come
        immagine dal menu del tasto destro."""
        selezione = self.canvas.selezione_corrente
        if not selezione or self.documento is None:
            return
        scala = self.canvas.scala
        r = selezione['rect']
        rect_pdf = fitz.Rect(r.left() / scala, r.top() / scala, r.right() / scala, r.bottom() / scala)
        rects_pdf = self._rects_pdf_selezione(selezione)
        _html, testo = estrai_frammento_strutturato(
            self.documento[selezione['pagina']], rects_pdf if len(rects_pdf) > 1 else rect_pdf)
        if testo:
            self.aggiungi_selezione_a_raccolta()
        elif (Config.IMMAGINE_AUTOMATICA_SU_SCANSIONI
              and not self._pagina_ha_testo(selezione['pagina'])
              and r.width() >= 8 and r.height() >= 8):
            # pagina-immagine: la porzione entra nella raccolta come immagine
            self.aggiungi_selezione_a_raccolta()

    def frammento_in_posizione(self, pos: QPoint) -> Optional[Frammento]:
        """L'evidenziazione (del PDF di questo tab) che si trova sotto il punto
        indicato, in coordinate del canvas; None se non ce n'e'."""
        if not self.percorso_corrente:
            return None
        chiave = self.finestra._chiave_percorso(self.percorso_corrente)
        for f in reversed(self.frammenti_raccolta):
            if not f.percorso_documento or self.finestra._chiave_percorso(f.percorso_documento) != chiave:
                continue
            if f.segnalibro or f.collegamento:
                continue
            if f.sottolineatura:
                if self.canvas.sottolineatura_contiene(f, pos):
                    return f
                continue
            if f.tratto:
                sagoma = self.canvas.path_di_frammento(f)
                if sagoma is not None and sagoma.contains(QPointF(pos)):
                    return f
            if any(r.contains(pos) for r in self.canvas.rettangoli_widget_di_frammento(f)):
                return f
        return None

    def segnalibro_in_posizione(self, pos: QPoint) -> Optional[Frammento]:
        """Il segnalibro (del PDF di questo tab) sotto il punto: sul testo o sul suo segno"""
        if not self.percorso_corrente:
            return None
        chiave = self.finestra._chiave_percorso(self.percorso_corrente)
        for f in reversed(self.frammenti_raccolta):
            if not f.segnalibro or not f.percorso_documento \
                    or self.finestra._chiave_percorso(f.percorso_documento) != chiave:
                continue
            simbolo = self.canvas.rect_simbolo_segnalibro(f)
            if simbolo is not None and simbolo.adjusted(-2, -2, 2, 2).contains(pos):
                return f
            if f.tratto:
                sagoma = self.canvas.path_di_frammento(f)
                if sagoma is not None and sagoma.contains(QPointF(pos)):
                    return f
            if any(r.contains(pos) for r in self.canvas.rettangoli_widget_di_frammento(f)):
                return f
        return None

    # ------------------------------------------------------------------
    # Collegamenti tra documenti
    # ------------------------------------------------------------------
    def collegamento_in_posizione(self, pos: QPoint) -> Optional[Frammento]:
        return self.canvas._collegamento_in_posizione(pos)

    def _sorgente_collegamento(self, selezione, f):
        """(indice pagina, [rettangoli], testo) di cio' che diventa collegamento"""
        doc = self.documento
        if doc is None:
            return None
        rect = None
        if selezione is not None:
            ip = selezione['pagina']
            sc = self.canvas.scala
            r = selezione['rect']
            rect = fitz.Rect(r.left() / sc, r.top() / sc, r.right() / sc, r.bottom() / sc)
            pagina = doc[ip]
            parole = pagina.get_text("words")
            indici = _indici_parole(parole, [rect])
        elif f is not None and not f.sottolineatura:
            ip = f.pagina
            pagina = doc[ip]
            parole = pagina.get_text("words")
            indici = _indici_frammento(parole, f)
        else:
            return None
        if indici:
            rects = _rects_righe(parole, indici)
            _h, testo = estrai_frammento_strutturato(pagina, None, indici=indici)
        else:
            rects = [rect] if rect is not None else (f.rettangoli_testo() or [f.rect_pdf])
            testo = ""
        return ip, [fitz.Rect(r) for r in rects], " ".join((testo or "").split())

    def collegamento_da_selezione(self, selezione):
        """Ctrl+Maiusc+trascina su una stringa: prima volta = partenza del collegamento,
        seconda volta (in un altro punto/documento) = destinazione"""
        sorg = self._sorgente_collegamento(selezione, None)
        if not sorg or not sorg[2]:
            self.mostra_messaggio_temporaneo("Nessun testo qui: trascina sulla stringa da collegare")
            return
        self.finestra.gestisci_collegamento(self, *sorg)

    def mostra_messaggio_temporaneo(self, testo: str, durata_ms: int = 2500):
        self.label_stato.setText(testo)
        QTimer.singleShot(durata_ms, self._ripristina_testo_stato)

    def _ripristina_testo_stato(self):
        # Se nel frattempo il tab e' stato chiuso, la label non esiste piu'
        try:
            self.label_stato.setText(self._testo_stato_base)
        except RuntimeError:
            pass


# ============================================================================
# TAB TRASCINABILI TRA FINESTRE / ISTANZE
# ============================================================================
MIME_TAB = "application/x-lettorepdf-tab"
SOGLIA_STACCO_PX = 28  # quanto ci si deve allontanare dalla barra per "staccare" il tab


class BarraTab(QTabBar):
    """Barra dei tab che riordina i tab al proprio interno (comportamento
    standard di Qt) e, appena il mouse si allontana dalla barra, trasforma
    il trascinamento in un vero drag & drop: il tab puo' cosi' essere
    rilasciato su un'altra finestra (anche di un'altra istanza del
    programma) oppure fuori da ogni finestra, per aprirlo in una nuova
    istanza."""

    def __init__(self, finestra: 'LettorePDF'):
        super().__init__()
        self.finestra = finestra
        self._widget_premuto = None
        self._hot_spot = QPoint(10, 10)

    def tabSizeHint(self, index):
        """Il tab selezionato e' in grassetto (foglio di stile) ma Qt calcola la larghezza
        col carattere normale: il nome risultava piu' largo del tab e tagliato. Si
        riserva quindi lo spazio del testo in grassetto per tutti i tab (cosi' anche la
        larghezza non cambia selezionando)."""
        s = super().tabSizeHint(index)
        testo = self.tabText(index)
        f = QFont(self.font())
        f.setBold(True)
        def larg(fm):
            return fm.horizontalAdvance(testo) if hasattr(fm, "horizontalAdvance") else fm.width(testo)
        extra = larg(QFontMetrics(f)) - larg(self.fontMetrics())
        s.setWidth(s.width() + max(0, extra) + 10)
        return s

    def mousePressEvent(self, event):
        if event.button() == Qt.LeftButton:
            indice = self.tabAt(event.pos())
            # Si memorizza il widget (non l'indice): durante il riordino
            # l'indice del tab cambia
            self._widget_premuto = self.finestra.tabs.widget(indice) if indice >= 0 else None
            if indice >= 0:
                self._hot_spot = event.pos() - self.tabRect(indice).topLeft()
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if (self._widget_premuto is not None and (event.buttons() & Qt.LeftButton)
                and not self.rect().adjusted(
                    -SOGLIA_STACCO_PX, -SOGLIA_STACCO_PX,
                    SOGLIA_STACCO_PX, SOGLIA_STACCO_PX).contains(event.pos())):
            widget = self._widget_premuto
            self._widget_premuto = None
            # Chiude il riordino interno di Qt (come se il tasto fosse
            # stato rilasciato) prima di avviare il drag & drop
            rilascio = QMouseEvent(QEvent.MouseButtonRelease, event.localPos(),
                                   Qt.LeftButton, Qt.NoButton, event.modifiers())
            super().mouseReleaseEvent(rilascio)
            self.finestra.avvia_trascinamento_tab(widget, self._hot_spot)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        self._widget_premuto = None
        super().mouseReleaseEvent(event)

    def contextMenuEvent(self, event):
        """Tasto destro su un tab: chiudi tutti / chiudi questo e quelli a destra"""
        indice = self.tabAt(event.pos())
        if indice < 0:
            return
        menu = QMenu(self)
        act_destra = menu.addAction("Chiudi questo tab e quelli a destra")
        act_tutti = menu.addAction("Chiudi tutti i tab")
        scelta = menu.exec_(event.globalPos())
        if scelta is act_destra:
            self.finestra._chiudi_tab_da(indice)
        elif scelta is act_tutti:
            self.finestra._chiudi_tutti_tab()


class TabWidgetPDF(QTabWidget):
    def __init__(self, finestra: 'LettorePDF'):
        super().__init__()
        self.setTabBar(BarraTab(finestra))  # setTabBar e' accessibile solo da una sottoclasse


class MenuRecenti(QMenu):
    """Menu dei documenti e dei blocchi recenti; le etichette non sono modificabili."""
    pass


# ============================================================================
# FINESTRA PRINCIPALE: barra superiore + tab, uno per ogni PDF aperto
# ============================================================================
RUOLO_TESTATA = Qt.UserRole + 1     # "N. Pag. X — nome file" (non evidenziato)
RUOLO_ANTEPRIMA = Qt.UserRole + 2   # testo mostrato nella voce (evidenziato in giallo)
RUOLO_COLORE = Qt.UserRole + 3      # chiave del colore di evidenziazione della voce
RUOLO_NATIVO = Qt.UserRole + 9      # voce dell'indice nativo del PDF (dict), nell'elenco Segnalibri
RUOLO_ACCENTO = Qt.UserRole + 8     # QColor proprio della voce (segnalibri)
RUOLO_GRUPPO = Qt.UserRole + 5      # intestazione di file: chiave del gruppo (None per le voci)
RUOLO_LIVELLO = Qt.UserRole + 6     # 1 = voce figlia di un file (rientrata)
RUOLO_CONTEGGIO = Qt.UserRole + 7   # intestazione: numero di voci del file
RUOLO_HTML = Qt.UserRole + 4        # (ricerca) corpo gia' in HTML, con il testo trovato evidenziato


class DelegatoVoceRaccolta(QStyledItemDelegate):
    """Disegna ogni voce dell'elenco come una "scheda": angoli arrotondati, barra
    laterale del colore dell'evidenziazione, numero in una pastiglia colorata con
    la pagina accanto e, sotto, il testo della porzione con lo sfondo dell'evidenziatore
    (anche quando va a capo su piu' righe). Colori ricavati dalla tavolozza del
    sistema, quindi adatti sia al tema chiaro sia a quello scuro."""
    MARGINE = 10     # spazio interno della scheda
    BARRA = 5        # larghezza della barra colorata a sinistra
    RAGGIO = 9       # raggio degli angoli
    SPAZIO_TESTATA = 7
    INDENT = 20      # rientro delle voci sotto l'intestazione del file
    MOSTRA_NUMERO = True   # pastiglia col numero d'ordine accanto alla pagina
    CORPO_GRASSETTO = False  # testo della voce in grassetto
    MESCOLA_BIANCO = 0.55    # quanto bianco si mescola al colore della voce per lo sfondo del testo

    # Stile del riquadro che contiene le schede (e della sua barra di scorrimento)
    STILE_ELENCO = """
        QListWidget {
            background: palette(window);
            border: 1px solid palette(mid);
            border-radius: 10px;
            padding: 4px;
            outline: 0;
        }
        QListWidget QScrollBar:vertical { background: transparent; width: 9px; margin: 3px 1px; }
        QListWidget QScrollBar::handle:vertical {
            background: palette(mid); border-radius: 4px; min-height: 28px; }
        QListWidget QScrollBar::handle:vertical:hover { background: palette(dark); }
        QListWidget QScrollBar::add-line:vertical, QListWidget QScrollBar::sub-line:vertical { height: 0; }
        QListWidget QScrollBar::add-page:vertical, QListWidget QScrollBar::sub-page:vertical {
            background: none; }
    """

    @staticmethod
    def _mescola(a: QColor, b: QColor, t: float) -> QColor:
        """Colore intermedio tra a (t=0) e b (t=1)"""
        return QColor(round(a.red() + (b.red() - a.red()) * t),
                      round(a.green() + (b.green() - a.green()) * t),
                      round(a.blue() + (b.blue() - a.blue()) * t))

    @staticmethod
    def _colore_accento(index) -> QColor:
        c = index.data(RUOLO_ACCENTO)
        if isinstance(c, QColor):
            return QColor(c)
        return QColor(info_colore(index.data(RUOLO_COLORE))["voce"])

    def _colore_testo(self, index) -> QColor:
        c = index.data(RUOLO_ACCENTO)
        if isinstance(c, QColor):
            return self._mescola(c, QColor(255, 255, 255), self.MESCOLA_BIANCO)   # tinta chiara dello stesso colore
        return QColor(info_colore(index.data(RUOLO_COLORE))["voce"])

    @staticmethod
    def _numero_e_pagina(testata: str):
        m = re.match(r"^\s*(\d+)\.\s*(.*)$", testata or "")
        return (m.group(1), m.group(2)) if m else (None, testata or "")

    def _documento(self, option, index, larghezza: int) -> QTextDocument:
        anteprima = html_lib.escape(index.data(RUOLO_ANTEPRIMA) or "")
        giallo = self._colore_testo(index).name()
        doc = QTextDocument()
        doc.setDefaultFont(option.font)
        doc.setDocumentMargin(0)
        testo_opt = QTextOption()
        testo_opt.setWrapMode(QTextOption.WrapAtWordBoundaryOrAnywhere)
        doc.setDefaultTextOption(testo_opt)
        corpo_html = index.data(RUOLO_HTML)
        if corpo_html:
            doc.setHtml(f'<div style="line-height:125%;">{corpo_html}</div>')
        else:
            doc.setHtml(
                f'<div style="line-height:125%;">'
                f'<span style="background-color:{giallo}; color:#000000;'
                f'{" font-weight:bold;" if self.CORPO_GRASSETTO else ""}">{anteprima}</span></div>'
            )
        doc.setTextWidth(max(50, larghezza))
        return doc

    def _larghezza_corpo(self, larghezza_voce: float) -> int:
        return int(larghezza_voce - 3 - self.BARRA - 2 * self.MARGINE)

    def _altezza_testata(self, option) -> int:
        return option.fontMetrics.height() + 4

    def sizeHint(self, option, index):
        vista = self.parent()
        if vista is not None:
            # Le schede occupano tutta la larghezza utile della vista, meno la
            # spaziatura ai due lati: e' la larghezza con cui verranno disegnate
            larghezza = vista.viewport().width() - 2 * vista.spacing()
        else:
            larghezza = option.rect.width()
        larghezza = max(larghezza, 80)
        if index.data(RUOLO_GRUPPO) is not None:
            return QSize(larghezza, option.fontMetrics.height() + 18)
        larghezza_voce = max(80, larghezza - (self.INDENT if index.data(RUOLO_LIVELLO) else 0))
        doc = self._documento(option, index, self._larghezza_corpo(larghezza_voce))
        altezza = (2 * self.MARGINE + self._altezza_testata(option)
                   + self.SPAZIO_TESTATA + int(doc.size().height()) + 3)
        return QSize(max(larghezza, 1), altezza)

    def _paint_gruppo(self, painter, option, index):
        """Intestazione del file di provenienza: barra con nome e numero di voci"""
        pal = option.palette
        selezionata = bool(option.state & QStyle.State_Selected)
        sopra = bool(option.state & QStyle.State_MouseOver)
        base = pal.color(QPalette.Base)
        testo = pal.color(QPalette.Text)
        r = QRectF(option.rect).adjusted(1.5, 1.5, -1.5, -1.5)
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        forma = QPainterPath()
        forma.addRoundedRect(r, self.RAGGIO, self.RAGGIO)
        if selezionata:
            sfondo = self._mescola(base, pal.color(QPalette.Highlight), 0.28)
        else:
            sfondo = self._mescola(base, testo, 0.16 if sopra else 0.10)
        painter.fillPath(forma, sfondo)
        bordo = pal.color(QPalette.Highlight) if selezionata else self._mescola(base, testo, 0.25)
        painter.setPen(QPen(bordo, 1.6 if selezionata else 1.0))
        painter.setBrush(Qt.NoBrush)
        painter.drawPath(forma)
        font = painter.font()
        font.setBold(True)
        painter.setFont(font)
        fm = painter.fontMetrics()
        cont = str(index.data(RUOLO_CONTEGGIO) or 0)
        lb = max(fm.height(), fm.horizontalAdvance(cont) + 14)
        hb = fm.height() + 2
        badge = QRectF(r.right() - self.MARGINE - lb, r.center().y() - hb / 2.0, lb, hb)
        pb = QPainterPath()
        pb.addRoundedRect(badge, hb / 2.0, hb / 2.0)
        painter.fillPath(pb, pal.color(QPalette.Highlight))
        painter.setPen(pal.color(QPalette.HighlightedText))
        painter.drawText(badge, Qt.AlignCenter, cont)
        painter.setPen(testo)
        x = r.left() + self.MARGINE
        spazio = max(10, int(badge.left() - 8 - x))
        nome = "📄 " + (index.data(RUOLO_TESTATA) or "")
        painter.drawText(QRectF(x, r.top(), spazio, r.height()), Qt.AlignVCenter | Qt.AlignLeft,
                         fm.elidedText(nome, Qt.ElideMiddle, spazio))
        painter.restore()

    def paint(self, painter, option, index):
        if index.data(RUOLO_GRUPPO) is not None:
            self._paint_gruppo(painter, option, index)
            return
        rect_voce = option.rect.adjusted(self.INDENT if index.data(RUOLO_LIVELLO) else 0, 0, 0, 0)
        pal = option.palette
        selezionata = bool(option.state & QStyle.State_Selected)
        sopra = bool(option.state & QStyle.State_MouseOver)
        base = pal.color(QPalette.Base)
        testo = pal.color(QPalette.Text)
        accento = self._colore_accento(index)
        r = QRectF(rect_voce).adjusted(1.5, 1.5, -1.5, -1.5)

        painter.save()
        painter.setRenderHint(QPainter.Antialiasing, True)
        scheda = QPainterPath()
        scheda.addRoundedRect(r, self.RAGGIO, self.RAGGIO)

        # Sfondo della scheda (piu' marcato se selezionata, appena piu' scuro al passaggio)
        if selezionata:
            sfondo = self._mescola(base, pal.color(QPalette.Highlight), 0.14)
        elif sopra:
            sfondo = self._mescola(base, testo, 0.05)
        else:
            sfondo = base
        painter.fillPath(scheda, sfondo)

        # Barra laterale nel colore dell'evidenziazione
        painter.save()
        painter.setClipPath(scheda)
        chiave_voce = index.data(RUOLO_COLORE)
        if not isinstance(index.data(RUOLO_ACCENTO), QColor) and colore_bicolore(chiave_voce):
            # colore doppio: barra rossa in alto e blu in basso
            meta = r.height() / 2
            painter.fillRect(QRectF(r.left(), r.top(), self.BARRA, meta),
                             QColor(info_colore(chiave_voce + "#alto")["schermo"].rgb()))
            painter.fillRect(QRectF(r.left(), r.top() + meta, self.BARRA, meta),
                             QColor(info_colore(chiave_voce + "#basso")["schermo"].rgb()))
        else:
            painter.fillRect(QRectF(r.left(), r.top(), self.BARRA, r.height()), accento)
        painter.restore()

        # Bordo
        if selezionata:
            bordo, spessore = pal.color(QPalette.Highlight), 1.8
        else:
            bordo, spessore = self._mescola(base, testo, 0.22 if sopra else 0.12), 1.0
        painter.setPen(QPen(bordo, spessore))
        painter.setBrush(Qt.NoBrush)
        painter.drawPath(scheda)

        # Testata: pastiglia col numero + pagina
        x0 = r.left() + self.BARRA + self.MARGINE
        y0 = r.top() + self.MARGINE - 1
        h = self._altezza_testata(option)
        fm = option.fontMetrics
        numero, pagina = self._numero_e_pagina(index.data(RUOLO_TESTATA))
        if not self.MOSTRA_NUMERO:
            numero = None
        x = x0
        if numero:
            larghezza_badge = max(h, fm.horizontalAdvance(numero) + 14)
            badge = QRectF(x0, y0, larghezza_badge, h)
            percorso_badge = QPainterPath()
            percorso_badge.addRoundedRect(badge, h / 2.0, h / 2.0)
            painter.fillPath(percorso_badge, accento)
            font_bold = painter.font()
            font_bold.setBold(True)
            painter.setFont(font_bold)
            painter.setPen(QColor(0, 0, 0, 215))
            painter.drawText(badge, Qt.AlignCenter, numero)
            font_bold.setBold(False)
            painter.setFont(font_bold)
            x = x0 + larghezza_badge + 8
        spazio = max(10, int(r.right() - self.MARGINE - x))
        painter.setPen(self._mescola(testo, base, 0.25))
        painter.drawText(QRectF(x, y0, spazio, h), Qt.AlignVCenter | Qt.AlignLeft,
                         fm.elidedText(pagina, Qt.ElideRight, spazio))

        # Corpo: testo della porzione con sfondo evidenziatore
        larghezza_corpo = self._larghezza_corpo(rect_voce.width())
        doc = self._documento(option, index, larghezza_corpo)
        painter.translate(x0, y0 + h + self.SPAZIO_TESTATA)
        painter.setPen(testo)
        doc.drawContents(painter, QRectF(0, 0, larghezza_corpo, doc.size().height()))
        painter.restore()


class EditorTestoVoce(QPlainTextEdit):
    """Casella di scrittura che sostituisce il testo della voce: Invio conferma,
    Maiusc+Invio va a capo, Esc annulla, clic fuori conferma"""
    def __init__(self, parent, al_invio):
        super().__init__(parent)
        self._al_invio = al_invio
        self.setFrameShape(QFrame.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.document().setDocumentMargin(0)
        self.setStyleSheet("QPlainTextEdit { background: palette(base); color: palette(text);"
                           " border: 1px solid palette(highlight); border-radius: 4px;"
                           " font-weight: bold; }")

    def keyPressEvent(self, e):
        if e.key() in (Qt.Key_Return, Qt.Key_Enter) and not (e.modifiers() & Qt.ShiftModifier):
            self._al_invio(self)
            return
        super().keyPressEvent(e)


class DelegatoSegnalibri(DelegatoVoceRaccolta):
    """Come le voci della raccolta, ma il testo si modifica direttamente nella voce
    e non c'e' la pastiglia col numero"""
    MOSTRA_NUMERO = False
    CORPO_GRASSETTO = True
    MESCOLA_BIANCO = 0.84    # sfondo del testo in tinta pastello, non il colore pieno

    def __init__(self, parent, al_commit):
        super().__init__(parent)
        self._al_commit = al_commit

    def createEditor(self, parent, option, index):
        def invio(ed):
            self.commitData.emit(ed)
            self.closeEditor.emit(ed, QAbstractItemDelegate.NoHint)
        return EditorTestoVoce(parent, invio)

    def setEditorData(self, editor, index):
        editor.setPlainText(index.data(RUOLO_ANTEPRIMA) or "")
        editor.selectAll()

    def setModelData(self, editor, model, index):
        testo, riga = editor.toPlainText(), index.row()
        QTimer.singleShot(0, lambda: self._al_commit(riga, testo))   # l'elenco viene ricostruito

    def updateEditorGeometry(self, editor, option, index):
        r = QRectF(option.rect).adjusted(1.5, 1.5, -1.5, -1.5)
        x = r.left() + self.BARRA + self.MARGINE
        y = r.top() + self.MARGINE - 1 + self._altezza_testata(option) + self.SPAZIO_TESTATA
        larghezza = self._larghezza_corpo(option.rect.width())
        altezza = max(36.0, r.bottom() - self.MARGINE + 4 - y)
        editor.setGeometry(QRect(int(x), int(y), int(larghezza), int(altezza)))


class ListaRaccoltaOrdinabile(QListWidget):
    """Elenco gerarchico della raccolta: intestazioni di file con sotto le loro voci.
    Le voci si trascinano solo all'interno del proprio file; l'intestazione si
    trascina insieme a tutte le sue voci. Il riordino vero e proprio e' fatto da
    'al_drop(sorgente, destinazione, sopra)' (dati: (chiave_gruppo, indice) o None)."""
    def __init__(self, al_drop, valida=None):
        super().__init__()
        self._al_drop = al_drop
        self._valida = valida
        self.setDragEnabled(True)
        self.setAcceptDrops(True)
        self.viewport().setAcceptDrops(True)
        self.setDropIndicatorShown(True)
        self.setDragDropMode(QAbstractItemView.InternalMove)
        self.setDefaultDropAction(Qt.MoveAction)

    @staticmethod
    def _dati(item):
        return None if item is None else (item.data(RUOLO_GRUPPO), item.data(Qt.UserRole))

    def _spostamento_ammesso(self, pos) -> bool:
        if not self.selectedItems():
            return False
        if self._valida is None:
            return True
        return bool(self._valida(self._dati(self.selectedItems()[0]),
                                 self._dati(self.itemAt(pos))))

    def dragMoveEvent(self, event):
        if event.source() is not self or not self._spostamento_ammesso(event.pos()):
            event.ignore()          # cursore di divieto: spostamento non consentito
            return
        super().dragMoveEvent(event)

    def dropEvent(self, event):
        if event.source() is not self or not self.selectedItems():
            event.ignore()
            self._al_drop(None, None, False)     # solo ridisegno dell'elenco
            return
        sorgente = self._dati(self.selectedItems()[0])
        pos = event.pos()
        item_dest = self.itemAt(pos)
        dest = self._dati(item_dest)
        if not self._spostamento_ammesso(pos):
            # Spostamento non consentito: nulla cambia, e l'elenco viene ridisegnato
            # (altrimenti Qt puo' lasciare le voci trascinate nascoste)
            event.ignore()
            QTimer.singleShot(0, lambda: self._al_drop(None, None, False))
            return
        sopra = item_dest is not None and pos.y() < self.visualItemRect(item_dest).center().y()
        # Il riordino lo fa il chiamante: CopyAction evita che Qt rimuova la riga trascinata
        event.setDropAction(Qt.CopyAction)
        event.accept()
        QTimer.singleShot(0, lambda: self._al_drop(sorgente, dest, sopra))


# ======================================================================
# LETTURA VOCALE (sintesi vocale locale, senza rete)
# ======================================================================
# Motore principale: Piper (reti neurali, gira sul processore, voci in file
# .onnx nella cartella dei dati del programma). Riserva: le voci del sistema
# (QtTextToSpeech: SAPI su Windows, speech-dispatcher su Linux) e infine
# eSpeak NG. Nessuna di queste strade usa internet durante la lettura: la rete
# serve solo, una volta, per installare Piper e scaricare una voce.

def _cartella_voci_piper() -> Path:
    cartella = _cartella_dati() / "voci_piper"
    try:
        cartella.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
    return cartella


# Voci italiane ufficiali di Piper (scaricabili una tantum dal pulsante «Voci…»)
VOCI_PIPER_SCARICABILI = {
    "it_IT-paola-medium": {
        "nome": "Paola (femminile, qualità media) — consigliata",
        "url": "https://huggingface.co/rhasspy/piper-voices/resolve/main/"
               "it/it_IT/paola/medium/it_IT-paola-medium.onnx",
    },
    "it_IT-riccardo-x_low": {
        "nome": "Riccardo (maschile, qualità bassa, leggerissima)",
        "url": "https://huggingface.co/rhasspy/piper-voices/resolve/main/"
               "it/it_IT/riccardo/x_low/it_IT-riccardo-x_low.onnx",
    },
}


def elenco_voci_piper() -> List[Path]:
    """Modelli Piper installati (file .onnx con accanto il proprio .onnx.json)"""
    try:
        return sorted(p for p in _cartella_voci_piper().glob("*.onnx")
                      if Path(str(p) + ".json").exists())
    except Exception:
        return []


def _aggiungi_cartelle_utente_a_sys_path():
    """Dopo un'installazione con «pip --user» fatta a programma avviato, la
    cartella dei pacchetti dell'utente puo' non essere ancora tra i percorsi"""
    try:
        import site
        import importlib
        for p in ([site.getusersitepackages()] if hasattr(site, "getusersitepackages") else []):
            if p and os.path.isdir(p) and p not in sys.path:
                sys.path.append(p)
        importlib.invalidate_caches()
    except Exception:
        pass


def versione_piper() -> Optional[str]:
    """Versione di Piper installata, None se manca"""
    _aggiungi_cartelle_utente_a_sys_path()
    try:
        import piper  # noqa: F401
    except Exception:
        return None
    try:
        import importlib.metadata as _md
        return _md.version("piper-tts")
    except Exception:
        return "?"


def percorso_espeak() -> Optional[str]:
    for nome in ("espeak-ng", "espeak"):
        trovato = shutil.which(nome)
        if trovato:
            return trovato
    if IS_WINDOWS:
        for base in (os.environ.get("ProgramFiles", r"C:\Program Files"),
                     os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)")):
            cand = os.path.join(base, "eSpeak NG", "espeak-ng.exe")
            if os.path.exists(cand):
                return cand
    return None


# --- Preparazione del testo ---------------------------------------------

# Abbreviazioni dopo le quali il punto NON chiude la frase
_ABBREVIAZIONI_NON_FINALI = {
    "art.", "artt.", "n.", "nn.", "pag.", "pagg.", "p.", "pp.", "cfr.", "sez.", "sezz.",
    "sig.", "sigg.", "sig.ra", "dott.", "dott.ssa", "avv.", "prof.", "prof.ssa", "ing.",
    "geom.", "rag.", "on.", "lett.", "co.", "c.d.", "cd.", "v.", "vol.", "cap.", "op.",
    "ss.", "segg.", "ult.", "l.", "d.l.", "d.lgs.", "d.p.r.", "r.d.", "all.", "doc.",
    "rif.", "tab.", "fig.", "ca.", "cass.", "civ.", "pen.", "sent.", "ord.", "trib.",
    "app.", "s.u.", "sez.un.", "rg.", "r.g.", "n.r.g.", "cit.", "es.", "nota", "fasc.",
    "proc.", "c.", "dr.", "sen.", "gen.", "spett.", "egr.", "gent.", "mod.", "par.",
}

# Come si pronunciano (in ordine: le forme piu' lunghe prima)
_PRONUNCE = [
    (r"c\.p\.c\.", "codice di procedura civile"),
    (r"c\.p\.p\.", "codice di procedura penale"),
    (r"c\.p\.a\.", "codice del processo amministrativo"),
    (r"c\.c\.", "codice civile"),
    (r"c\.p\.", "codice penale"),
    (r"d\.\s?lgs\.?", "decreto legislativo"),
    (r"d\.\s?l\.", "decreto legge"),
    (r"d\.\s?p\.\s?r\.", "decreto del Presidente della Repubblica"),
    (r"d\.\s?m\.", "decreto ministeriale"),
    (r"r\.\s?d\.", "regio decreto"),
    (r"s\.\s?u\.", "sezioni unite"),
    (r"sez\.\s?un\.", "sezioni unite"),
    (r"n\.\s?r\.\s?g\.", "numero di ruolo generale"),
    (r"r\.\s?g\.", "ruolo generale"),
    (r"p\.\s?q\.\s?m\.", "per questi motivi"),
    (r"c\.\s?d\.", "cosiddetto"),
    (r"s\.\s?p\.\s?a\.", "s p a"),
    (r"s\.\s?r\.\s?l\.", "s r l"),
    (r"artt\.", "articoli"),
    (r"art\.", "articolo"),
    (r"nn\.", "numeri"),
    (r"n\.(?=\s*\d)", "numero"),
    (r"n°", "numero"),
    (r"pagg\.", "pagine"),
    (r"pag\.", "pagina"),
    (r"pp\.(?=\s*\d)", "pagine"),
    (r"p\.(?=\s*\d)", "pagina"),
    (r"cfr\.", "confronta"),
    (r"sezz\.", "sezioni"),
    (r"sez\.", "sezione"),
    (r"lett\.", "lettera"),
    (r"co\.(?=\s*\d)", "comma"),
    (r"cost\.", "Costituzione"),
    (r"cass\.", "Cassazione"),
    (r"civ\.", "civile"),
    (r"pen\.", "penale"),
    (r"sent\.", "sentenza"),
    (r"ord\.", "ordinanza"),
    (r"trib\.", "tribunale"),
    (r"avv\.", "avvocato"),
    (r"dott\.ssa", "dottoressa"),
    (r"dott\.", "dottor"),
    (r"prof\.ssa", "professoressa"),
    (r"prof\.", "professor"),
    (r"sig\.ra", "signora"),
    (r"sigg\.", "signori"),
    (r"sig\.", "signor"),
    (r"ing\.", "ingegner"),
    (r"geom\.", "geometra"),
    (r"spett\.", "spettabile"),
    (r"egr\.", "egregio"),
    (r"gent\.", "gentile"),
    (r"segg\.", "seguenti"),
    (r"ss\.", "seguenti"),
    (r"ecc\.", "eccetera"),
    (r"es\.", "esempio"),
    (r"cit\.", "citato"),
    (r"all\.(?=\s*\d)", "allegato"),
    (r"doc\.(?=\s*\d)", "documento"),
    (r"fasc\.", "fascicolo"),
    (r"vol\.", "volume"),
    (r"cap\.", "capitolo"),
]
_RE_PRONUNCE = [(re.compile(r"(?<![\w.])" + modello + r"(?=[\s,;:)\]»\"”]|$)", re.IGNORECASE),
                 testo) for modello, testo in _PRONUNCE]
_MESI = ["", "gennaio", "febbraio", "marzo", "aprile", "maggio", "giugno", "luglio",
         "agosto", "settembre", "ottobre", "novembre", "dicembre"]


def testo_da_pronunciare(testo: str) -> str:
    """Rende il testo piu' adatto alla lettura ad alta voce: scioglie le
    abbreviazioni (anche giuridiche), legge le date per esteso, toglie i punti
    delle migliaia, pronuncia simboli come € e %."""
    t = testo.replace("\xad", "").replace("\u00a0", " ")

    def _data(m):
        g, mm, a = int(m.group(1)), int(m.group(2)), m.group(3)
        if 1 <= mm <= 12 and 1 <= g <= 31:
            return f"{'primo' if g == 1 else g} {_MESI[mm]} {a}"
        return m.group(0)
    t = re.sub(r"\b(\d{1,2})[/.\-](\d{1,2})[/.\-](\d{4})\b", _data, t)
    t = re.sub(r"\b\d{1,3}(?:\.\d{3})+(?:,\d+)?\b", lambda m: m.group(0).replace(".", ""), t)
    t = re.sub(r"(\d),(\d)", r"\1 virgola \2", t)
    for regola, sostituto in _RE_PRONUNCE:
        t = regola.sub(sostituto, t)
    t = (t.replace("€", " euro ").replace("%", " per cento").replace("§§", "paragrafi ")
          .replace("§", "paragrafo ").replace("&", " e ").replace("•", " ").replace("…", "..."))
    t = re.sub(r"[_=*#~^|<>]{2,}", " ", t)          # righe di trattini, tabulazioni grafiche
    t = re.sub(r"\s+", " ", t).strip()
    return t


class FraseLettura:
    """Una frase da leggere: testo detto, testo originale e, per ogni pagina,
    i rettangoli (coordinate PDF) delle sue parole, per evidenziarla"""
    __slots__ = ("id", "testo", "originale", "parti", "_unite")

    def __init__(self, id_: int, originale: str, parti: Dict[int, list]):
        self.id = id_
        self.originale = originale
        self.testo = testo_da_pronunciare(originale)
        self.parti = parti
        self._unite = None

    def parti_unite(self) -> Dict[int, list]:
        """Rettangoli delle parole fusi riga per riga (evidenziazione piu' pulita)"""
        if self._unite is None:
            unite: Dict[int, list] = {}
            for p, rects in self.parti.items():
                righe: list = []
                for r in rects:
                    if righe:
                        u = righe[-1]
                        stessa_riga = abs(r.y0 - u.y0) < 2.5 and abs(r.y1 - u.y1) < 2.5
                        if stessa_riga and r.x0 >= u.x0 - 2 and r.x0 - u.x1 < 25:
                            righe[-1] = fitz.Rect(u) | r
                            continue
                    righe.append(fitz.Rect(r))
                unite[p] = righe
            self._unite = unite
        return self._unite

    @property
    def pagina(self) -> int:
        return min(self.parti) if self.parti else 0

    def primo_rettangolo(self):
        if not self.parti:
            return None
        p = min(self.parti)
        return p, self.parti[p][0] if self.parti[p] else None


class EstrattoreFrasi:
    """Ricava dal PDF, pagina per pagina e solo quando servono, le frasi da
    leggere: salta intestazioni e numeri di pagina ripetuti, ricongiunge le
    parole spezzate a fine riga, non spezza dopo abbreviazioni come «art.» o
    «n.» e unisce le frasi che proseguono nella pagina successiva."""
    MARGINE = 0.075            # fascia alta/bassa della pagina dove cercare intestazioni e piè di pagina
    MAX_CARATTERI = 420        # oltre, la frase viene spezzata a una virgola/punto e virgola
    MAX_ASSOLUTO = 700
    _RE_NUMERO_PAGINA = re.compile(
        r"^[\-–—\s]*(?:pag(?:ina|\.)?\s*)?\d{1,4}(?:\s*(?:/|di|of|-)\s*\d{1,4})?[\-–—\s]*$",
        re.IGNORECASE)
    _FINE_FRASE = re.compile(r"[.!?…][»\"”’')\]]*$")

    def __init__(self, doc, pagina: int = 0, y_inizio: float = 0.0,
                 pagina_fine: Optional[int] = None, area: Optional[list] = None):
        """area: lista di (pagina, fitz.Rect) -> si leggono solo le parole li' dentro"""
        self.doc = doc
        self.pagina_inizio = max(0, min(pagina, doc.page_count - 1)) if doc.page_count else 0
        self.y_inizio = y_inizio
        self.area = area
        if area:
            self.pagina_inizio = min(p for p, _ in area)
            pagina_fine = max(p for p, _ in area)
        self.pagina_fine = doc.page_count - 1 if pagina_fine is None else min(pagina_fine, doc.page_count - 1)
        self._cache_zone: Dict[int, tuple] = {}
        self._parole = self._genera_parole()
        self._sbirciata = None
        self._contatore = 0
        self.finito = False

    # --- righe della pagina ---------------------------------------------
    def _righe(self, i: int) -> list:
        """Righe della pagina nell'ordine di lettura: [(blocco, [(testo, rect)...])]"""
        try:
            parole = self.doc[i].get_text("words", sort=False)
        except Exception:
            return []
        righe: Dict[tuple, list] = {}
        ordine = []
        for x0, y0, x1, y1, w, b, l, n in parole:
            chiave = (b, l)
            if chiave not in righe:
                righe[chiave] = []
                ordine.append(chiave)
            righe[chiave].append((n, w, fitz.Rect(x0, y0, x1, y1)))
        out = []
        for chiave in ordine:
            ws = sorted(righe[chiave], key=lambda t: t[0])
            out.append((chiave[0], [(w, r) for _n, w, r in ws]))
        return out

    @staticmethod
    def _normalizza_riga(testo: str) -> str:
        return re.sub(r"\d+", "#", re.sub(r"\s+", " ", testo.strip().lower()))

    def _zone(self, i: int) -> tuple:
        """Testi (normalizzati) delle righe in alto e in basso della pagina i"""
        if i in self._cache_zone:
            return self._cache_zone[i]
        alto, basso = set(), set()
        if 0 <= i < self.doc.page_count:
            h = self.doc[i].rect.height or 1
            for _b, ws in self._righe(i):
                yc = (ws[0][1].y0 + ws[0][1].y1) / 2
                testo = " ".join(w for w, _r in ws)
                if yc < h * self.MARGINE:
                    alto.add(self._normalizza_riga(testo))
                elif yc > h * (1 - self.MARGINE):
                    basso.add(self._normalizza_riga(testo))
        self._cache_zone[i] = (alto, basso)
        return self._cache_zone[i]

    def _e_intestazione(self, i: int, ws: list, h: float) -> bool:
        yc = (ws[0][1].y0 + ws[0][1].y1) / 2
        in_alto = yc < h * self.MARGINE
        in_basso = yc > h * (1 - self.MARGINE)
        if not (in_alto or in_basso):
            return False
        testo = " ".join(w for w, _r in ws).strip()
        if self._RE_NUMERO_PAGINA.match(testo):
            return True
        if len(testo) > 120:
            return False
        norm = self._normalizza_riga(testo)
        for j in (i - 1, i + 1, i - 2, i + 2):
            if 0 <= j < self.doc.page_count and j != i:
                zone = self._zone(j)
                if norm in (zone[0] if in_alto else zone[1]):
                    return True
        return False

    def _genera_parole(self):
        """Parole da leggere: (pagina, testo, rect, fine_blocco), gia' senza
        intestazioni e con le parole spezzate a fine riga ricongiunte"""
        in_sospeso = None      # parola che finisce col trattino a fine riga
        for i in range(self.pagina_inizio, self.pagina_fine + 1):
            try:
                h = self.doc[i].rect.height or 1
            except Exception:
                continue
            aree = [r for p, r in self.area if p == i] if self.area else None
            righe = self._righe(i)
            utili = []
            for b, ws in righe:
                if aree is not None:
                    ws = [(w, r) for w, r in ws
                          if any(a.contains(fitz.Point((r.x0 + r.x1) / 2, (r.y0 + r.y1) / 2))
                                 for a in aree)]
                    if not ws:
                        continue
                elif i == self.pagina_inizio and ws[-1][1].y1 < self.y_inizio:
                    continue
                if self._e_intestazione(i, ws, h):
                    continue
                utili.append((b, ws))
            for k, (b, ws) in enumerate(utili):
                fine_blocco = k == len(utili) - 1 or utili[k + 1][0] != b
                for m, (w, r) in enumerate(ws):
                    ultima_della_riga = m == len(ws) - 1
                    if in_sospeso is not None:
                        pw, pp, pr = in_sospeso
                        in_sospeso = None
                        if w[:1].islower():
                            # parola spezzata: «pro-» + «cedura» = «procedura»
                            unita = pw.rstrip("-\xad") + w
                            yield (pp, unita, pr, ultima_della_riga, [(pp, pr), (i, r)],
                                   ultima_della_riga and fine_blocco)
                            continue
                        yield (pp, pw, pr, False, [(pp, pr)], False)
                    if ultima_della_riga and len(w) > 2 and w.endswith(("-", "\xad")) \
                            and w[-2:-1].isalpha():
                        in_sospeso = (w, i, r)
                        continue
                    yield (i, w, r, ultima_della_riga, [(i, r)], ultima_della_riga and fine_blocco)
        if in_sospeso is not None:
            pw, pp, pr = in_sospeso
            yield (pp, pw, pr, False, [(pp, pr)], True)

    # --- frasi -------------------------------------------------------------
    def _prossima_parola(self):
        if self._sbirciata is not None:
            p, self._sbirciata = self._sbirciata, None
            return p
        return next(self._parole, None)

    def _sbircia(self):
        if self._sbirciata is None:
            self._sbirciata = next(self._parole, None)
        return self._sbirciata

    def _e_abbreviazione(self, parola: str) -> bool:
        t = re.split(r"['’]", parola.lower())[-1].lstrip("([«\"“'")
        if t in _ABBREVIAZIONI_NON_FINALI:
            return True
        if re.fullmatch(r"[a-zà-ü]\.", t):          # iniziale: «M. Rossi»
            return True
        return False

    @staticmethod
    def _inizia_frase(parola: str) -> bool:
        p = parola.lstrip("([«\"“'‘-–—")
        return not p or p[:1].isupper() or p[:1].isdigit()

    def prossima(self) -> Optional[FraseLettura]:
        """La frase successiva, None a fine testo"""
        if self.finito:
            return None
        parole_frase: List[str] = []
        parti: Dict[int, list] = {}
        lunghezza = 0
        while True:
            p = self._prossima_parola()
            if p is None:
                break
            _pag, testo, _rect, fine_riga, rettangoli, fine_blocco = p
            parole_frase.append(testo)
            lunghezza += len(testo) + 1
            for pg, r in rettangoli:
                parti.setdefault(pg, []).append(r)
            succ = self._sbircia()
            if succ is None:
                break
            testo_succ = succ[1]
            if fine_blocco:
                # fine paragrafo: la frase continua solo se il successivo
                # comincia in minuscolo (paragrafo spezzato, cambio pagina)
                if self._inizia_frase(testo_succ) or self._FINE_FRASE.search(testo):
                    break
                continue
            if fine_riga and self._inizia_frase(testo_succ):
                # titolo in maiuscolo su una riga propria («CONCLUSIONI»)
                finora = " ".join(parole_frase)
                lettere = [c for c in finora if c.isalpha()]
                if len(lettere) >= 2 and finora == finora.upper() and len(finora) < 80:
                    break
            if self._FINE_FRASE.search(testo) and not self._e_abbreviazione(testo) \
                    and self._inizia_frase(testo_succ):
                break
            if lunghezza > self.MAX_CARATTERI and testo.endswith((";", ":", ",")):
                break
            if lunghezza > self.MAX_ASSOLUTO:
                break
        if not parole_frase:
            self.finito = True
            return None
        originale = " ".join(parole_frase)
        self._contatore += 1
        if not re.search(r"\w", originale):
            return self.prossima()            # solo simboli: si salta
        return FraseLettura(self._contatore, originale, parti)


class CodaAudio:
    """Audio da riprodurre (PCM 16 bit mono), frase per frase. La scheda audio
    ne preleva i campioni dal proprio thread: quando la coda e' vuota o la
    lettura e' in pausa riceve silenzio. Dice anche quale frase sta suonando."""

    def __init__(self, frequenza: int):
        import threading
        from collections import deque
        self.frequenza = frequenza
        self._lock = threading.Lock()
        self._segmenti = deque()           # [indice_frase, bytes, posizione]
        self.in_pausa = False
        self.frase_in_corso: Optional[int] = None

    def aggiungi(self, indice: int, dati: bytes):
        with self._lock:
            self._segmenti.append([indice, dati, 0])

    def svuota(self):
        with self._lock:
            self._segmenti.clear()
            self.frase_in_corso = None

    def vuota(self) -> bool:
        with self._lock:
            return not self._segmenti

    def secondi_in_coda(self) -> float:
        with self._lock:
            n = sum(len(d) - pos for _i, d, pos in self._segmenti)
        return n / 2.0 / max(1, self.frequenza)

    def leggi(self, n: int) -> bytes:
        n -= n % 2
        if self.in_pausa:
            return bytes(n)
        out = bytearray()
        with self._lock:
            while len(out) < n and self._segmenti:
                seg = self._segmenti[0]
                self.frase_in_corso = seg[0]
                serve = n - len(out)
                pezzo = seg[1][seg[2]:seg[2] + serve]
                out += pezzo
                seg[2] += len(pezzo)
                if seg[2] >= len(seg[1]):
                    self._segmenti.popleft()
        if len(out) < n:
            out += bytes(n - len(out))
        return bytes(out)


class UscitaAudioSounddevice:
    """Riproduzione con sounddevice (PortAudio): bassa latenza, Windows e Linux"""

    def __init__(self, coda: CodaAudio):
        import sounddevice as sd
        self.coda = coda
        self.flusso = sd.RawOutputStream(samplerate=coda.frequenza, channels=1, dtype="int16",
                                         blocksize=1024, callback=self._richiamo)
        self.flusso.start()

    def _richiamo(self, uscita, fotogrammi, _tempo, _stato):
        uscita[:] = self.coda.leggi(fotogrammi * 2)

    def chiudi(self):
        try:
            self.flusso.stop()
            self.flusso.close()
        except Exception:
            pass


class UscitaAudioQt:
    """Riproduzione con QtMultimedia (riserva se sounddevice non c'e')"""

    def __init__(self, coda: CodaAudio):
        from PyQt5.QtMultimedia import QAudioFormat, QAudioOutput, QAudioDeviceInfo
        from PyQt5.QtCore import QIODevice

        class _Dispositivo(QIODevice):
            def __init__(self, c):
                super().__init__()
                self.c = c

            def readData(self, massimo):
                return self.c.leggi(min(int(massimo), 8192))

            def writeData(self, _dati):
                return 0

            def bytesAvailable(self):
                return 65536 + super().bytesAvailable()

            def isSequential(self):
                return True

        formato = QAudioFormat()
        formato.setSampleRate(coda.frequenza)
        formato.setChannelCount(1)
        formato.setSampleSize(16)
        formato.setCodec("audio/pcm")
        formato.setByteOrder(QAudioFormat.LittleEndian)
        formato.setSampleType(QAudioFormat.SignedInt)
        info = QAudioDeviceInfo.defaultOutputDevice()
        if info.isNull() or not info.isFormatSupported(formato):
            raise RuntimeError("nessuna uscita audio compatibile")
        self.dispositivo = _Dispositivo(coda)
        self.dispositivo.open(QIODevice.ReadOnly)
        self.uscita = QAudioOutput(info, formato)
        self.uscita.setBufferSize(int(coda.frequenza * 2 * 0.15))
        self.uscita.start(self.dispositivo)

    def chiudi(self):
        try:
            self.uscita.stop()
            self.dispositivo.close()
        except Exception:
            pass


def apri_uscita_audio(coda: CodaAudio):
    """Prima sounddevice, poi QtMultimedia. Solleva RuntimeError se nessuno va."""
    errori = []
    for classe in (UscitaAudioSounddevice, UscitaAudioQt):
        try:
            return classe(coda)
        except Exception as e:
            errori.append(f"{classe.__name__}: {e}")
    raise RuntimeError("Impossibile usare la scheda audio.\n" + "\n".join(errori) +
                       "\n\nInstalla il pacchetto «sounddevice» (pip install sounddevice).")


class SintetizzatorePiper(QThread):
    """Genera l'audio delle frasi con Piper in un thread a parte, cosi' la
    finestra resta fluida. Le richieste arrivano in coda; ogni risultato porta
    il numero di «generazione»: dopo uno stop o un salto i vecchi si scartano."""
    caricata = pyqtSignal(int)                 # frequenza di campionamento
    audio_pronto = pyqtSignal(int, int, bytes)  # generazione, indice frase, audio
    errore = pyqtSignal(str)
    PAUSA_FRA_FRASI = 0.30                     # secondi di silenzio dopo ogni frase

    def __init__(self, modello: str, parent=None):
        super().__init__(parent)
        import queue
        self.modello = modello
        self.richieste = queue.Queue()

    def richiedi(self, generazione: int, indice: int, testo: str, scala: float):
        self.richieste.put((generazione, indice, testo, scala))

    def svuota_richieste(self):
        try:
            while True:
                self.richieste.get_nowait()
        except Exception:
            pass

    def ferma(self):
        self.svuota_richieste()
        self.richieste.put(None)

    def run(self):
        _aggiungi_cartelle_utente_a_sys_path()
        try:
            try:
                from piper import PiperVoice
            except ImportError:
                from piper.voice import PiperVoice
            voce = PiperVoice.load(self.modello)
            frequenza = int(voce.config.sample_rate)
        except ImportError:
            self.errore.emit("Piper non è installato. Apri «🎙 Voci…» e premi «Installa Piper», "
                             "oppure da terminale: pip install piper-tts")
            return
        except Exception as e:
            self.errore.emit(f"Impossibile caricare la voce Piper:\n{self.modello}\n\n{e}")
            return
        self.caricata.emit(frequenza)
        silenzio = bytes(int(frequenza * self.PAUSA_FRA_FRASI) * 2)
        vecchia_api = hasattr(voce, "synthesize_stream_raw")
        configurazione = None
        while True:
            richiesta = self.richieste.get()
            if richiesta is None:
                break
            generazione, indice, testo, scala = richiesta
            try:
                if vecchia_api:              # piper-tts 1.2
                    audio = b"".join(voce.synthesize_stream_raw(
                        testo, length_scale=scala, sentence_silence=0.0))
                else:                        # piper-tts 1.3 e successive
                    from piper import SynthesisConfig
                    if configurazione is None or configurazione.length_scale != scala:
                        configurazione = SynthesisConfig(length_scale=scala)
                    audio = b"".join(c.audio_int16_bytes
                                     for c in voce.synthesize(testo, syn_config=configurazione))
            except Exception as e:
                self.errore.emit(f"Errore di sintesi: {e}")
                audio = b""
            self.audio_pronto.emit(generazione, indice, audio + silenzio)


class LetturaVocale(QObject):
    """Regia della lettura ad alta voce: prende le frasi dall'estrattore, le
    fa pronunciare dal motore scelto (Piper, voce di sistema, eSpeak) e
    segnala la frase in corso per evidenziarla e seguirla nel documento."""
    stato_cambiato = pyqtSignal(str)       # 'fermo' | 'preparazione' | 'lettura' | 'pausa'
    frase_cambiata = pyqtSignal(object)    # FraseLettura oppure None
    errore = pyqtSignal(str)
    terminata = pyqtSignal()               # arrivata in fondo al testo
    ANTICIPO_FRASI = 3                     # frasi sintetizzate in anticipo (Piper)
    ANTICIPO_SECONDI = 25.0

    def __init__(self, parent=None):
        super().__init__(parent)
        self.stato = "fermo"
        self.visualizzatore = None
        self._estrattore: Optional[EstrattoreFrasi] = None
        self._frasi: List[FraseLettura] = []
        self._indice = 0
        self._indice_notificato = None
        self._generazione = 0
        self.velocita = 1.0
        self.voce = ""
        # Piper
        self._piper: Optional[SintetizzatorePiper] = None
        self._piper_modello = None
        self._piper_frequenza = 0
        self._coda: Optional[CodaAudio] = None
        self._uscita = None
        self._attese = 0
        self._prossima_richiesta = 0
        # voce di sistema / eSpeak
        self._tts = None
        self._tts_controllata = False
        self._salta_ready = False
        self._processo = None
        self._timer = QTimer(self)
        self._timer.setInterval(40)
        self._timer.timeout.connect(self._controlla)
        self._timer_velocita = QTimer(self)
        self._timer_velocita.setSingleShot(True)
        self._timer_velocita.timeout.connect(self._riparti_da_corrente)

    # --- voci ------------------------------------------------------------
    def _sistema_tts(self):
        """QTextToSpeech, creato solo quando serve (None se non disponibile)"""
        if not self._tts_controllata:
            self._tts_controllata = True
            try:
                from PyQt5.QtTextToSpeech import QTextToSpeech
                if QTextToSpeech.availableEngines():
                    tts = QTextToSpeech(self)
                    if tts.state() == QTextToSpeech.BackendError:
                        tts.deleteLater()      # motore presente ma non funzionante (es. speechd assente)
                    else:
                        self._tts = tts
                        self._tts.stateChanged.connect(self._tts_stato)
            except Exception:
                self._tts = None
        return self._tts

    def voci_disponibili(self) -> List[Tuple[str, str]]:
        voci = [(f"piper:{p}", f"Piper · {p.stem}") for p in elenco_voci_piper()]
        tts = self._sistema_tts()
        if tts is not None:
            try:
                italiane, altre = [], []
                for v in tts.availableVoices():
                    voce_it = "ital" in (v.name() or "").lower()
                    (italiane if voce_it else altre).append(v)
                loc = tts.locale().name()
                for v in italiane + altre:
                    voci.append((f"sistema:{v.name()}", f"Sistema · {v.name()}"))
                if not tts.availableVoices():
                    voci.append(("sistema:", f"Sistema · voce predefinita ({loc})"))
            except Exception:
                pass
        if percorso_espeak():
            voci.append(("espeak", "eSpeak NG (robotica, sempre disponibile)"))
        return voci

    def motore(self) -> str:
        return self.voce.split(":", 1)[0] if self.voce else ""

    def imposta_voce(self, chiave: str):
        if chiave == self.voce:
            return
        in_lettura = self.stato in ("lettura", "pausa", "preparazione")
        indice = self._indice
        if in_lettura:
            self._ferma_motore()
        self.voce = chiave
        if in_lettura:
            self._vai_a(indice)

    def imposta_velocita(self, valore: float):
        valore = max(0.5, min(2.5, float(valore)))
        if abs(valore - self.velocita) < 1e-3:
            return
        self.velocita = valore
        if self.stato in ("lettura", "preparazione"):
            self._timer_velocita.start(450)     # la nuova velocita' riparte dalla frase in corso

    def _riparti_da_corrente(self):
        if self.stato in ("lettura", "preparazione"):
            self._vai_a(self._indice)

    # --- frasi -------------------------------------------------------------
    def _frase(self, i: int) -> Optional[FraseLettura]:
        if i < 0:
            return None
        while len(self._frasi) <= i and self._estrattore is not None \
                and not self._estrattore.finito:
            f = self._estrattore.prossima()
            if f is not None:
                self._frasi.append(f)
        return self._frasi[i] if i < len(self._frasi) else None

    def frase_corrente(self) -> Optional[FraseLettura]:
        if self.stato == "fermo":
            return None
        return self._frase(self._indice)

    def parti_evidenziate(self, visualizzatore) -> Optional[dict]:
        if visualizzatore is not self.visualizzatore or self.stato == "fermo":
            return None
        f = self._frasi[self._indice] if 0 <= self._indice < len(self._frasi) else None
        return f.parti if f is not None else None

    def _notifica_frase(self, indice: int):
        if indice == self._indice_notificato:
            return
        self._indice = indice
        self._indice_notificato = indice
        self.frase_cambiata.emit(self._frase(indice))

    def _imposta_stato(self, stato: str):
        if stato != self.stato:
            self.stato = stato
            self.stato_cambiato.emit(stato)

    # --- comandi -------------------------------------------------------------
    def avvia(self, visualizzatore, estrattore: EstrattoreFrasi):
        self.ferma()
        if not self.voce:
            voci = self.voci_disponibili()
            if not voci:
                self.errore.emit(
                    "Nessuna voce disponibile. Apri «🎙 Voci…» per installare Piper e "
                    "scaricare una voce italiana (serve la rete solo quella volta).")
                return
            self.voce = voci[0][0]
        self.visualizzatore = visualizzatore
        self._estrattore = estrattore
        self._frasi = []
        if self._frase(0) is None:
            self.visualizzatore = None
            self.errore.emit("Non c'è testo da leggere in questo punto del documento.\n"
                             "Se il PDF è una scansione, va prima riconosciuto il testo (OCR).")
            return
        self._vai_a(0)

    def alterna_pausa(self):
        if self.stato == "lettura":
            self.pausa()
        elif self.stato == "pausa":
            self.riprendi()

    def pausa(self):
        if self.stato != "lettura":
            return
        m = self.motore()
        if m == "piper" and self._coda is not None:
            self._coda.in_pausa = True
        elif m == "sistema" and self._tts is not None:
            self._tts.pause()
        elif m == "espeak":
            self._uccidi_processo()
        self._imposta_stato("pausa")

    def riprendi(self):
        if self.stato != "pausa":
            return
        m = self.motore()
        self._imposta_stato("lettura")
        if m == "piper" and self._coda is not None:
            self._coda.in_pausa = False
        elif m == "sistema" and self._tts is not None:
            self._tts.resume()
        elif m == "espeak":
            self._parla_indice(self._indice)

    def frase_successiva(self):
        if self.stato != "fermo" and self._frase(self._indice + 1) is not None:
            self._vai_a(self._indice + 1, mantieni_pausa=True)

    def frase_precedente(self):
        if self.stato != "fermo":
            self._vai_a(max(0, self._indice - 1), mantieni_pausa=True)

    def ferma(self):
        if self.stato == "fermo" and self.visualizzatore is None:
            return
        self._ferma_motore()
        vecchio = self.visualizzatore
        self.visualizzatore = None
        self._indice_notificato = None
        self._imposta_stato("fermo")
        self.frase_cambiata.emit(None)
        if vecchio is not None:
            try:
                vecchio.canvas.update()
            except Exception:
                pass

    def documento_chiuso(self, visualizzatore):
        if visualizzatore is self.visualizzatore:
            self.ferma()

    def chiudi(self):
        """Uscita dal programma: ferma tutto e libera la scheda audio"""
        self.ferma()
        if self._piper is not None:
            self._piper.ferma()
            self._piper.wait(3000)
            self._piper = None

    # --- motore comune -----------------------------------------------------
    def _ferma_motore(self):
        self._generazione += 1
        self._timer.stop()
        self._timer_velocita.stop()
        if self._piper is not None:
            self._piper.svuota_richieste()
        if self._coda is not None:
            self._coda.svuota()
            self._coda.in_pausa = False
        if self._uscita is not None:
            self._uscita.chiudi()
            self._uscita = None
        self._attese = 0
        if self._tts is not None and self.motore() == "sistema":
            self._salta_ready = True
            self._tts.stop()
        self._uccidi_processo()

    def _vai_a(self, indice: int, mantieni_pausa: bool = False):
        """(Ri)comincia a leggere dalla frase `indice`"""
        era_in_pausa = mantieni_pausa and self.stato == "pausa"
        self._ferma_motore()
        self._indice = indice
        self._indice_notificato = None
        self._notifica_frase(indice)
        m = self.motore()
        if m == "piper":
            self._avvia_piper(era_in_pausa)
        elif m in ("sistema", "espeak"):
            if era_in_pausa:
                self._imposta_stato("pausa")   # riparte da questa frase con ▶
            else:
                self._imposta_stato("lettura")
                # breve attesa: lo stop della frase precedente deve arrivare prima
                g = self._generazione
                QTimer.singleShot(120 if m == "sistema" else 0,
                                  lambda: self._parla_indice(indice)
                                  if g == self._generazione and self.stato == "lettura" else None)
        else:
            self.errore.emit("Voce non valida: scegline un'altra.")
            self.ferma()

    # --- Piper -----------------------------------------------------------------
    def _avvia_piper(self, in_pausa: bool = False):
        modello = self.voce.split(":", 1)[1]
        if not os.path.exists(modello):
            self.errore.emit(f"Il file della voce non esiste più:\n{modello}")
            self.ferma()
            return
        self._prossima_richiesta = self._indice
        self._imposta_stato("pausa" if in_pausa else "lettura")
        if self._piper is None or self._piper_modello != modello or not self._piper.isRunning():
            if self._piper is not None:
                self._piper.ferma()
                self._piper.wait(3000)
            self._piper_modello = modello
            self._piper_frequenza = 0
            self._piper = SintetizzatorePiper(modello, self)
            self._piper.caricata.connect(self._piper_caricata)
            self._piper.audio_pronto.connect(self._piper_audio)
            self._piper.errore.connect(self._piper_errore)
            self._imposta_stato("preparazione")
            self._piper.start()
            return
        self._prepara_uscita()

    def _piper_caricata(self, frequenza: int):
        if self.sender() is not self._piper:
            return
        self._piper_frequenza = frequenza
        if self.stato == "preparazione":
            self._imposta_stato("lettura")
            self._prepara_uscita()

    def _prepara_uscita(self):
        if self._piper_frequenza <= 0:
            return
        if self._coda is None or self._coda.frequenza != self._piper_frequenza:
            self._coda = CodaAudio(self._piper_frequenza)
        self._coda.svuota()
        self._coda.in_pausa = self.stato == "pausa"
        if self._uscita is None:
            try:
                self._uscita = apri_uscita_audio(self._coda)
            except Exception as e:
                self.errore.emit(str(e))
                self.ferma()
                return
        self._timer.start()
        self._rifornisci()

    def _rifornisci(self):
        if self._piper is None or self._coda is None or self.stato == "fermo":
            return
        scala = 1.0 / self.velocita
        while self._attese < self.ANTICIPO_FRASI and \
                self._coda.secondi_in_coda() < self.ANTICIPO_SECONDI:
            f = self._frase(self._prossima_richiesta)
            if f is None:
                break
            self._piper.richiedi(self._generazione, self._prossima_richiesta, f.testo, scala)
            self._prossima_richiesta += 1
            self._attese += 1

    def _piper_audio(self, generazione: int, indice: int, audio: bytes):
        if generazione != self._generazione or self._coda is None:
            return
        self._attese = max(0, self._attese - 1)
        if audio:
            self._coda.aggiungi(indice, audio)
        self._rifornisci()

    def _piper_errore(self, testo: str):
        if self.sender() is self._piper and self._piper_frequenza <= 0:
            self._piper = None           # caricamento fallito: si ricrea al prossimo avvio
            self._piper_modello = None
        self.errore.emit(testo)
        if self.stato in ("preparazione",) or self._piper is None:
            self.ferma()

    def _controlla(self):
        if self._coda is None or self.stato == "fermo":
            return
        corrente = self._coda.frase_in_corso
        if corrente is not None:
            self._notifica_frase(corrente)
            self._rifornisci()
        if (self.stato == "lettura" and self._attese == 0 and self._coda.vuota()
                and self._frase(self._prossima_richiesta) is None):
            # tutto letto: si lascia finire il buffer della scheda audio
            QTimer.singleShot(250, self._fine_naturale)
            self._timer.stop()

    def _fine_naturale(self):
        if self.stato == "lettura":
            self.ferma()
            self.terminata.emit()

    # --- voce di sistema e eSpeak --------------------------------------------
    def _parla_indice(self, indice: int):
        f = self._frase(indice)
        if f is None:
            self._fine_naturale()
            return
        self._notifica_frase(indice)
        m = self.motore()
        if m == "sistema":
            tts = self._sistema_tts()
            if tts is None:
                self.errore.emit("Le voci di sistema non sono disponibili.")
                self.ferma()
                return
            nome = self.voce.split(":", 1)[1]
            if nome:
                for v in tts.availableVoices():
                    if v.name() == nome:
                        if tts.voice().name() != nome:
                            tts.setVoice(v)
                        break
            tts.setRate(max(-1.0, min(1.0, self.velocita - 1.0)))
            self._salta_ready = False
            tts.say(f.testo)
        elif m == "espeak":
            from PyQt5.QtCore import QProcess
            eseguibile = percorso_espeak()
            if not eseguibile:
                self.errore.emit("eSpeak NG non è installato.")
                self.ferma()
                return
            self._uccidi_processo()
            p = QProcess(self)
            generazione = self._generazione
            p.finished.connect(lambda *_a, g=generazione, i=indice: self._espeak_finito(g, i))
            p.start(eseguibile, ["-v", "it", "-s", str(int(165 * self.velocita)), f.testo])
            self._processo = p

    def _tts_stato(self, stato):
        from PyQt5.QtTextToSpeech import QTextToSpeech
        if stato == QTextToSpeech.BackendError:
            self.errore.emit("Errore della voce di sistema.")
            self.ferma()
            return
        if stato != QTextToSpeech.Ready or self._salta_ready:
            return
        if self.stato == "lettura" and self.motore() == "sistema":
            QTimer.singleShot(0, lambda: self._parla_indice(self._indice + 1)
                              if self.stato == "lettura" else None)

    def _espeak_finito(self, generazione: int, indice: int):
        if generazione != self._generazione or self.stato != "lettura":
            return
        if indice == self._indice:
            self._parla_indice(indice + 1)

    def _uccidi_processo(self):
        if self._processo is not None:
            p, self._processo = self._processo, None
            try:
                p.finished.disconnect()
            except Exception:
                pass
            try:
                p.kill()
                p.waitForFinished(500)
            except Exception:
                pass
            p.deleteLater()


class ScaricatoreVoce(QThread):
    """Scarica (una sola volta) i due file di una voce Piper: .onnx e .onnx.json"""
    avanzamento = pyqtSignal(int, str)
    finito = pyqtSignal(bool, str)

    def __init__(self, url_modello: str, cartella: Path, parent=None):
        super().__init__(parent)
        self.url_modello = url_modello
        self.cartella = cartella
        self._annulla = False

    def annulla(self):
        self._annulla = True

    def run(self):
        import urllib.request
        nome = self.url_modello.rsplit("/", 1)[-1]
        parziali = []
        try:
            for url, dest in ((self.url_modello + ".json", self.cartella / (nome + ".json")),
                              (self.url_modello, self.cartella / nome)):
                parziale = dest.with_name(dest.name + ".part")
                parziali.append(parziale)
                richiesta = urllib.request.Request(url, headers={"User-Agent": "PDFstudydesk"})
                with urllib.request.urlopen(richiesta, timeout=60) as risposta, \
                        open(parziale, "wb") as f:
                    totale = int(risposta.headers.get("Content-Length") or 0)
                    letti = 0
                    while True:
                        if self._annulla:
                            raise RuntimeError("download annullato")
                        blocco = risposta.read(256 * 1024)
                        if not blocco:
                            break
                        f.write(blocco)
                        letti += len(blocco)
                        if totale:
                            self.avanzamento.emit(int(letti * 100 / totale),
                                                  f"{dest.name}: {letti // 1048576} / "
                                                  f"{totale // 1048576} MB")
            for parziale in parziali:
                os.replace(parziale, parziale.with_name(parziale.name[:-5]))
            self.finito.emit(True, nome)
        except Exception as e:
            for parziale in parziali:
                try:
                    parziale.unlink()
                except Exception:
                    pass
            self.finito.emit(False, str(e))


class FinestraVoci(QDialog):
    """Installazione di Piper e gestione delle voci (tutte in locale)"""

    def __init__(self, parent, lettura: "LetturaVocale"):
        super().__init__(parent)
        self.setWindowTitle("Voci per la lettura ad alta voce")
        self.resize(640, 620)
        self.lettura = lettura
        self._scaricatore = None
        self._processo = None
        lay = QVBoxLayout(self)

        titolo = QLabel("<b>Piper</b> — voci naturali, funziona interamente sul computer "
                        "(la rete serve solo per installarlo e scaricare la voce, una volta)")
        titolo.setWordWrap(True)
        lay.addWidget(titolo)
        riga = QHBoxLayout()
        self.label_piper = QLabel()
        riga.addWidget(self.label_piper, 1)
        self.btn_installa = QPushButton("📦 Installa Piper")
        self.btn_installa.setToolTip("Esegue: pip install piper-tts sounddevice")
        self.btn_installa.clicked.connect(self.installa_piper)
        riga.addWidget(self.btn_installa)
        lay.addLayout(riga)
        self.log = QPlainTextEdit()
        self.log.setReadOnly(True)
        self.log.setMaximumHeight(120)
        self.log.hide()
        lay.addWidget(self.log)

        lay.addWidget(QLabel("Voci Piper installate:"))
        self.lista = QListWidget()
        lay.addWidget(self.lista, 1)
        riga = QHBoxLayout()
        self.btn_elimina = QPushButton("🗑 Elimina voce")
        self.btn_elimina.clicked.connect(self.elimina_voce)
        riga.addWidget(self.btn_elimina)
        btn_importa = QPushButton("📁 Importa voce da file .onnx…")
        btn_importa.setToolTip("Per installare una voce scaricata altrove (servono il file .onnx "
                               "e, nella stessa cartella, il suo .onnx.json)")
        btn_importa.clicked.connect(self.importa_voce)
        riga.addWidget(btn_importa)
        btn_cartella = QPushButton("📂 Apri cartella voci")
        btn_cartella.clicked.connect(lambda: QDesktopServices.openUrl(
            QUrl.fromLocalFile(str(_cartella_voci_piper()))))
        riga.addWidget(btn_cartella)
        riga.addStretch()
        lay.addLayout(riga)

        lay.addWidget(QLabel("Scarica una voce italiana (una volta sola, poi resta sul computer):"))
        riga = QHBoxLayout()
        self.combo_scarica = QComboBox()
        for chiave, dati in VOCI_PIPER_SCARICABILI.items():
            self.combo_scarica.addItem(dati["nome"], chiave)
        riga.addWidget(self.combo_scarica, 1)
        self.btn_scarica = QPushButton("⬇ Scarica")
        self.btn_scarica.clicked.connect(self.scarica_voce)
        riga.addWidget(self.btn_scarica)
        lay.addLayout(riga)
        self.barra = QProgressBar()
        self.barra.hide()
        lay.addWidget(self.barra)
        self.label_scarica = QLabel()
        self.label_scarica.setStyleSheet("color:#7f8c8d;")
        lay.addWidget(self.label_scarica)

        nota = QLabel("Le voci hanno ciascuna la propria licenza (indicata nel file MODEL_CARD "
                      "della voce): per l'uso personale vanno tutte bene.")
        nota.setWordWrap(True)
        nota.setStyleSheet("color:#7f8c8d;")
        lay.addWidget(nota)

        lay.addWidget(QLabel("<b>Altre voci</b> (riserva, qualità inferiore)"))
        self.label_altre = QLabel()
        self.label_altre.setWordWrap(True)
        lay.addWidget(self.label_altre)

        btn_chiudi = QPushButton("Chiudi")
        btn_chiudi.clicked.connect(self.accept)
        riga = QHBoxLayout()
        riga.addStretch()
        riga.addWidget(btn_chiudi)
        lay.addLayout(riga)
        self.aggiorna()

    def aggiorna(self):
        versione = versione_piper()
        if versione:
            self.label_piper.setText(f"✅ Piper installato (versione {versione})")
            self.btn_installa.setText("📦 Aggiorna Piper")
        else:
            self.label_piper.setText("⚠️ Piper non è installato")
            self.btn_installa.setText("📦 Installa Piper")
        try:
            import sounddevice  # noqa: F401
            audio = "audio: sounddevice"
        except Exception:
            audio = "audio: QtMultimedia (consigliato installare «sounddevice»)"
        self.label_piper.setText(self.label_piper.text() + f" · {audio}")
        self.lista.clear()
        for p in elenco_voci_piper():
            try:
                mb = p.stat().st_size / 1048576
            except Exception:
                mb = 0
            it = QListWidgetItem(f"{p.stem}   ({mb:.0f} MB)")
            it.setData(Qt.UserRole, str(p))
            self.lista.addItem(it)
        if not self.lista.count():
            it = QListWidgetItem("(nessuna: scaricane una qui sotto)")
            it.setFlags(Qt.NoItemFlags)
            self.lista.addItem(it)
        self.btn_elimina.setEnabled(bool(elenco_voci_piper()))
        altre = []
        tts = self.lettura._sistema_tts()
        if tts is not None:
            try:
                nomi = [v.name() for v in tts.availableVoices()]
            except Exception:
                nomi = []
            altre.append("Voci di sistema: " + (", ".join(nomi) if nomi else "motore presente"))
        else:
            altre.append("Voci di sistema: non disponibili"
                         + ("" if IS_WINDOWS else " (su Linux servono speech-dispatcher e il "
                            "modulo Qt «QtTextToSpeech»)"))
        altre.append("eSpeak NG: " + ("presente" if percorso_espeak() else "non installato"))
        self.label_altre.setText("\n".join(altre))

    # --- installazione di Piper ---------------------------------------------
    @staticmethod
    def _python_console() -> str:
        """Con pythonw.exe (.pyw su Windows) pip non ha dove scrivere: si usa python.exe"""
        exe = sys.executable
        if IS_WINDOWS and os.path.basename(exe).lower() == "pythonw.exe":
            cand = os.path.join(os.path.dirname(exe), "python.exe")
            if os.path.exists(cand):
                return cand
        return exe

    def installa_piper(self, forza_sistema: bool = False):
        from PyQt5.QtCore import QProcess
        if self._processo is not None:
            return
        argomenti = ["-m", "pip", "install", "--upgrade", "piper-tts", "sounddevice"]
        in_venv = sys.prefix != getattr(sys, "base_prefix", sys.prefix)
        if not in_venv:
            argomenti.append("--user")
        if forza_sistema:
            argomenti.append("--break-system-packages")
        self.log.show()
        self.log.appendPlainText("$ " + " ".join([os.path.basename(self._python_console())] + argomenti))
        self.btn_installa.setEnabled(False)
        p = QProcess(self)
        p.setProcessChannelMode(QProcess.MergedChannels)
        p.readyReadStandardOutput.connect(
            lambda: self.log.appendPlainText(bytes(p.readAllStandardOutput()).decode(
                "utf-8", "replace").rstrip()))
        p.finished.connect(lambda codice, _s: self._installazione_finita(codice))
        self._processo = p
        p.start(self._python_console(), argomenti)

    def _installazione_finita(self, codice: int):
        testo = self.log.toPlainText()
        self._processo = None
        self.btn_installa.setEnabled(True)
        self.aggiorna()
        if codice == 0 and versione_piper():
            QMessageBox.information(self, "Piper", "Piper è installato. Ora scarica una voce "
                                                   "italiana (o importala da file).")
            return
        if "externally-managed" in testo and "--break-system-packages" not in testo:
            if QMessageBox.question(
                    self, "Installazione",
                    "Il Python di sistema blocca le installazioni con pip.\n\n"
                    "Si può riprovare installando solo per il tuo utente (opzione "
                    "--break-system-packages insieme a --user: non tocca i file di sistema).\n\n"
                    "Riprovare?", QMessageBox.Yes | QMessageBox.No) == QMessageBox.Yes:
                self.installa_piper(forza_sistema=True)
            return
        QMessageBox.warning(self, "Installazione non riuscita",
                            "Non è stato possibile installare Piper da qui (vedi i messaggi).\n\n"
                            "Da terminale: pip install piper-tts sounddevice")

    # --- voci -----------------------------------------------------------------
    def scarica_voce(self):
        if self._scaricatore is not None:
            self._scaricatore.annulla()
            return
        chiave = self.combo_scarica.currentData()
        dati = VOCI_PIPER_SCARICABILI.get(chiave)
        if not dati:
            return
        self.barra.setValue(0)
        self.barra.show()
        self.label_scarica.setText("Download in corso…")
        self.btn_scarica.setText("✖ Annulla")
        s = ScaricatoreVoce(dati["url"], _cartella_voci_piper(), self)
        s.avanzamento.connect(lambda v, t: (self.barra.setValue(v), self.label_scarica.setText(t)))
        s.finito.connect(self._download_finito)
        self._scaricatore = s
        s.start()

    def _download_finito(self, ok: bool, testo: str):
        self._scaricatore = None
        self.btn_scarica.setText("⬇ Scarica")
        self.barra.hide()
        if ok:
            self.label_scarica.setText(f"✅ Voce installata: {testo}")
        else:
            self.label_scarica.setText("")
            QMessageBox.warning(self, "Download non riuscito",
                                f"Impossibile scaricare la voce:\n\n{testo}\n\n"
                                "In alternativa scarica a mano i file .onnx e .onnx.json da "
                                "huggingface.co/rhasspy/piper-voices (cartella it/it_IT) e usa "
                                "«Importa voce da file».")
        self.aggiorna()

    def importa_voce(self):
        origine, _ = QFileDialog.getOpenFileName(self, "Scegli il modello della voce",
                                                 str(Path.home()), "Voce Piper (*.onnx)")
        if not origine:
            return
        json_origine = origine + ".json"
        if not os.path.exists(json_origine):
            QMessageBox.warning(self, "Importa voce",
                                f"Manca il file di configurazione:\n{json_origine}\n\n"
                                "Deve stare nella stessa cartella del file .onnx.")
            return
        dest = _cartella_voci_piper() / os.path.basename(origine)
        try:
            shutil.copy2(origine, dest)
            shutil.copy2(json_origine, str(dest) + ".json")
        except Exception as e:
            QMessageBox.warning(self, "Importa voce", f"Copia non riuscita:\n{e}")
            return
        self.aggiorna()

    def elimina_voce(self):
        it = self.lista.currentItem()
        percorso = it.data(Qt.UserRole) if it is not None else None
        if not percorso:
            return
        if QMessageBox.question(self, "Elimina voce",
                                f"Eliminare la voce «{Path(percorso).stem}»?",
                                QMessageBox.Yes | QMessageBox.No) != QMessageBox.Yes:
            return
        if self.lettura.voce == f"piper:{percorso}":
            self.lettura.ferma()
        for p in (percorso, percorso + ".json"):
            try:
                os.remove(p)
            except Exception:
                pass
        self.aggiorna()

    def done(self, r):
        if self._scaricatore is not None:
            self._scaricatore.annulla()
            self._scaricatore.wait(3000)
        super().done(r)


class ListaPagineOrganizza(QListWidget):
    """Miniature delle pagine disposte a griglia, riordinabili trascinandole.
    Il trascinamento e' gestito a mano (startDrag/dropEvent) cosi' lo spostamento
    e' sempre un riordino, anche con piu' pagine selezionate, e mai una copia o
    una cancellazione involontaria."""
    spostate = pyqtSignal()
    sta_per_spostare = pyqtSignal()
    zoom_richiesto = pyqtSignal(int)
    area_cambiata = pyqtSignal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setViewMode(QListView.ListMode)
        self.setFlow(QListView.LeftToRight)
        self.setWrapping(True)
        self.setResizeMode(QListView.Adjust)
        self.setUniformItemSizes(False)
        self.setSpacing(6)
        self.setSelectionMode(QAbstractItemView.ExtendedSelection)
        self.setDragEnabled(True)
        self.setAcceptDrops(True)
        self.viewport().setAcceptDrops(True)
        self.setDropIndicatorShown(False)
        self.setDragDropMode(QAbstractItemView.DragDrop)
        self.setVerticalScrollMode(QAbstractItemView.ScrollPerPixel)
        self.setAutoScroll(True)
        self.setAutoScrollMargin(40)
        self._indicatore: Optional[QRect] = None
        self.verticalScrollBar().valueChanged.connect(lambda *_: self.area_cambiata.emit())
        # Scorrimento morbido: la rotellina non salta di una riga intera di
        # miniature (comportamento di Qt), ma la vista scivola verso la meta
        self._animazione = QVariantAnimation(self)
        self._animazione.setDuration(230)
        self._animazione.setEasingCurve(QEasingCurve.OutCubic)
        self._animazione.valueChanged.connect(
            lambda v: self.verticalScrollBar().setValue(int(round(v))))
        self._animazione.finished.connect(lambda: self.area_cambiata.emit())
        self._meta = 0.0
        self.verticalScrollBar().sliderPressed.connect(self.ferma_scorrimento)

    # --- trascinamento ------------------------------------------------
    def startDrag(self, azioni):
        righe = sorted(self.row(it) for it in self.selectedItems())
        if not righe:
            return
        drag = QDrag(self)
        mime = QMimeData()
        mime.setData("application/x-organizza-pagine", ",".join(map(str, righe)).encode())
        drag.setMimeData(mime)
        tile = self.item(righe[0]).data(Qt.UserRole + 2)
        lato = max(60, min(140, self.iconSize().width() // 2))
        pm = (tile.scaled(lato, int(lato * 1.3), Qt.KeepAspectRatio, Qt.SmoothTransformation)
              if isinstance(tile, QPixmap) and not tile.isNull() else QPixmap())
        if len(righe) > 1 and not pm.isNull():
            p = QPainter(pm)
            p.setRenderHint(QPainter.Antialiasing)
            p.setBrush(QColor("#2586c7"))
            p.setPen(Qt.NoPen)
            p.drawEllipse(QRectF(pm.width() - 30, 2, 28, 28))
            p.setPen(Qt.white)
            f = p.font()
            f.setBold(True)
            p.setFont(f)
            p.drawText(QRectF(pm.width() - 30, 2, 28, 28), Qt.AlignCenter, str(len(righe)))
            p.end()
        if not pm.isNull():
            drag.setPixmap(pm)
            drag.setHotSpot(QPoint(pm.width() // 2, pm.height() // 3))
        drag.exec_(Qt.MoveAction)
        self._indicatore = None
        self.viewport().update()

    def _da_me(self, evento) -> bool:
        return evento.source() is self and evento.mimeData().hasFormat("application/x-organizza-pagine")

    def dragEnterEvent(self, evento):
        if self._da_me(evento):
            evento.setDropAction(Qt.MoveAction)
            evento.accept()
        else:
            evento.ignore()

    def dragMoveEvent(self, evento):
        if not self._da_me(evento):
            evento.ignore()
            return
        super().dragMoveEvent(evento)       # scorrimento automatico vicino ai bordi
        indice = self.indice_inserimento(evento.pos())
        self._indicatore = self._rect_indicatore(indice)
        self.viewport().update()
        evento.setDropAction(Qt.MoveAction)
        evento.accept()

    def dragLeaveEvent(self, evento):
        self._indicatore = None
        self.viewport().update()
        super().dragLeaveEvent(evento)

    def dropEvent(self, evento):
        self._indicatore = None
        self.viewport().update()
        if not self._da_me(evento):
            evento.ignore()
            return
        righe = sorted(self.row(it) for it in self.selectedItems())
        destinazione = self.indice_inserimento(evento.pos())
        # azione "copia" verso Qt: nessuno rimuove nulla dopo il drop, il riordino e' gia' fatto
        evento.setDropAction(Qt.CopyAction)
        evento.accept()
        self.sposta_righe(righe, destinazione)

    def sposta_righe(self, righe: list, destinazione: int):
        """Porta le righe indicate (in blocco, nell'ordine attuale) prima della
        riga `destinazione` (= count() per metterle in fondo)."""
        righe = sorted(set(r for r in righe if 0 <= r < self.count()))
        if not righe:
            return
        destinazione = max(0, min(destinazione, self.count()))
        nuova_pos = destinazione - sum(1 for r in righe if r < destinazione)
        if righe == list(range(nuova_pos, nuova_pos + len(righe))):
            return              # gia' li'
        self.sta_per_spostare.emit()
        elementi = [self.takeItem(r) for r in reversed(righe)][::-1]
        for k, it in enumerate(elementi):
            self.insertItem(nuova_pos + k, it)
        self.clearSelection()
        for it in elementi:
            it.setSelected(True)
        self.setCurrentItem(elementi[0], QItemSelectionModel.NoUpdate)
        self.scrollToItem(elementi[0])
        self.spostate.emit()

    def indice_inserimento(self, pos: QPoint) -> int:
        """Posizione di inserimento (prima di quale riga) per il punto indicato"""
        n = self.count()
        if n == 0:
            return 0
        sp = self.spacing()
        rects = [self.visualItemRect(self.item(r)) for r in range(n)]
        in_linea = [r for r in range(n)
                    if rects[r].top() - sp <= pos.y() <= rects[r].bottom() + sp]
        if not in_linea:
            return 0 if pos.y() < rects[0].top() else n
        for r in in_linea:
            if pos.x() < rects[r].center().x():
                return r
        return in_linea[-1] + 1

    def _rect_indicatore(self, indice: int) -> Optional[QRect]:
        n = self.count()
        if n == 0:
            return None
        if indice < n:
            rc = self.visualItemRect(self.item(indice))
            x = max(0, rc.left() - 3)
        else:
            rc = self.visualItemRect(self.item(n - 1))
            x = rc.right() - 1
        return QRect(x, rc.top(), 4, rc.height())

    def paintEvent(self, evento):
        super().paintEvent(evento)
        if self._indicatore is not None:
            p = QPainter(self.viewport())
            p.fillRect(self._indicatore, QColor("#e74c3c"))
            p.end()

    # --- zoom con Ctrl+rotella ---------------------------------------
    def wheelEvent(self, evento):
        if evento.modifiers() & Qt.ControlModifier:
            d = evento.angleDelta().y()
            if d:
                self.zoom_richiesto.emit(1 if d > 0 else -1)
            evento.accept()
            return
        barra = self.verticalScrollBar()
        pixel = evento.pixelDelta().y()
        if pixel:
            # touchpad / rotellina ad alta risoluzione: movimento gia' continuo
            self.ferma_scorrimento()
            barra.setValue(barra.value() - pixel)
            evento.accept()
            return
        angolo = evento.angleDelta().y()
        if not angolo:
            super().wheelEvent(evento)
            return
        self.scorri_di(-angolo / 120.0 * self.passo_rotellina())
        evento.accept()

    def passo_rotellina(self) -> int:
        """Pixel per scatto di rotellina: circa un terzo di riga, mai troppo poco
        ne' troppo (prima Qt avanzava di una riga intera)"""
        h = self.gridSize().height() if self.gridSize().isValid() else 200
        return max(60, min(180, int(h * 0.33)))

    def scorri_di(self, delta: float):
        barra = self.verticalScrollBar()
        partenza = self._meta if self.scorrimento_in_corso() else float(barra.value())
        meta = max(float(barra.minimum()), min(float(barra.maximum()), partenza + delta))
        self._meta = meta
        self._animazione.stop()
        self._animazione.setStartValue(float(barra.value()))
        self._animazione.setEndValue(meta)
        self._animazione.start()

    def scorrimento_in_corso(self) -> bool:
        return self._animazione.state() == QAbstractAnimation.Running

    def ferma_scorrimento(self):
        if self.scorrimento_in_corso():
            self._animazione.stop()

    def updateGeometries(self):
        super().updateGeometries()
        # Qt imposta il passo della barra a una riga intera: frecce e tastiera
        # avanzano invece di poco
        self.verticalScrollBar().setSingleStep(max(20, self.passo_rotellina() // 2))

    def keyPressEvent(self, evento):
        if evento.key() in (Qt.Key_PageDown, Qt.Key_PageUp) and not evento.modifiers():
            pagina = self.viewport().height() * 0.9
            self.scorri_di(pagina if evento.key() == Qt.Key_PageDown else -pagina)
            evento.accept()
            return
        self.ferma_scorrimento()
        super().keyPressEvent(evento)

    def mousePressEvent(self, evento):
        self.ferma_scorrimento()
        super().mousePressEvent(evento)

    def resizeEvent(self, evento):
        super().resizeEvent(evento)
        self.area_cambiata.emit()


class DelegatoMiniaturaPagina(QStyledItemDelegate):
    """Disegna le miniature della finestra «Organizza pagine». Il disegnatore
    standard di Qt ricorda la dimensione delle caselle calcolata all'inizio e,
    ingrandendo, mostrava solo la parte centrale della pagina: qui la casella
    e l'immagine hanno sempre la dimensione attuale."""

    def __init__(self, finestra):
        super().__init__(finestra)
        self.finestra = finestra

    def sizeHint(self, opzione, indice):
        f = self.finestra
        return QSize(f.lato + 18, f.lato + f.ALTEZZA_ETICHETTA + 14)

    def paint(self, painter, opzione, indice):
        painter.save()
        painter.setRenderHint(QPainter.Antialiasing)
        rc = QRectF(opzione.rect).adjusted(2, 2, -2, -2)
        if opzione.state & QStyle.State_Selected:
            painter.setPen(Qt.NoPen)
            painter.setBrush(QColor(37, 134, 199, 190))
            painter.drawRoundedRect(rc, 6, 6)
        elif opzione.state & QStyle.State_MouseOver:
            painter.setPen(Qt.NoPen)
            painter.setBrush(QColor(255, 255, 255, 28))
            painter.drawRoundedRect(rc, 6, 6)
        tile = indice.data(Qt.UserRole + 2)
        if isinstance(tile, QPixmap) and not tile.isNull():
            f = self.finestra
            w, h = f.lato, f.lato + f.ALTEZZA_ETICHETTA
            if tile.width() != w or tile.height() != h:
                # miniatura non ancora ricomposta alla nuova dimensione: scalata
                tile = tile.scaled(w, h, Qt.KeepAspectRatio, Qt.SmoothTransformation)
            x = opzione.rect.x() + (opzione.rect.width() - tile.width()) // 2
            y = opzione.rect.y() + (opzione.rect.height() - tile.height()) // 2
            painter.setRenderHint(QPainter.SmoothPixmapTransform)
            painter.drawPixmap(x, y, tile)
        painter.restore()


class FinestraOrganizzaPagine(QDialog):
    """Finestra separata con le miniature di tutte le pagine del PDF: si
    riordinano trascinandole, si eliminano (Canc), si ingrandiscono/riducono
    (cursore, pulsanti, Ctrl+rotella, Ctrl++ / Ctrl+-). Il PDF viene modificato
    solo con «Salva» o «Salva con nome…»."""
    LATO_MIN = 80
    LATO_MAX = 720
    LATO_DEFAULT = 170
    ALTEZZA_ETICHETTA = 22
    RUOLO_INDICE = Qt.UserRole
    RUOLO_LATO = Qt.UserRole + 1
    RUOLO_TILE = Qt.UserRole + 2
    MS_PER_GIRO = 14        # tempo massimo di rendering per giro, poi si lascia respirare la finestra

    def __init__(self, parent, percorso: str, nome: str, salva_cb,
                 consenti_sovrascrivi: bool = True, pagina_corrente: int = 0):
        super().__init__(parent)
        self.setWindowTitle(f"Organizza pagine — {nome}")
        self.setWindowFlags(self.windowFlags() | Qt.WindowMaximizeButtonHint
                            | Qt.WindowMinimizeButtonHint)
        self.resize(1100, 820)
        self.percorso = percorso
        self.salva_cb = salva_cb
        self.consenti_sovrascrivi = consenti_sovrascrivi
        self.doc = fitz.open(percorso)
        self.n_orig = self.doc.page_count
        self.dimensioni = [(self.doc[i].rect.width, self.doc[i].rect.height)
                           for i in range(self.n_orig)]
        self._cache: Dict[int, QImage] = {}     # indice originale -> immagine renderizzata
        self._storia: List[list] = []           # per Annulla (Ctrl+Z)
        self._salvato = False
        self.settings = crea_impostazioni()
        try:
            lato = int(self.settings.value("organizza_pagine_lato", self.LATO_DEFAULT))
        except (TypeError, ValueError):
            lato = self.LATO_DEFAULT
        self.lato = max(self.LATO_MIN, min(self.LATO_MAX, lato))
        # dimensione scelta dall'utente; quella effettiva (self.lato) non supera mai
        # lo spazio visibile, altrimenti Qt mostra solo una porzione della pagina
        self._lato_voluto = self.lato

        lay = QVBoxLayout(self)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.setSpacing(6)

        # --- barra in alto
        barra = QHBoxLayout()
        self.btn_elimina = QPushButton("🗑 Elimina selezionate")
        self.btn_elimina.setToolTip("Elimina le pagine selezionate (Canc)")
        self.btn_elimina.clicked.connect(self.elimina_selezionate)
        barra.addWidget(self.btn_elimina)
        self.btn_annulla = QPushButton("↶ Annulla")
        self.btn_annulla.setToolTip("Annulla l'ultima operazione (Ctrl+Z)")
        self.btn_annulla.clicked.connect(self.annulla)
        barra.addWidget(self.btn_annulla)
        self.btn_ripristina = QPushButton("⟲ Ordine originale")
        self.btn_ripristina.setToolTip("Rimette tutte le pagine, nell'ordine del file")
        self.btn_ripristina.clicked.connect(self.ripristina)
        barra.addWidget(self.btn_ripristina)
        barra.addStretch()

        barra.addWidget(QLabel("Dimensione:"))
        self.btn_riduci = QPushButton("−")
        self.btn_riduci.setFixedWidth(32)
        self.btn_riduci.setToolTip("Riduci le miniature (Ctrl+-, Ctrl+rotella)")
        self.btn_riduci.clicked.connect(lambda: self.passo_zoom(-1))
        barra.addWidget(self.btn_riduci)
        self.cursore_zoom = QSlider(Qt.Horizontal)
        self.cursore_zoom.setRange(self.LATO_MIN, self.LATO_MAX)
        self.cursore_zoom.setValue(self.lato)
        self.cursore_zoom.setFixedWidth(200)
        self.cursore_zoom.valueChanged.connect(self.imposta_lato)
        barra.addWidget(self.cursore_zoom)
        self.btn_ingrandisci = QPushButton("+")
        self.btn_ingrandisci.setFixedWidth(32)
        self.btn_ingrandisci.setToolTip("Ingrandisci le miniature (Ctrl++, Ctrl+rotella)")
        self.btn_ingrandisci.clicked.connect(lambda: self.passo_zoom(1))
        barra.addWidget(self.btn_ingrandisci)
        self.label_zoom = QLabel()
        self.label_zoom.setMinimumWidth(52)
        barra.addWidget(self.label_zoom)
        lay.addLayout(barra)

        guida = QLabel("Trascina le pagine per spostarle (Ctrl/Maiusc+clic per selezionarne "
                       "più d'una) · Canc elimina · doppio clic salva la pagina in un file · "
                       "tasto destro per altre azioni · Ctrl+rotella ingrandisce/riduce")
        guida.setStyleSheet("color:#7f8c8d;")
        guida.setWordWrap(True)
        lay.addWidget(guida)

        # --- miniature
        self.lista = ListaPagineOrganizza(self)
        self.lista.spostate.connect(self._dopo_modifica)
        self.lista.sta_per_spostare.connect(self._registra_storia)
        self.lista.zoom_richiesto.connect(self.passo_zoom)
        self.lista.area_cambiata.connect(self._programma_rendering)
        self.lista.area_cambiata.connect(self._adatta_allo_spazio)
        self.lista.itemSelectionChanged.connect(self._aggiorna_stato)
        self.lista.setContextMenuPolicy(Qt.CustomContextMenu)
        self.lista.customContextMenuRequested.connect(self._menu_contestuale)
        self.lista.itemDoubleClicked.connect(
            lambda it: self.salva_pagine([it.data(self.RUOLO_INDICE)]))
        self.lista.setStyleSheet(
            "QListWidget { background: #5a6068; }")
        self.lista.setMouseTracking(True)
        self.lista.setItemDelegate(DelegatoMiniaturaPagina(self))
        lay.addWidget(self.lista, 1)

        # --- barra in basso
        basso = QHBoxLayout()
        self.label_stato = QLabel()
        basso.addWidget(self.label_stato)
        basso.addStretch()
        self.btn_chiudi = QPushButton("Chiudi")
        self.btn_chiudi.clicked.connect(self.reject)
        basso.addWidget(self.btn_chiudi)
        self.btn_salva_nome = QPushButton("💾 Salva con nome…")
        self.btn_salva_nome.setToolTip("Scrive il PDF riorganizzato in un nuovo file; "
                                       "l'originale resta com'è")
        self.btn_salva_nome.clicked.connect(lambda: self._salva(con_nome=True))
        basso.addWidget(self.btn_salva_nome)
        self.btn_salva = QPushButton("💾 Salva")
        self.btn_salva.setToolTip("Sovrascrive il PDF con le pagine nel nuovo ordine (Ctrl+S)")
        self.btn_salva.clicked.connect(lambda: self._salva(con_nome=False))
        if not consenti_sovrascrivi:
            self.btn_salva.setToolTip("Questo file non si può sovrascrivere: usa «Salva con nome…»")
        basso.addWidget(self.btn_salva)
        lay.addLayout(basso)

        # --- scorciatoie
        QShortcut(QKeySequence(Qt.Key_Delete), self.lista, activated=self.elimina_selezionate)
        QShortcut(QKeySequence(Qt.Key_Backspace), self.lista, activated=self.elimina_selezionate)
        QShortcut(QKeySequence("Ctrl+Z"), self, activated=self.annulla)
        QShortcut(QKeySequence("Ctrl+A"), self.lista, activated=self.lista.selectAll)
        QShortcut(QKeySequence("Ctrl+S"), self, activated=lambda: self._salva(con_nome=False))
        QShortcut(QKeySequence("Ctrl+Shift+S"), self, activated=lambda: self._salva(con_nome=True))
        for seq in ("Ctrl++", "Ctrl+="):
            QShortcut(QKeySequence(seq), self, activated=lambda: self.passo_zoom(1))
        QShortcut(QKeySequence("Ctrl+-"), self, activated=lambda: self.passo_zoom(-1))

        self._timer_render = QTimer(self)
        self._timer_render.setSingleShot(True)
        self._timer_render.timeout.connect(self._renderizza_visibili)

        self._riempi(list(range(self.n_orig)))
        self._applica_dimensioni_griglia()
        self._aggiorna_stato()
        if 0 <= pagina_corrente < self.lista.count():
            it = self.lista.item(pagina_corrente)
            self.lista.setCurrentItem(it)
            QTimer.singleShot(0, lambda: self.lista.scrollToItem(it, QAbstractItemView.PositionAtCenter))
        self._programma_rendering()

    # ------------------------------------------------------------------
    def ordine(self) -> list:
        return [self.lista.item(r).data(self.RUOLO_INDICE) for r in range(self.lista.count())]

    def modificato(self) -> bool:
        return self.ordine() != list(range(self.n_orig))

    def _riempi(self, ordine: list):
        self.lista.clear()
        for idx in ordine:
            it = QListWidgetItem()
            it.setData(self.RUOLO_INDICE, idx)
            it.setData(self.RUOLO_LATO, 0)
            it.setToolTip(f"Pagina {idx + 1} del file")
            it.setData(self.RUOLO_TILE, self._crea_tile(idx))
            self.lista.addItem(it)

    def _registra_storia(self):
        self._storia.append(self.ordine())
        if len(self._storia) > 200:
            del self._storia[0]

    def _dopo_modifica(self):
        self._aggiorna_stato()
        self._programma_rendering()

    def _aggiorna_stato(self):
        n = self.lista.count()
        eliminate = self.n_orig - n
        ordine = self.ordine()
        spostate = ordine != sorted(ordine)
        parti = [f"{n} pagine"]
        if eliminate:
            parti.append(f"{eliminate} eliminate")
        if spostate:
            parti.append("ordine modificato")
        sel = len(self.lista.selectedItems())
        if sel:
            parti.append(f"{sel} selezionate")
        self.label_stato.setText(" · ".join(parti))
        mod = self.modificato()
        self.btn_salva.setEnabled(mod and self.consenti_sovrascrivi and n > 0)
        self.btn_salva_nome.setEnabled(n > 0)
        self.btn_annulla.setEnabled(bool(self._storia))
        self.btn_ripristina.setEnabled(mod)
        self.btn_elimina.setEnabled(sel > 0)
        self.label_zoom.setText(f"{self.lato} px")

    # --- operazioni sulle pagine ---------------------------------------
    def elimina_selezionate(self):
        righe = sorted((self.lista.row(it) for it in self.lista.selectedItems()), reverse=True)
        if not righe:
            return
        if len(righe) >= self.lista.count():
            QMessageBox.warning(self, "Organizza pagine",
                                "Non si possono eliminare tutte le pagine del documento.")
            return
        self._registra_storia()
        prima = min(righe)
        for r in righe:
            self.lista.takeItem(r)
        if self.lista.count():
            it = self.lista.item(min(prima, self.lista.count() - 1))
            self.lista.setCurrentItem(it)
        self._dopo_modifica()

    def sposta_selezionate(self, destinazione: int):
        righe = [self.lista.row(it) for it in self.lista.selectedItems()]
        if not righe:
            return
        prima = self.ordine()
        self.lista.blockSignals(True)
        self.lista.sposta_righe(righe, destinazione)
        self.lista.blockSignals(False)
        if self.ordine() != prima:
            self._storia.append(prima)
        self._dopo_modifica()

    def annulla(self):
        if not self._storia:
            return
        ordine = self._storia.pop()
        self._riempi(ordine)
        self._dopo_modifica()

    def ripristina(self):
        if not self.modificato():
            return
        self._registra_storia()
        self._riempi(list(range(self.n_orig)))
        self._dopo_modifica()

    def _menu_contestuale(self, pos):
        it = self.lista.itemAt(pos)
        if it is not None and not it.isSelected():
            self.lista.clearSelection()
            it.setSelected(True)
        if not self.lista.selectedItems():
            return
        menu = QMenu(self)
        a_inizio = menu.addAction("⇤ Sposta all'inizio")
        a_fine = menu.addAction("⇥ Sposta alla fine")
        a_pos = menu.addAction("Sposta alla posizione…")
        menu.addSeparator()
        selezionate = [self.lista.item(r).data(self.RUOLO_INDICE)
                       for r in sorted(self.lista.row(x) for x in self.lista.selectedItems())]
        a_salva_pag = None
        if it is not None:
            a_salva_pag = menu.addAction(
                f"💾 Salva la pagina {it.data(self.RUOLO_INDICE) + 1} come PDF…")
        a_salva_sel = None
        if len(selezionate) > 1:
            a_salva_sel = menu.addAction(
                f"💾 Salva le {len(selezionate)} pagine selezionate in un PDF…")
        menu.addSeparator()
        a_elimina = menu.addAction("🗑 Elimina")
        scelta = menu.exec_(self.lista.viewport().mapToGlobal(pos))
        if scelta is None:
            return
        if scelta is a_salva_pag:
            self.salva_pagine([it.data(self.RUOLO_INDICE)])
        elif scelta is a_salva_sel:
            self.salva_pagine(selezionate)
        elif scelta is a_inizio:
            self.sposta_selezionate(0)
        elif scelta is a_fine:
            self.sposta_selezionate(self.lista.count())
        elif scelta is a_pos:
            n = self.lista.count()
            numero, ok = QInputDialog.getInt(
                self, "Sposta pagine",
                f"Posizione (1–{n}) prima della quale inserire le pagine selezionate\n"
                f"({n + 1} = in fondo):", 1, 1, n + 1)
            if ok:
                self.sposta_selezionate(numero - 1)
        elif scelta is a_elimina:
            self.elimina_selezionate()

    def salva_pagine(self, indici: list):
        """Salva in un nuovo PDF, col nome scelto, una pagina (o le pagine indicate,
        nell'ordine dato) del file così com'è su disco. Il documento aperto e il
        lavoro in corso nella finestra non vengono toccati."""
        if self.doc is None or not indici:
            return
        cartella = os.path.dirname(self.percorso)
        base = Path(self.percorso).stem
        if len(indici) == 1:
            proposto = f"{base} - pag. {indici[0] + 1}.pdf"
            titolo = f"Salva la pagina {indici[0] + 1} come PDF"
        else:
            proposto = f"{base} - {len(indici)} pagine.pdf"
            titolo = f"Salva {len(indici)} pagine in un PDF"
        dest, _ = QFileDialog.getSaveFileName(self, titolo, os.path.join(cartella, proposto),
                                              "File PDF (*.pdf)")
        if not dest:
            return
        if not dest.lower().endswith(".pdf"):
            dest += ".pdf"
        if os.path.normcase(os.path.abspath(dest)) == os.path.normcase(os.path.abspath(self.percorso)):
            QMessageBox.warning(self, "Salva pagina",
                                "Non si può sovrascrivere il documento che si sta organizzando: "
                                "scegli un altro nome.")
            return
        principale = self.parent()
        if (hasattr(principale, "_visualizzatore_di")
                and principale._visualizzatore_di(dest) is not None):
            QMessageBox.warning(self, "Salva pagina",
                                "Il file di destinazione è aperto in un tab: chiudilo oppure "
                                "scegli un altro nome.")
            return
        temporaneo = dest + ".tmp"
        nuovo = fitz.open()
        try:
            for i in indici:
                nuovo.insert_pdf(self.doc, from_page=int(i), to_page=int(i))
            nuovo.save(temporaneo, garbage=3, deflate=True)
            nuovo.close()
            os.replace(temporaneo, dest)
        except Exception as e:
            try:
                nuovo.close()
            except Exception:
                pass
            if os.path.exists(temporaneo):
                try:
                    os.remove(temporaneo)
                except OSError:
                    pass
            QMessageBox.critical(self, "Salva pagina", f"Impossibile salvare il PDF:\n\n{e}")
            return
        cosa = (f"Pagina {indici[0] + 1} salvata" if len(indici) == 1
                else f"{len(indici)} pagine salvate")
        self.label_stato.setText(f"💾 {cosa} in {Path(dest).name}")
        QTimer.singleShot(4000, self._aggiorna_stato)

    # --- zoom e rendering -------------------------------------------------
    def passo_zoom(self, verso: int):
        fattore = 1.15 if verso > 0 else 1 / 1.15
        nuovo = int(round(self.lato * fattore))
        if nuovo == self.lato:
            nuovo += 1 if verso > 0 else -1
        self.cursore_zoom.setValue(nuovo)

    def _lato_massimo(self) -> int:
        """Lato piu' grande con cui la miniatura (pagina + numero) sta per intero
        nell'area visibile, anche con la barra di scorrimento presente"""
        area = self.lista.contentsRect()
        barra = self.lista.style().pixelMetric(QStyle.PM_ScrollBarExtent)
        spazio = self.lista.spacing() * 2
        larghezza = area.width() - barra - 18 - spazio - 4
        altezza = area.height() - self.ALTEZZA_ETICHETTA - 14 - spazio - 4
        return max(self.LATO_MIN, min(self.LATO_MAX, larghezza, altezza))

    def _adatta_allo_spazio(self):
        """La finestra (o l'area delle miniature) ha cambiato dimensione: il
        massimo del cursore segue lo spazio disponibile e la miniatura torna,
        se possibile, alla dimensione scelta dall'utente"""
        massimo = self._lato_massimo()
        if self.cursore_zoom.maximum() != massimo:
            self.cursore_zoom.blockSignals(True)
            self.cursore_zoom.setMaximum(massimo)
            self.cursore_zoom.blockSignals(False)
        effettivo = max(self.LATO_MIN, min(self._lato_voluto, massimo))
        if effettivo != self.lato:
            self._imposta_lato_effettivo(effettivo)
        if self.cursore_zoom.value() != self.lato:
            self.cursore_zoom.blockSignals(True)
            self.cursore_zoom.setValue(self.lato)
            self.cursore_zoom.blockSignals(False)

    def imposta_lato(self, valore: int):
        """Nuova dimensione scelta dall'utente (cursore, pulsanti, Ctrl+rotella)"""
        massimo = self._lato_massimo()
        valore = max(self.LATO_MIN, min(massimo, int(valore)))
        # al massimo = "riempi lo spazio": se la finestra si allarga, la pagina cresce con essa
        self._lato_voluto = self.LATO_MAX if valore >= massimo else valore
        self.settings.setValue("organizza_pagine_lato", self._lato_voluto)
        self._imposta_lato_effettivo(valore)

    def _imposta_lato_effettivo(self, valore: int):
        if valore == self.lato:
            return
        corrente = self.lista.currentItem()
        self.lista.ferma_scorrimento()
        self.lato = valore
        self._applica_dimensioni_griglia()
        if corrente is not None:
            self.lista.scrollToItem(corrente, QAbstractItemView.PositionAtCenter)
        self._aggiorna_stato()
        self._programma_rendering()

    def _applica_dimensioni_griglia(self):
        w, h = self.lato, self.lato + self.ALTEZZA_ETICHETTA
        self.lista.setIconSize(QSize(w, h))
        self.lista.setGridSize(QSize(w + 18, h + 14))

    def _dimensioni_pagina_px(self, idx: int) -> Tuple[int, int]:
        pw, ph = self.dimensioni[idx]
        s = self.lato / max(pw, ph, 1.0)
        return max(1, int(pw * s)), max(1, int(ph * s))

    def _crea_tile(self, idx: int) -> QPixmap:
        """Miniatura completa: pagina centrata in un riquadro fisso, numero sotto"""
        w_box, h_box = self.lato, self.lato + self.ALTEZZA_ETICHETTA
        tile = QPixmap(w_box, h_box)
        tile.fill(Qt.transparent)
        wp, hp = self._dimensioni_pagina_px(idx)
        x = (w_box - wp) // 2
        y = (self.lato - hp) // 2
        p = QPainter(tile)
        p.setRenderHint(QPainter.SmoothPixmapTransform)
        p.setRenderHint(QPainter.Antialiasing)
        p.fillRect(QRect(x + 3, y + 3, wp, hp), QColor(0, 0, 0, 70))      # ombra
        img = self._cache.get(idx)
        if img is not None and not img.isNull():
            p.drawImage(QRect(x, y, wp, hp), img)
        else:
            p.fillRect(QRect(x, y, wp, hp), QColor("#f4f4f4"))
            p.setPen(QColor("#b0b0b0"))
            p.drawText(QRect(x, y, wp, hp), Qt.AlignCenter, "…")
        p.setPen(QColor("#2b2b2b"))
        p.drawRect(QRect(x, y, wp - 1, hp - 1))
        f = p.font()
        f.setPointSizeF(max(8.0, min(11.0, self.lato / 18)))
        f.setBold(True)
        p.setFont(f)
        p.setPen(Qt.white)
        p.drawText(QRect(0, self.lato + 2, w_box, self.ALTEZZA_ETICHETTA - 2),
                   Qt.AlignHCenter | Qt.AlignVCenter, f"pag. {idx + 1}")
        p.end()
        return tile

    def _programma_rendering(self):
        if not self._timer_render.isActive():
            self._timer_render.start(15)

    def _righe_nell_area(self, area: QRect) -> list:
        """Elementi la cui casella tocca l'area indicata (coordinate della vista).
        Si parte da una stima della prima riga invece di scorrere tutte le pagine:
        resta veloce anche con documenti di centinaia di pagine."""
        n = self.lista.count()
        if n == 0:
            return []
        griglia = self.lista.gridSize()
        if not griglia.isValid() or griglia.width() <= 0 or griglia.height() <= 0:
            griglia = self.lista.visualItemRect(self.lista.item(0)).size()
        colonne = max(1, self.lista.viewport().width() // max(1, griglia.width()))
        y_contenuto = self.lista.verticalScrollBar().value() + area.top()
        inizio = max(0, (y_contenuto // max(1, griglia.height()) - 1) * colonne)
        out = []
        for r in range(min(inizio, n - 1), n):
            it = self.lista.item(r)
            rc = self.lista.visualItemRect(it)
            if rc.intersects(area):
                out.append(it)
            elif rc.top() > area.bottom():
                break
        return out

    def _visibili(self) -> list:
        return self._righe_nell_area(self.lista.viewport().rect())

    def _renderizza_visibili(self):
        """Prepara le miniature: prima quelle visibili, poi quelle appena sopra e
        sotto (cosi' scorrendo sono gia' pronte). Lavora a piccoli blocchi di
        tempo per non bloccare la finestra e, mentre la vista scorre, si limita
        a ricomporre le immagini gia' pronte: il rendering vero riparte appena
        lo scorrimento rallenta."""
        if self.doc is None:
            return
        area = self.lista.viewport().rect()
        visibili = self._righe_nell_area(area)
        vicine = [it for it in self._righe_nell_area(
            area.adjusted(0, -area.height(), 0, area.height())) if it not in visibili]
        in_scorrimento = self.lista.scorrimento_in_corso()
        cronometro = QElapsedTimer()
        cronometro.start()
        ancora = False
        for it in visibili + vicine:
            idx = it.data(self.RUOLO_INDICE)
            img = self._cache.get(idx)
            poco_nitida = img is None or (not img.isNull()
                                          and max(img.width(), img.height()) < self.lato * 0.95)
            if poco_nitida:
                if not in_scorrimento and cronometro.elapsed() < self.MS_PER_GIRO:
                    self._renderizza(idx)
                    it.setData(self.RUOLO_TILE, self._crea_tile(idx))
                    it.setData(self.RUOLO_LATO, self.lato)
                    continue
                ancora = True
            if it.data(self.RUOLO_LATO) != self.lato and it in visibili:
                it.setData(self.RUOLO_TILE, self._crea_tile(idx))   # intanto la versione scalata
                it.setData(self.RUOLO_LATO, self.lato)
        if ancora:
            self._timer_render.start(60 if in_scorrimento else 1)

    def _renderizza(self, idx: int):
        try:
            pagina = self.doc[idx]
            s = self.lato / max(pagina.rect.width, pagina.rect.height, 1.0)
            pix = pagina.get_pixmap(matrix=fitz.Matrix(s, s), alpha=False)
            img = QImage(pix.samples, pix.width, pix.height, pix.stride,
                         QImage.Format_RGB888).copy()
            self._cache[idx] = img
        except Exception:
            self._cache[idx] = QImage()

    # --- salvataggio e chiusura -------------------------------------------
    def _salva(self, con_nome: bool):
        if self.lista.count() == 0:
            return
        if not con_nome and not (self.modificato() and self.consenti_sovrascrivi):
            return
        dest = None
        if con_nome:
            base = os.path.splitext(self.percorso)[0] + " (riorganizzato).pdf"
            dest, _ = QFileDialog.getSaveFileName(self, "Salva PDF riorganizzato", base,
                                                  "File PDF (*.pdf)")
            if not dest:
                return
            if not dest.lower().endswith(".pdf"):
                dest += ".pdf"
        else:
            eliminate = self.n_orig - self.lista.count()
            testo = "Sovrascrivere il PDF con le pagine nel nuovo ordine?"
            if eliminate:
                testo += (f"\n\nVerranno eliminate definitivamente {eliminate} pagine, "
                          "insieme alle evidenziazioni e alle annotazioni che contengono.")
            if QMessageBox.question(self, "Salva", testo, QMessageBox.Yes | QMessageBox.No,
                                    QMessageBox.Yes) != QMessageBox.Yes:
                return
        ordine = self.ordine()
        self._chiudi_documento()            # il file deve essere libero per la sostituzione
        if self.salva_cb(ordine, dest):
            self._salvato = True
            self.accept()
        else:
            # salvataggio non riuscito/annullato: si riprende a lavorare
            try:
                self.doc = fitz.open(self.percorso)
            except Exception:
                self.reject()
                return
            self._programma_rendering()

    def _chiudi_documento(self):
        self._timer_render.stop()
        if self.doc is not None:
            try:
                self.doc.close()
            except Exception:
                pass
            self.doc = None

    def reject(self):
        if not self._salvato and self.modificato() and self.lista.count() > 0:
            if QMessageBox.question(
                    self, "Organizza pagine",
                    "Le modifiche all'ordine delle pagine non sono state salvate.\n"
                    "Chiudere comunque?",
                    QMessageBox.Yes | QMessageBox.No, QMessageBox.No) != QMessageBox.Yes:
                return
        super().reject()

    def done(self, risultato):
        self._chiudi_documento()
        super().done(risultato)


class LettorePDF(QWidget):
    salva_blocco = True         # all'uscita ricorda i documenti aperti («Apri blocco»)
    consente_testo = True       # lo strumento "T Testo" c'e' anche nella finestra principale

    def __init__(self):
        super().__init__()
        # Raccolta di porzioni: unica e condivisa tra tutti i tab
        self.frammenti_raccolta: List[Frammento] = []
        self.settings = crea_impostazioni()
        # Formato dell'ultimo testo scritto: il prossimo parte da li'
        self.formato_testo_predefinito = (float(Config.TESTO_DIMENSIONE_PREDEFINITA), "nero", "")
        # Colore con cui si evidenzia (ricordato tra una sessione e l'altra)
        colore = self.settings.value("colore_evidenziazione", Config.COLORE_PREDEFINITO)
        self.colore_evidenziazione = (colore if colore in Config.COLORI_EVIDENZIAZIONE
                                      else Config.COLORE_PREDEFINITO)
        col_s = self.settings.value("sottolinea_colore", Config.COLORE_SOTTOLINEATURA_PREDEFINITO)
        self.sottolinea_colore = (col_s if col_s in Config.COLORI_SOTTOLINEATURA
                                  else Config.COLORE_SOTTOLINEATURA_PREDEFINITO)
        # Testo delle voci della raccolta: per intero (True) o limitato (False)
        self.raccolta_testo_intero = str(
            self.settings.value("raccolta_testo_intero", "true")).lower() in ("true", "1")
        # Raccolta gerarchica (per file di provenienza) oppure elenco piatto come in origine
        self.raccolta_gerarchica = str(
            self.settings.value("raccolta_gerarchica", "true")).lower() in ("true", "1")
        # Guida di lettura (ricordata tra una sessione e l'altra)
        modi_validi = [k for k, _ in Config.GUIDA_MODI]
        modo = self.settings.value("guida_modo", Config.GUIDA_MODO_DEFAULT)
        self.guida_modo = modo if modo in modi_validi else Config.GUIDA_MODO_DEFAULT
        ultimo = self.settings.value("guida_ultimo_modo", Config.GUIDA_MODO_DEFAULT)
        self.guida_ultimo_modo = ultimo if ultimo in modi_validi and ultimo != "off" \
            else (Config.GUIDA_MODO_DEFAULT if Config.GUIDA_MODO_DEFAULT != "off" else "freccia")
        sf = self.settings.value("sfondo_schermo_intero", Config.SFONDO_SCHERMO_INTERO_DEFAULT)
        self.sfondo_schermo_intero = (sf if sf in Config.SFONDI_SCHERMO_INTERO
                                      else Config.SFONDO_SCHERMO_INTERO_DEFAULT)
        modo_t = self.settings.value("tratto_modo", Config.TRATTO_MODO_DEFAULT)
        self.tratto_modo = modo_t if modo_t in [k for k, _ in Config.TRATTO_MODI] \
            else Config.TRATTO_MODO_DEFAULT
        # Identifica questa finestra nei drag & drop (anche tra processi diversi)
        self._id_finestra = f"{os.getpid()}-{id(self)}"

        # Le porzioni raccolte vivono anche DENTRO ciascun PDF (allegato interno).
        # All'apertura di un PDF si leggono le porzioni salvate al suo interno.
        self._percorsi_caricati: Dict[str, str] = {}   # PDF gia' letti (chiave -> percorso)
        self._percorsi_da_salvare: Dict[str, str] = {}  # PDF con modifiche non ancora scritte
        self._salvataggio_bloccato = set()   # PDF con dati interni illeggibili: non toccarli
        self._riscrittura_rifiutata = set()  # PDF per cui l'utente ha detto no alla riscrittura completa
        self._timer_salvataggio = QTimer(self)
        self._timer_salvataggio.setSingleShot(True)
        self._timer_salvataggio.timeout.connect(self._salva_porzioni_modificate)

        # Ricerca testuale: risultati, evidenziazioni per PDF e cache delle parole
        self.testo_modificato = False   # testo aggiunto a mano, non ancora scritto nel file
        self._rotazione_modificata = set()   # PDF ruotati in questa sessione
        self._modulo_modificato = set()      # PDF con campi di modulo compilati
        self.risultati_ricerca: List[dict] = []
        self.ricerca_per_pdf: Dict[str, Dict[int, list]] = {}
        self.risultato_attivo: Optional[dict] = None
        self._cache_ricerca: Dict[str, dict] = {}

        # Divisione della finestra: documento tolto dai tab e mostrato in un pannello affiancato
        self._split = None            # ultimo pannello affiancato (compatibilita')
        self._splits = []           # fino a tre pannelli affiancati: massimo quattro documenti visibili
        self._split_attivo = False    # True = il pannello affiancato e' quello su cui si lavora
        self._ombra_split = None

        # Lettura a schermo intero (F11): nasconde barra superiore, tab e pannelli laterali
        self._schermo_intero = False
        self._era_massimizzata = False

        # Cronologia dei salti (collegamenti, indice): vale tra documenti diversi.
        # Voci: (percorso del documento, indice pagina, frazione di pagina)
        self._nav_indietro: list = []
        self._nav_avanti: list = []
        # Partenza di un collegamento in corso di creazione (Ctrl+Maiusc+trascina)
        self.collegamento_in_attesa: Optional[dict] = None

        self.setAcceptDrops(True)
        self.init_ui()
        # Le frecce ▲/▼ che muovono la guida di lettura valgono per tutta la finestra,
        # senza dover cliccare sul documento e col mouse ovunque si trovi
        QApplication.instance().installEventFilter(self)

    # ------------------------------------------------------------------
    # Interfaccia
    # ------------------------------------------------------------------
    def init_ui(self):
        self.setWindowTitle(f"{Config.APP_NAME} v{Config.APP_VERSION}")
        self.resize(950, 1050)
        self.setMinimumSize(200, 150)    # finestra liberamente ridimensionabile

        layout = QVBoxLayout(self)
        layout.setSizeConstraint(QVBoxLayout.SetNoConstraint)   # il layout non impone un minimo
        layout.setSpacing(4)
        self.layout_principale = layout
        self._margini_layout = layout.contentsMargins()
        self._spaziatura_layout = layout.spacing()

        barra = QHBoxLayout()
        self.barra_superiore = barra      # le sottoclassi possono aggiungervi pulsanti
        self.btn_apri = QPushButton("📂 Apri PDF/EPUB/DOC")
        self.btn_apri.setToolTip("Apre uno o più PDF, ciascuno in un nuovo tab (Ctrl+O)")
        self.btn_apri.clicked.connect(self.apri_file)
        barra.addWidget(self.btn_apri)

        self.btn_recenti = QPushButton("🕘 Recenti")
        self.btn_recenti.setToolTip(
            f"Riapre uno degli ultimi {Config.FILE_RECENTI_MAX} file aperti, anche in sessioni precedenti")
        self.menu_recenti = MenuRecenti(self.btn_recenti)
        self.menu_recenti.aboutToShow.connect(self._popola_menu_recenti)
        self.btn_recenti.setMenu(self.menu_recenti)
        barra.addWidget(self.btn_recenti)

        self.btn_aiuto = QPushButton("❔ Help")
        self.btn_aiuto.setToolTip("Apre la guida alle funzioni del lettore")
        self.btn_aiuto.clicked.connect(self.mostra_help)
        barra.addWidget(self.btn_aiuto)

        self.btn_salva = QPushButton("💾 Salva con nome…")
        self.btn_salva.setToolTip(
            "Salva il PDF con le modifiche (evidenziazioni, testo aggiunto) nella posizione "
            "e col nome che scegli (Ctrl+Maiusc+S). Scegliendo lo stesso file si "
            "sovrascrive l'originale; Ctrl+S salva direttamente nel file corrente.")
        self.btn_salva.setEnabled(False)
        self.btn_salva.clicked.connect(self.salva_con_nome_corrente)
        barra.addWidget(self.btn_salva)

        self.btn_epub = QPushButton("📘 Esporta in EPUB…")
        self.btn_epub.setToolTip(
            "Converte il documento in un EPUB con testo a scorrimento, conservando indice e "
            "collegamenti (Ctrl+Maiusc+E). Gli omissis in sospeso vengono applicati.")
        self.btn_epub.setEnabled(False)
        self.btn_epub.clicked.connect(self.esporta_epub_corrente)
        barra.addWidget(self.btn_epub)

        self.btn_scarta = QPushButton("↩ Scarta modifiche")
        self.btn_scarta.setToolTip(
            "Annulla le modifiche non salvate di questo PDF e ripristina le "
            "evidenziazioni presenti nel file")
        self.btn_scarta.setEnabled(False)
        self.btn_scarta.clicked.connect(self.scarta_modifiche_corrente)
        barra.addWidget(self.btn_scarta)

        self.btn_stampa = QPushButton("🖨 Stampa")
        self.btn_stampa.setToolTip(
            "Stampa il PDF di questo tab con le evidenziazioni e il testo aggiunto, anche se "
            "non ancora salvati (Ctrl+P). Si puo' scegliere l'intervallo di pagine.")
        self.btn_stampa.setEnabled(False)
        self.btn_stampa.clicked.connect(self.stampa_corrente)
        barra.addWidget(self.btn_stampa)

        self.btn_ruota = QPushButton("↻ Ruota 90°")
        self.btn_ruota.setToolTip(
            "A ogni clic ruota il documento di 90°; evidenziazioni, segnalibri e testo "
            "aggiunto ruotano insieme alle pagine.")
        self.btn_ruota.clicked.connect(self.ruota_documento_corrente)
        barra.addWidget(self.btn_ruota)

        self.btn_organizza = QPushButton("📑 Pagine")
        self.btn_organizza.setToolTip(
            "Apre una finestra con le miniature delle pagine: trascinale per cambiarne "
            "l'ordine, eliminale (Canc), ingrandisci o riduci le miniature; poi salva nel "
            "PDF o in un nuovo file (Ctrl+Maiusc+O).")
        self.btn_organizza.setEnabled(False)
        self.btn_organizza.clicked.connect(self.organizza_pagine_corrente)
        barra.addWidget(self.btn_organizza)

        self.btn_leggi = QPushButton("🔊 Leggi")
        self.btn_leggi.setToolTip(
            "Legge ad alta voce, senza internet, dal punto in vista del documento "
            "(o il testo selezionato); di nuovo per pausa/ripresa (Ctrl+Maiusc+L)")
        self.btn_leggi.setEnabled(False)
        self.btn_leggi.clicked.connect(self.leggi_o_pausa)
        barra.addWidget(self.btn_leggi)

        self.btn_ocr = QPushButton("🔎 OCR")
        self.btn_ocr.setToolTip(
            "Scegli se creare un PDF ricercabile oppure riconoscere il testo e correggerlo "
            "in una finestra flottante. Richiede OCRmyPDF e Tesseract.")
        menu_ocr = QMenu(self.btn_ocr)
        azione_pdf_ocr = menu_ocr.addAction("Crea PDF ricercabile…")
        azione_pdf_ocr.triggered.connect(lambda: self.avvia_ocr_corrente(False))
        azione_editor_ocr = menu_ocr.addAction("OCR + correggi testo nell'editor…")
        azione_editor_ocr.triggered.connect(lambda: self.avvia_ocr_corrente(True))
        self.btn_ocr.setMenu(menu_ocr)
        barra.addWidget(self.btn_ocr)

        barra.addStretch()

        self.campo_ricerca = QLineEdit()
        self.campo_ricerca.setPlaceholderText("Cerca nei PDF aperti…")
        self.campo_ricerca.setToolTip(
            "Cerca il testo in tutti i PDF aperti (Ctrl+F). Si possono scrivere piu' parole, "
            f"fino a {Config.RICERCA_MAX_PAROLE}: devono trovarsi entro "
            f"{Config.RICERCA_FINESTRA_PAROLE} parole (punteggiatura e parole di 3 lettere o meno non contano), "
            "in qualsiasi ordine e anche solo in parte (es. \"dife ecce\" trova \"eccezione del "
            "difensore\"). Tra virgolette si cerca la frase esatta, parola dopo parola "
            "(es. \"art. 360 c.p.c.\"; si puo' unire a parole libere). Abbreviazioni e articolo "
            "si equivalgono (art. = articolo, c.p.c. = cpc, co. = comma...) e i numeri contano "
            "sempre come parole. I risultati sono ordinati per pertinenza: prima la frase "
            "esatta, poi i termini nell'ordine scritto e piu' vicini. Maiuscole/minuscole e "
            "accenti sono ignorati.")
        self.campo_ricerca.setClearButtonEnabled(True)
        self.campo_ricerca.setMinimumWidth(360)
        self.campo_ricerca.setFixedHeight(34)
        colore_lente = QColor(self.palette().color(QPalette.Text))
        colore_lente.setAlpha(150)
        self.campo_ricerca.addAction(_icona_lente(colore_lente), QLineEdit.LeadingPosition)
        self.campo_ricerca.setStyleSheet(
            "QLineEdit { padding: 0 8px; border: 1px solid palette(mid); border-radius: 17px;"
            " background: palette(base); color: palette(text);"
            " selection-background-color: palette(highlight);"
            " selection-color: palette(highlighted-text); }"
            "QLineEdit:hover { border-color: palette(dark); }"
            "QLineEdit:focus { border: 2px solid palette(highlight); padding: 0 7px; }")
        self.campo_ricerca.returnPressed.connect(self.cerca_nei_pdf)
        self.campo_ricerca.textChanged.connect(
            lambda t: None if t.strip() else self.azzera_ricerca())
        barra.addWidget(self.campo_ricerca)

        self.btn_cerca = QPushButton("Cerca")
        self.btn_cerca.setFixedHeight(34)
        self.btn_cerca.setMinimumWidth(80)
        self.btn_cerca.setCursor(Qt.PointingHandCursor)
        self.btn_cerca.setStyleSheet(
            "QPushButton { padding: 0 18px; border: none; border-radius: 17px;"
            " background: palette(highlight); color: palette(highlighted-text); font-weight: 600; }"
            "QPushButton:hover { border: 2px solid palette(midlight); }"
            "QPushButton:pressed { background: palette(dark); }")
        self.btn_cerca.clicked.connect(self.cerca_nei_pdf)
        barra.addWidget(self.btn_cerca)
        # La barra sta in un contenitore, cosi' a schermo intero si nasconde in blocco
        # La barra e' in un'area scorrevole in orizzontale: cosi' la finestra puo'
        # restringersi liberamente senza che i pulsanti impongano una larghezza minima
        barra_interna = QWidget()
        barra.setContentsMargins(0, 0, 0, 0)
        barra_interna.setLayout(barra)
        self.contenitore_barra = QScrollArea()
        self.contenitore_barra.setWidget(barra_interna)
        self.contenitore_barra.setWidgetResizable(True)
        self.contenitore_barra.setFrameShape(QFrame.NoFrame)
        self.contenitore_barra.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.contenitore_barra.setHorizontalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        self.contenitore_barra.setFixedHeight(barra_interna.sizeHint().height() + 10)
        self.contenitore_barra.setStyleSheet(
            "QScrollBar:horizontal { height: 6px; background: transparent; }"
            "QScrollBar::handle:horizontal { background: palette(mid); border-radius: 3px;"
            " min-width: 24px; }"
            "QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal { width: 0; }")
        layout.addWidget(self.contenitore_barra)
        layout.addWidget(self._crea_barra_lettura())

        self.tabs = TabWidgetPDF(self)
        self.tabs.setMovable(True)            # i tab si trascinano per riordinarli
        self.tabs.setTabsClosable(True)
        self.tabs.tabBar().setExpanding(False)
        self.tabs.tabBar().setContextMenuPolicy(Qt.DefaultContextMenu)
        self.tabs.setDocumentMode(True)
        # Nessun troncamento del nome: con molti file i tab mantengono la larghezza del
        # testo e la barra scorre (frecce ai lati, rotella del mouse sulla barra)
        self.tabs.setElideMode(Qt.ElideNone)
        self.tabs.tabBar().setExpanding(False)
        # Il tab attivo ha un colore diverso dagli altri, cosi' si riconosce subito
        self.tabs.tabBar().setStyleSheet(
            "QTabBar::tab { padding: 6px 14px; margin-right: 2px; border: 1px solid palette(mid);"
            " border-bottom: none; border-top-left-radius: 7px; border-top-right-radius: 7px;"
            " background: #d9efff; color: #174568; }"
            "QTabBar::tab:hover:!selected { background: #c6e5fb; }"
            "QTabBar::tab:selected { background: #2586c7; color: white;"
            " border-color: #176da8; font-weight: 600; }")
        self.tabs.tabBar().setUsesScrollButtons(True)
        # La barra dei tab non deve "inghiottire" il drop di file PDF:
        # lo lasciamo gestire alla finestra principale
        self.tabs.tabBar().setAcceptDrops(False)
        self.tabs.tabBar().installEventFilter(self)  # chiusura con clic centrale
        self.tabs.tabCloseRequested.connect(self._chiudi_tab)
        self.tabs.currentChanged.connect(self._tab_cambiato)

        self.segnaposto = QLabel(
            "Trascina qui uno o più file PDF, EPUB, ODT, DOCX o DOC, oppure usa \"📂 Apri\".\n\n"
            "Ogni PDF si apre in un tab; i tab si possono trascinare per riordinarli\n"
            "o spostare in un'altra finestra del programma.\n"
            "Seleziona il testo con il mouse, poi tasto destro per raccoglierlo."
        )
        self.segnaposto.setAlignment(Qt.AlignCenter)
        self.segnaposto.setStyleSheet("color:#7f8c8d; font-size:13px;")

        self.stack = QStackedWidget()
        self.stack.addWidget(self.segnaposto)
        self.stack.addWidget(self.tabs)
        layout.addWidget(self.stack)

        # Scorciatoie
        QShortcut(QKeySequence("Ctrl+O"), self, activated=self.apri_file)
        QShortcut(QKeySequence("Ctrl+S"), self, activated=self.salva_pdf_corrente)
        QShortcut(QKeySequence("Ctrl+Shift+S"), self, activated=self.salva_con_nome_corrente)
        QShortcut(QKeySequence("Ctrl+P"), self, activated=self.stampa_corrente)
        QShortcut(QKeySequence("Ctrl+Shift+E"), self, activated=self.esporta_epub_corrente)
        QShortcut(QKeySequence("Ctrl+Z"), self, activated=lambda: self._annulla_corrente(False))
        QShortcut(QKeySequence("Ctrl+Y"), self, activated=lambda: self._annulla_corrente(True))
        QShortcut(QKeySequence("Ctrl+Shift+Z"), self, activated=lambda: self._annulla_corrente(True))
        QShortcut(QKeySequence("Ctrl+Shift+O"), self, activated=self.organizza_pagine_corrente)
        QShortcut(QKeySequence("Ctrl+Shift+L"), self, activated=self.leggi_o_pausa)
        QShortcut(QKeySequence("Ctrl+Shift+K"), self, activated=lambda: self.lettura_vocale.ferma())
        QShortcut(QKeySequence("Alt+Left"), self,
                  activated=lambda: self._navigazione_corrente(-1))
        QShortcut(QKeySequence("Alt+Right"), self,
                  activated=lambda: self._navigazione_corrente(1))
        QShortcut(QKeySequence("Ctrl+F"), self, activated=self._focus_ricerca)
        QShortcut(QKeySequence("Ctrl+G"), self,
                  activated=lambda: self.imposta_guida_modo(
                      "off" if self.guida_attiva else self.guida_ultimo_modo))
        QShortcut(QKeySequence("F11"), self, activated=self.commuta_schermo_intero)
        QShortcut(QKeySequence("Ctrl+W"), self, activated=self._chiudi_tab_corrente)
        QShortcut(QKeySequence("Ctrl+Tab"), self, activated=lambda: self._sposta_tab_corrente(1))
        QShortcut(QKeySequence("Ctrl+Shift+Tab"), self, activated=lambda: self._sposta_tab_corrente(-1))
        QShortcut(QKeySequence("Ctrl+PgDown"), self, activated=lambda: self._sposta_tab_corrente(1))
        QShortcut(QKeySequence("Ctrl+PgUp"), self, activated=lambda: self._sposta_tab_corrente(-1))

        # Pannello a sinistra con l'elenco delle porzioni raccolte
        # (visibile solo quando la raccolta contiene almeno una voce)
        self.tabs.currentChanged.connect(lambda _i: self._aggiorna_lista_raccolta())
        self.pagina_raccolta = QWidget()
        lay_raccolta = QVBoxLayout(self.pagina_raccolta)
        lay_raccolta.setContentsMargins(4, 0, 2, 0)
        lay_raccolta.setSpacing(6)

        self.label_raccolta = QLabel("📚 Raccolta")
        self.label_raccolta.setStyleSheet("font-weight:600; font-size:14px; padding:4px 4px 2px 4px;")
        riga_titolo = QHBoxLayout()
        riga_titolo.setContentsMargins(0, 0, 0, 0)
        riga_titolo.addWidget(self.label_raccolta)
        riga_titolo.addStretch()
        self.btn_testo_intero = QPushButton("↕ Testo intero")
        self.btn_testo_intero.setCheckable(True)
        self.btn_testo_intero.setChecked(self.raccolta_testo_intero)
        self.btn_testo_intero.setCursor(Qt.PointingHandCursor)
        self.btn_testo_intero.setToolTip(
            "Attivo: ogni voce mostra tutto il testo selezionato.\n"
            f"Disattivo: il testo viene abbreviato a {Config.ANTEPRIMA_MAX_CARATTERI} caratteri.")
        self.btn_testo_intero.setStyleSheet(
            "QPushButton { padding:3px 9px; border:1px solid palette(mid); border-radius:10px;"
            " background:palette(button); font-size:11px; }"
            "QPushButton:checked { background:palette(highlight); color:palette(highlighted-text);"
            " border-color:palette(highlight); }")
        self.btn_testo_intero.toggled.connect(self._imposta_testo_intero)
        riga_titolo.addWidget(self.btn_testo_intero)
        self.btn_gerarchica = QPushButton("🗂 Per file")
        self.btn_gerarchica.setCheckable(True)
        self.btn_gerarchica.setChecked(self.raccolta_gerarchica)
        self.btn_gerarchica.setCursor(Qt.PointingHandCursor)
        self.btn_gerarchica.setToolTip(
            "Attivo: le voci sono raggruppate per file di provenienza (si riordinano solo "
            "dentro il proprio file; i file si spostano interi). Nella copia e nell'esportazione "
            "il nome del file compare in grassetto e sottolineato prima delle sue voci.\n"
            "Disattivo: elenco semplice, tutte le voci riordinabili liberamente.")
        self.btn_gerarchica.setStyleSheet(self.btn_testo_intero.styleSheet())
        self.btn_gerarchica.toggled.connect(self._imposta_gerarchica)
        riga_titolo.addWidget(self.btn_gerarchica)
        lay_raccolta.addLayout(riga_titolo)

        self.lista_raccolta = ListaRaccoltaOrdinabile(self._drop_raccolta, self._drop_valido)
        self.lista_raccolta.setWordWrap(True)
        self.lista_raccolta.setSpacing(Config.SPAZIO_TRA_VOCI_ELENCO)
        self.lista_raccolta.setStyleSheet(DelegatoVoceRaccolta.STILE_ELENCO)
        self.lista_raccolta.setVerticalScrollMode(QAbstractItemView.ScrollPerPixel)
        self.lista_raccolta.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.lista_raccolta.setMouseTracking(True)
        self.lista_raccolta.setResizeMode(QListView.Adjust)  # rimpagina le voci se il pannello cambia larghezza
        self.lista_raccolta.setItemDelegate(DelegatoVoceRaccolta(self.lista_raccolta))
        self.lista_raccolta.setSelectionMode(QAbstractItemView.SingleSelection)
        self.lista_raccolta.setContextMenuPolicy(Qt.CustomContextMenu)
        self.lista_raccolta.customContextMenuRequested.connect(self._menu_lista_raccolta)
        self.lista_raccolta.itemClicked.connect(self._vai_a_frammento_da_item)
        self.lista_raccolta.itemActivated.connect(self._vai_a_frammento_da_item)
        self.lista_raccolta.itemSelectionChanged.connect(self._selezione_lista_cambiata)
        lay_raccolta.addWidget(self.lista_raccolta)

        self.btn_elimina_voce = QPushButton("🗑️ Elimina voce")
        self.btn_elimina_voce.setEnabled(False)
        self.btn_elimina_voce.setCursor(Qt.PointingHandCursor)
        self.btn_elimina_voce.setStyleSheet(
            "QPushButton { padding:7px 12px; border:1px solid palette(mid); border-radius:8px;"
            " background:palette(button); }"
            "QPushButton:hover:enabled { background:#fdecea; border-color:#e57373; color:#b71c1c; }"
            "QPushButton:pressed:enabled { background:#f9d0cc; }"
            "QPushButton:disabled { color:palette(mid); }")
        self.btn_elimina_voce.clicked.connect(self.elimina_voce_selezionata)
        lay_raccolta.addWidget(self.btn_elimina_voce)

        # Tasto Canc sull'elenco = elimina la voce selezionata
        self._shortcut_canc = QShortcut(QKeySequence(Qt.Key_Delete), self.lista_raccolta)
        self._shortcut_canc.setContext(Qt.WidgetShortcut)
        self._shortcut_canc.activated.connect(self.elimina_voce_selezionata)

        # Scheda "Segnalibri": le evidenziazioni trasformate in segnalibro
        self.pagina_segnalibri = QWidget()
        lay_segn = QVBoxLayout(self.pagina_segnalibri)
        lay_segn.setContentsMargins(4, 6, 2, 0)
        lay_segn.setSpacing(6)
        self.lista_segnalibri = QListWidget()
        self.lista_segnalibri.setWordWrap(True)
        self.lista_segnalibri.setSpacing(Config.SPAZIO_TRA_VOCI_ELENCO)
        self.lista_segnalibri.setStyleSheet(DelegatoVoceRaccolta.STILE_ELENCO)
        self.lista_segnalibri.setVerticalScrollMode(QAbstractItemView.ScrollPerPixel)
        self.lista_segnalibri.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.lista_segnalibri.setMouseTracking(True)
        self.lista_segnalibri.setResizeMode(QListView.Adjust)
        self.lista_segnalibri.setItemDelegate(
            DelegatoSegnalibri(self.lista_segnalibri, self._conferma_testo_segnalibro))
        self.lista_segnalibri.setEditTriggers(QAbstractItemView.NoEditTriggers)  # si parte da menu/F2/pulsante
        self.lista_segnalibri.setSelectionMode(QAbstractItemView.SingleSelection)
        self.lista_segnalibri.setContextMenuPolicy(Qt.CustomContextMenu)
        self.lista_segnalibri.customContextMenuRequested.connect(self._menu_lista_segnalibri)
        self.lista_segnalibri.itemClicked.connect(self._vai_a_frammento_da_item)
        self.lista_segnalibri.itemActivated.connect(self._vai_a_frammento_da_item)
        self.lista_segnalibri.itemSelectionChanged.connect(self._aggiorna_pulsanti_segnalibri)
        lay_segn.addWidget(self.lista_segnalibri, 1)
        self._toc_modificato = set()
        self._n_nativi = 0
        riga_mod = QHBoxLayout()
        riga_mod.setSpacing(6)
        self.btn_modifica_segnalibro = QPushButton("✏️ Testo…")
        self.btn_modifica_segnalibro.setEnabled(False)
        self.btn_modifica_segnalibro.setCursor(Qt.PointingHandCursor)
        self.btn_modifica_segnalibro.setToolTip("Modifica il testo di questo segnalibro (F2). "
                                                "Per quelli evidenziati: vuoto = torna al testo evidenziato.")
        self.btn_modifica_segnalibro.clicked.connect(
            self._modifica_testo_selezione)
        riga_mod.addWidget(self.btn_modifica_segnalibro)
        self.btn_colore_segnalibro = QPushButton("🎨 Colore")
        self.btn_colore_segnalibro.setEnabled(False)
        self.btn_colore_segnalibro.setCursor(Qt.PointingHandCursor)
        self.btn_colore_segnalibro.setToolTip("Cambia il colore di questo segnalibro (solo di questo)")
        self.menu_colore_segnalibro = QMenu(self.btn_colore_segnalibro)
        self.menu_colore_segnalibro.aboutToShow.connect(self._popola_menu_colore_segnalibro)
        self.btn_colore_segnalibro.setMenu(self.menu_colore_segnalibro)
        riga_mod.addWidget(self.btn_colore_segnalibro)
        lay_segn.addLayout(riga_mod)
        self.btn_sposta_segnalibro = QPushButton("📍 Sostituisci con la posizione corrente")
        self.btn_sposta_segnalibro.setEnabled(False)
        self.btn_sposta_segnalibro.setCursor(Qt.PointingHandCursor)
        self.btn_sposta_segnalibro.setToolTip(
            "Il segnalibro punta alla pagina e alla posizione che stai guardando ora")
        self.btn_sposta_segnalibro.clicked.connect(self._sposta_segnalibro_selezionato)
        lay_segn.addWidget(self.btn_sposta_segnalibro)
        self.btn_elimina_segnalibro = QPushButton("🗑️ Elimina segnalibro")
        self.btn_elimina_segnalibro.setEnabled(False)
        self.btn_elimina_segnalibro.setCursor(Qt.PointingHandCursor)
        self.btn_elimina_segnalibro.setStyleSheet(self.btn_elimina_voce.styleSheet())
        self.btn_elimina_segnalibro.clicked.connect(self.elimina_segnalibro_selezionato)
        lay_segn.addWidget(self.btn_elimina_segnalibro)
        self._shortcut_canc_segn = QShortcut(QKeySequence(Qt.Key_Delete), self.lista_segnalibri)
        self._shortcut_canc_segn.setContext(Qt.WidgetShortcut)
        self._shortcut_canc_segn.activated.connect(self.elimina_segnalibro_selezionato)
        self._shortcut_f2_segn = QShortcut(QKeySequence(Qt.Key_F2), self.lista_segnalibri)
        self._shortcut_f2_segn.setContext(Qt.WidgetShortcut)
        self._shortcut_f2_segn.activated.connect(self._modifica_testo_selezione)

        # Il pannello a sinistra ha due schede: Raccolta e Segnalibri
        self.pannello_raccolta = QTabWidget()
        self.pannello_raccolta.setDocumentMode(True)
        self.pannello_raccolta.addTab(self.pagina_raccolta, "📚 Raccolta")
        self.pannello_raccolta.addTab(self.pagina_segnalibri, "🔖 Segnalibri")


        # Lo splitter contiene SOLO i tab finche' la raccolta e' vuota; il
        # pannello viene inserito alla prima porzione raccolta e rimosso
        # quando la raccolta torna vuota.
        self.splitter = SplitterPannelli(Qt.Horizontal)
        self.splitter.setChildrenCollapsible(True)   # solo i pannelli laterali risultano comprimibili
        self.pannello_raccolta._pannello_laterale = True
        self.pannello_raccolta._larghezza_default = Config.LARGHEZZA_PANNELLO_RACCOLTA
        self.pannello_raccolta.setMinimumWidth(60)   # si puo' ridurre senza che il contenuto lo impedisca
        layout.removeWidget(self.stack)
        self.area_doc = QSplitter(Qt.Horizontal)   # tab + pannello affiancato
        self.area_doc.setChildrenCollapsible(False)
        self.area_doc.setHandleWidth(9)
        self.area_doc.setOpaqueResize(True)
        self.area_doc.setHandleWidth(9)
        self.area_doc.setChildrenCollapsible(False)
        self.area_doc.addWidget(self.stack)
        self.splitter.addWidget(self.area_doc)
        self.splitter.setStretchFactor(0, 1)
        self.pannello_raccolta.hide()
        layout.addWidget(self.splitter, 1)
        self._pannello_inserito = False
        self._crea_pannello_ricerca()

    # ------------------------------------------------------------------
    # Gestione tab
    # ------------------------------------------------------------------
    def numero_tab(self) -> int:
        return self.tabs.count() + len(self._splits)

    def _conferma_editor_testo(self):
        """Conferma l'eventuale testo in scrittura sulla pagina (prima di salvare/chiudere)"""
        for v in self._visualizzatori():
            v.canvas.chiudi_editor_testo(True)

    def _visualizzatori(self) -> List[VisualizzatorePDF]:
        elenco = [self.tabs.widget(i) for i in range(self.tabs.count())]
        elenco.extend(x['viewer'] for x in self._splits)
        return elenco

    def visualizzatore_corrente(self) -> Optional[VisualizzatorePDF]:
        if self._split and self._split_attivo:
            return self._split['viewer']
        return self.tabs.currentWidget()

    def _attiva_visualizzatore(self, v: 'VisualizzatorePDF'):
        """Porta in primo piano il documento v, sia esso in un tab o nel pannello affiancato"""
        if any(x['viewer'] is v for x in self._splits):
            self._split = next(x for x in self._splits if x['viewer'] is v)
            self._split_attivo = True
            self._imposta_pannello_attivo(True)
        else:
            self.tabs.setCurrentWidget(v)
            self._imposta_pannello_attivo(False)

    def _imposta_pannello_attivo(self, split: bool):
        if bool(split) == self._split_attivo or (split and not self._split):
            return
        self._split_attivo = bool(split)
        v = self.visualizzatore_corrente()
        if v is not None and v.percorso_corrente:
            self.setWindowTitle(
                f"{Config.APP_NAME} - {v.nome_visualizzato or Path(v.percorso_corrente).name}")
        self._aggiorna_indicatori_salvataggio()
        self._aggiorna_lista_raccolta()

    # ------------------------------------------------------------------
    # Divisione della finestra (documento affiancato)
    # ------------------------------------------------------------------
    def dividi_con_tab(self, v: 'VisualizzatorePDF', primo: bool,
                       orientamento=Qt.Horizontal):
        """Aggiunge un documento come pannello affiancato. Fino a quattro
        documenti possono essere visibili contemporaneamente; i divisori Qt
        sono trascinabili e ridimensionano indipendentemente le aree adiacenti."""
        if self.tabs.indexOf(v) < 0 or len(self._splits) >= 3:
            return
        self._conferma_editor_testo()
        indice = self.tabs.indexOf(v)
        nome = v.nome_visualizzato or Path(v.percorso_corrente).name
        self.tabs.removeTab(indice)

        contenitore = QWidget()
        lay = QVBoxLayout(contenitore)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)
        testata = QWidget()
        testata.setObjectName("testataSplit")
        riga = QHBoxLayout(testata)
        riga.setContentsMargins(8, 3, 4, 3)
        titolo = QLabel(nome)
        titolo.setToolTip(v.percorso_corrente or "")
        riga.addWidget(titolo, 1)
        b_unisci = QPushButton("↩ Nei tab")
        b_unisci.setToolTip("Rimette questo documento tra i tab")
        b_unisci.clicked.connect(lambda _=False, x=v: self.riunisci_split(x))
        b_chiudi = QPushButton("✖")
        b_chiudi.setToolTip("Chiude questo documento")
        b_chiudi.setFixedWidth(30)
        b_chiudi.clicked.connect(lambda _=False, x=v: self._chiudi_split(x))
        riga.addWidget(b_unisci)
        riga.addWidget(b_chiudi)
        lay.addWidget(testata)
        lay.addWidget(v)
        contenitore.setMinimumWidth(180)
        contenitore.setMinimumHeight(130)

        # Tutti i pannelli sono figli dello stesso QSplitter: ogni maniglia
        # tra due documenti e' regolabile anche in modalita' schermo intero.
        self.area_doc.setOrientation(orientamento)
        if primo:
            self.area_doc.insertWidget(1, contenitore)
        else:
            self.area_doc.addWidget(contenitore)
        v.show(); contenitore.show()
        voce = {'contenitore': contenitore, 'viewer': v, 'titolo': titolo,
                'testata': testata, 'indice': indice}
        self._splits.append(voce)
        self._split = voce
        self._split_attivo = True
        n = self.area_doc.count()
        self.area_doc.setSizes([max(1, self.area_doc.width() // n)] * n)
        self._aggiorna_indicatori_salvataggio()
        self._aggiorna_lista_raccolta()
        QTimer.singleShot(0, v._applica_adatta_larghezza)
        QTimer.singleShot(0, v._assicura_pagine_visibili)
        QTimer.singleShot(0, self.visualizzatore_corrente_assicura)

    def visualizzatore_corrente_assicura(self):
        for w in self._visualizzatori():
            w._assicura_pagine_visibili()

    def _smonta_split(self, voce=None):
        """Rimuove un pannello e restituisce (viewer, indice)."""
        if not self._splits:
            return None, 0
        s = voce or self._split or self._splits[-1]
        if s not in self._splits:
            return None, 0
        self._splits.remove(s)
        v, c = s['viewer'], s['contenitore']
        c.layout().removeWidget(v)
        v.setParent(None)
        c.setParent(None)
        c.deleteLater()
        self._split = self._splits[-1] if self._splits else None
        self._split_attivo = bool(self._split)
        return v, s['indice']

    def riunisci_split(self, viewer=None):
        """Rimette nei tab un pannello affiancato (ultimo se non specificato)."""
        if not self._splits:
            return
        voce = next((x for x in self._splits if x['viewer'] is viewer), None) if viewer else self._split
        if voce is None:
            return
        v, indice = self._smonta_split(voce)
        nome = v.nome_visualizzato or Path(v.percorso_corrente).name
        pos = self.tabs.insertTab(min(indice, self.tabs.count()), v, nome)
        self.tabs.setTabToolTip(pos, v.percorso_corrente or "")
        self.stack.setCurrentWidget(self.tabs)
        self.tabs.setCurrentIndex(pos)
        v.show()
        self._aggiorna_indicatori_salvataggio(); self._aggiorna_lista_raccolta()
        QTimer.singleShot(0, v._assicura_pagine_visibili)

    def _chiudi_split(self, viewer=None):
        if not self._splits:
            return
        voce = next((x for x in self._splits if x['viewer'] is viewer), None) if viewer else self._split
        if voce is None:
            return
        v = voce['viewer']
        if v.percorso_corrente and not self._risolvi_modifiche_pdf(
                v.percorso_corrente, "chiudere il PDF", chiudendo=True):
            return
        if v.percorso_corrente:
            self._cache_ricerca.pop(self._chiave_percorso(v.percorso_corrente), None)
        self._smonta_split(voce)
        v.chiudi(); v.deleteLater()
        self._aggiorna_indicatori_salvataggio(); self._aggiorna_lista_raccolta()
        w = self.tabs.currentWidget()
        if w is not None and w.percorso_corrente:
            self.setWindowTitle(f"{Config.APP_NAME} - {w.nome_visualizzato or Path(w.percorso_corrente).name}")
        elif not self._visualizzatori():
            self._nessun_documento_aperto()

    def _aggiorna_testata_split(self):
        for s in self._splits:
            v = s['viewer']
            nome = v.nome_visualizzato or Path(v.percorso_corrente).name
            s['titolo'].setText(("● " if self._ha_modifiche(v.percorso_corrente) else "") + nome)
            attivo = (s is self._split and self._split_attivo)
            if attivo:
                s['testata'].setStyleSheet("#testataSplit { background: palette(highlight); } #testataSplit QLabel { color: palette(highlighted-text); font-weight: 600; }")
            else:
                s['testata'].setStyleSheet("#testataSplit { background: palette(button); } #testataSplit QLabel { color: palette(text); }")

    # --- zona di rilascio del tab per dividere la finestra ---
    def _area_documenti(self) -> QRect:
        """Zona occupata dai documenti (sotto la barra dei tab), in coordinate della finestra"""
        alto = self.area_doc.mapTo(self, QPoint(0, 0))
        r = QRect(alto, self.area_doc.size())
        r.setTop(r.top() + self.tabs.tabBar().height())
        return r

    def _zona_split(self, pos: QPoint, mime):
        """Se il rilascio in 'pos' di questo tab divide la finestra: (viewer, primo, rettangolo
        che sara' occupato dal documento trascinato, orientamento); altrimenti None"""
        try:
            dati = json.loads(bytes(mime.data(MIME_TAB)).decode("utf-8"))
        except Exception:
            return None
        if dati.get("sorgente") != self._id_finestra:
            return None
        v = self._visualizzatore_di(dati.get("percorso"))
        if v is None or self.tabs.indexOf(v) < 0 or self.numero_tab() < 2 or len(self._splits) >= 3:
            return None
        area = self._area_documenti()
        if area.width() < 50 or area.height() < 50 or not area.contains(pos):
            return None
        fx = (pos.x() - area.left()) / area.width()
        fy = (pos.y() - area.top()) / area.height()
        if not (Config.SPLIT_ZONA_X[0] <= fx <= Config.SPLIT_ZONA_X[1]
                and Config.SPLIT_ZONA_Y[0] <= fy <= Config.SPLIT_ZONA_Y[1]):
            return None
        orientamento = Qt.Horizontal if abs(fx - 0.5) >= abs(fy - 0.5) else Qt.Vertical
        if orientamento == Qt.Horizontal:
            primo = fx < 0.5
            meta = QRect(area.left() if primo else area.center().x(), area.top(),
                         area.width() // 2, area.height())
        else:
            primo = fy < 0.5
            meta = QRect(area.left(), area.top() if primo else area.center().y(),
                         area.width(), area.height() // 2)
        return v, primo, meta, orientamento

    def _mostra_ombra_split(self, rect: Optional[QRect]):
        if rect is None:
            if self._ombra_split is not None:
                self._ombra_split.hide()
            return
        if self._ombra_split is None:
            self._ombra_split = QFrame(self)
            self._ombra_split.setAttribute(Qt.WA_TransparentForMouseEvents, True)
            self._ombra_split.setStyleSheet(
                "QFrame { background: rgba(30,110,220,70); border: 2px solid rgb(30,110,220);"
                " border-radius: 6px; }")
        self._ombra_split.setGeometry(rect)
        self._ombra_split.show()
        self._ombra_split.raise_()

    def dragMoveEvent(self, event):
        if event.mimeData().hasFormat(MIME_TAB):
            zona = self._zona_split(event.pos(), event.mimeData())
            self._mostra_ombra_split(zona[2] if zona else None)
            event.acceptProposedAction()
            return
        super().dragMoveEvent(event)

    def dragLeaveEvent(self, event):
        self._mostra_ombra_split(None)
        super().dragLeaveEvent(event)

    def _aggiorna_pannello_da_widget(self, w):
        """Un clic dentro un documento (tab o pannello affiancato) lo rende quello attivo"""
        while w is not None:
            if any(w is x['contenitore'] for x in self._splits):
                self._split = next(x for x in self._splits if w is x['contenitore'])
                self._split_attivo = True
                self._imposta_pannello_attivo(True)
                return
            if w is self.tabs:
                self._imposta_pannello_attivo(False)
                return
            w = w.parentWidget() if hasattr(w, "parentWidget") else None

    @staticmethod
    def _chiave_percorso(percorso: str) -> str:
        return os.path.normcase(os.path.abspath(percorso))

    def apri_pdf(self, percorso: str, pagina: Optional[int] = None):
        """Apre il PDF in un nuovo tab (se e' gia' aperto, passa a quel tab).
        Se 'pagina' e' indicata (0 = prima), vi si posiziona."""
        if fitz is None:
            QMessageBox.critical(
                self, "Libreria mancante",
                "L'apertura dei file PDF richiede la libreria PyMuPDF, "
                "non installata.\n\nInstallala con: pip install pymupdf"
            )
            return

        percorso_originale = percorso     # quello scelto dall'utente (prima delle conversioni)

        # EPUB: lo si converte in PDF (in cache) e si apre quello, col nome del libro
        nome_epub = None
        if percorso.lower().endswith(".epub"):
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                pdf_cache = converti_epub_in_pdf(percorso)
            except ConversioneEpubFallita as e:
                QApplication.restoreOverrideCursor()
                QMessageBox.critical(self, "Errore",
                                     f"Impossibile aprire l'EPUB:\n\n{percorso}\n\n{e}")
                return
            QApplication.restoreOverrideCursor()
            nome_epub = Path(percorso).name
            percorso = pdf_cache

        # ODT/DOCX/DOC...: convertiti in PDF da LibreOffice (in cache), come gli EPUB
        if percorso.lower().endswith(Config.DOC_ESTENSIONI):
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                pdf_cache = converti_documento_in_pdf(percorso)
            except ConversioneDocumentoFallita as e:
                QApplication.restoreOverrideCursor()
                QMessageBox.critical(self, "Errore",
                                     f"Impossibile aprire il documento:\n\n{percorso}\n\n{e}")
                return
            QApplication.restoreOverrideCursor()
            nome_epub = Path(percorso).name
            percorso = pdf_cache

        # Modalita' automatica: scrive subito le modifiche in sospeso PRIMA di aprire
        # il PDF. In quella manuale le modifiche restano in memoria finche' l'utente
        # non salva (un PDF con modifiche in sospeso e' sempre gia' aperto in un tab).
        if Config.SALVATAGGIO_AUTOMATICO:
            self._salva_porzioni_modificate()
        chiave = self._chiave_percorso(percorso)
        for i, v in enumerate(self._visualizzatori()):
            if v.percorso_corrente and self._chiave_percorso(v.percorso_corrente) == chiave:
                self._attiva_visualizzatore(v)
                self._vai_a_pagina_dopo(v, pagina)
                self._registra_recente(percorso_originale)
                return

        visualizzatore = VisualizzatorePDF(self)
        visualizzatore.nome_visualizzato = nome_epub
        visualizzatore.percorso_originale = os.path.abspath(percorso_originale)
        if not visualizzatore.carica_pdf(percorso):
            visualizzatore.deleteLater()
            return
        self._registra_recente(percorso_originale)

        indice = self.tabs.addTab(visualizzatore, nome_epub or Path(percorso).name)
        self.tabs.setTabToolTip(indice, percorso)
        self.stack.setCurrentWidget(self.tabs)
        self.tabs.setCurrentIndex(indice)
        self._imposta_pannello_attivo(False)
        self._vai_a_pagina_dopo(visualizzatore, pagina)
        self._dopo_apertura_pdf(visualizzatore)

    # --- File recenti (ricordati tra una sessione e l'altra) -------------
    registra_recenti = True

    def _leggi_recenti(self) -> List[str]:
        valore = self.settings.value("file_recenti", [])
        if isinstance(valore, str):
            valore = [valore]
        return [str(p) for p in (valore or []) if p]

    def _registra_recente(self, percorso: str):
        if not self.registra_recenti or not percorso:
            return
        percorso = os.path.abspath(percorso)
        chiave = self._chiave_percorso(percorso)
        elenco = [p for p in self._leggi_recenti() if self._chiave_percorso(p) != chiave]
        elenco.insert(0, percorso)
        self.settings.setValue("file_recenti", elenco[:Config.FILE_RECENTI_MAX])

    def _popola_menu_recenti(self):
        menu = self.menu_recenti
        menu.clear()
        blocchi = self._leggi_blocchi()
        if blocchi:
            for indice, blocco in enumerate(blocchi[:4]):
                docs = blocco.get("documenti", [])
                data = blocco.get("data")
                if not data:
                    # blocchi salvati in precedenza: la data e' nel nome "Chiusura gg-mm-aaaa hh:mm"
                    m = re.search(r"(\d{2})-(\d{2})-(\d{4})", str(blocco.get("nome") or ""))
                    data = f"{m.group(3)}-{m.group(2)}-{m.group(1)}" if m else f"{indice + 1}"
                voce = menu.addAction(f"📦 Blocco: {data}")
                voce.triggered.connect(lambda _=False, i=indice: self.apri_blocco(i))
                voce.setToolTip(f"{len(docs)} documenti\n"
                                + "\n".join(d.get("percorso", "") for d in docs))
        else:
            vuoto = menu.addAction("📦 Nessun blocco salvato")
            vuoto.setEnabled(False)
        menu.addSeparator()
        elenco = self._leggi_recenti()[:Config.FILE_RECENTI_MAX]
        if not elenco:
            a = menu.addAction("(nessun file recente)")
            a.setEnabled(False)
            return
        for n, p in enumerate(elenco, start=1):
            esiste = os.path.exists(p)
            a = menu.addAction(f"{n}. {Path(p).name}" + ("" if esiste else "  (non trovato)"))
            a.setToolTip(p)
            a.setEnabled(esiste)
            a.triggered.connect(lambda _=False, percorso=p: self.apri_pdf(percorso))
        menu.addSeparator()
        menu.addAction("🗑 Svuota elenco").triggered.connect(
            lambda: self.settings.remove("file_recenti"))

    # --- Blocchi di sessione: conserva fino a quattro chiusure precedenti ---
    def _leggi_blocchi(self):
        try:
            dati = json.loads(str(self.settings.value("blocchi_sessione", "") or ""))
            if isinstance(dati, list):
                return [b for b in dati if isinstance(b, dict)][:4]
        except Exception:
            pass
        try:
            vecchio = json.loads(str(self.settings.value("blocco_sessione", "") or ""))
            if vecchio.get("documenti"):
                return [{"nome": "Ultima chiusura", **vecchio}]
        except Exception:
            pass
        return []

    def _scrivi_blocchi(self, blocchi):
        self.settings.setValue("blocchi_sessione",
                               json.dumps(list(blocchi)[:4], ensure_ascii=False))

    def mostra_help(self):
        testo = """GUIDA RAPIDA — PDF Study Desk
Tutte le funzioni, ordinate per tipologia.

═══ 1. FILE, TAB E FINESTRE ═══
• «📂 Apri PDF/EPUB/DOC» (Ctrl+O): apre uno o più documenti, ciascuno in un tab.
• «🕘 Recenti»: riapre i file usati di recente e fino a quattro blocchi di sessione
  (all'uscita viene ricordato l'elenco dei documenti aperti; «Apri blocco» li riapre).
• Tasto destro su una linguetta: chiude questo tab e quelli a destra, oppure tutti.
  Ctrl+W chiude il tab; Ctrl+Tab / Ctrl+Maiusc+Tab o Ctrl+PgSu / Ctrl+PgGiù cambiano tab.
• Trascina le linguette per riordinarle o staccarle in una finestra separata
  («↩ Nei tab» rimette il documento tra i tab); finestra divisa per affiancare documenti.
• «💾 Salva con nome…» (Ctrl+Maiusc+S) e Ctrl+S (nel file corrente) salvano le modifiche;
  «↩ Scarta modifiche» annulla quelle non salvate; «🖨 Stampa» (Ctrl+P) stampa con
  evidenziazioni e testo aggiunto, anche non salvati, a scelta di pagine.
• «📘 Esporta in EPUB…» (Ctrl+Maiusc+E): crea un EPUB a testo scorrevole.
• «❔ Help» apre questa guida.

═══ 2. CONVERSIONE DI EPUB E DOCUMENTI DI TESTO ═══
• Gli EPUB si impaginano in PDF formato A4, corpo 12 pt, con margini di 3 cm su tutti
  e quattro i lati. Se l'EPUB ha già dei margini, si aggiunge
  soltanto la differenza fino a quella misura (i margini non si sommano).
• L'indice dell'EPUB diventa l'indice (segnalibri di capitolo) del PDF. Il PDF convertito
  viene conservato: evidenziazioni e segnalibri si ritrovano a ogni apertura.
• I documenti di testo (DOC, DOCX, ODT…) vengono convertiti in PDF con LibreOffice.
• I collegamenti dell'EPUB (indice, note, rimandi, indirizzi web) restano nel PDF, anche
  in quello salvato con «Salva con nome…».
• «📘 Esporta in EPUB…»: dal PDF a un EPUB con testo a scorrimento, con indice, immagini,
  testo aggiunto e collegamenti. L'impaginazione originale non si conserva: tabelle e
  colonne diventano paragrafi. Le evidenziazioni non vengono esportate; gli omissis in
  sospeso sono applicati.

═══ 3. LETTURA E NAVIGAZIONE ═══
• Rotella e barre di scorrimento; «⏮ Inizio pagina», «◀ Pagina», «Pagina ▶»,
  «Fine pagina ⏭».
• Alt+Sinistra / Alt+Destra (◀ ▶ nella barra): indietro e avanti tra le posizioni e i
  documenti già visitati.
• Zoom: «➕ Ingrandisci», «➖ Riduci», «↔ Adatta alla larghezza» (resta adattato quando
  ridimensioni la finestra); Ctrl+rotella.
• «↻ Ruota 90°»: ruota il documento; evidenziazioni, segnalibri e testo aggiunto ruotano
  insieme alle pagine.
• «⛶ Schermo intero» (F11, Esc per uscire): restano solo i documenti e la barra; si può
  continuare a evidenziare e le evidenziazioni finiscono nella raccolta, che ricompare
  all'uscita. «🎨 Sfondo»: nero o seppia attorno al documento.
• «👁 Guida di lettura» (Ctrl+G): due frecce ai lati del rigo sotto il cursore e/o una
  fascia violetta; con la guida attiva le frecce ▲/▼ la spostano di una riga.

═══ 4. RICERCA ═══
• Ctrl+F: cerca in tutti i PDF aperti. Si possono scrivere più parole, entro un certo
  numero di parole l'una dall'altra, in qualsiasi ordine e anche in parte
  (parole di 3 lettere o meno e punteggiatura non contano).
• I risultati sono in un elenco (anche «🗂 Per file»); clic per raggiungerli;
  «✖ Chiudi risultati» li chiude.
• «🔎 OCR»: «Crea PDF ricercabile…» oppure «OCR + correggi testo nell'editor…»
  per i documenti scansionati (richiede OCRmyPDF e Tesseract).

═══ 5. EVIDENZIAZIONE, TRATTI E SOTTOLINEATURE ═══
• «🖍 Evidenziatore»: clic sul pulsante per attivarlo/disattivarlo e scegliere il colore;
  l'evidenziazione segue il testo selezionato. «🖍 Evidenziatore a pennarello» per
  evidenziare a mano libera.
• «✍ Tratto»: linea dritta (come col righello) o mano libera, rettangoli, cerchi/ellissi
  e frecce a più segmenti (un clic per ogni angolo; doppio clic, Invio o tasto destro
  per finire, Esc per annullare; Maiusc = angoli di 45°, quadrato o cerchio perfetto).
  Rettangoli, cerchi ed ellissi si spostano trascinando il contorno e si ridimensionano
  con le maniglie; le frecce si spostano dal corpo e si modificano coi vertici.
• Sottolineatura e freccia: il colore si sceglie dal pulsante accanto a «Tratto».
• Tasto destro su un'evidenziazione o un disegno: cambia colore, elimina («🧽»),
  «🔖 Segna come segnalibro», «📋 Copia testo evidenziato», «🖼 Copia porzione come
  immagine», «🔊 Leggi questa porzione».

═══ 6. SEGNALIBRI E COLLEGAMENTI ═══
• Tasto destro su un'evidenziazione → «🔖 Segna come segnalibro»: compare nel pannello
  dei segnalibri (colore di default azzurro). Nel pannello: «📍 Vai alla pagina»,
  «✏️ Modifica testo…» (F2), «🎨 Colore», «📍 Sostituisci con la posizione corrente»,
  «🖍 Trasforma in evidenziazione», «🗑️ Elimina segnalibro», «Elimina le voci di
  questo file».
• Collegamenti tra documenti: Ctrl+Maiusc+trascina prima sulla stringa di partenza,
  poi su quella di destinazione. Tasto destro sul collegamento: «🔗 Vai a…» oppure
  «🧽 Elimina collegamento»; Esc annulla la partenza.

═══ 7. SELEZIONE, COPIA E RACCOLTA ═══
• Seleziona il testo col mouse; tasto destro: «📋 Copia testo selezionato»,
  «🖼 Copia selezione come immagine».
• La raccolta riunisce le porzioni evidenziate, anche di documenti diversi: si riordinano
  trascinandole, si raggiungono con un clic, si eliminano singolarmente («🗑️ Elimina voce»)
  o tutte («🗑️ Svuota raccolta»).
• «↕ Testo intero»: ogni voce mostra tutto il testo oppure una versione abbreviata.
  «🗂 Per file»: voci raggruppate per documento di provenienza.
• «📋 Copia raccolta negli appunti» e «📄 Esporta raccolta in PDF»: il testo esportato è
  uniformato in Liberation Serif 12 pt (grassetto, corsivo e sottolineato restano);
  il PDF si mostra in anteprima e si salva solo dopo il controllo («💾 Salva con nome…»
  oppure «✖ Chiudi senza salvare»).

═══ 8. TESTO AGGIUNTO ═══
• «T Testo»: clic sulla pagina e scrivi (Invio = a capo; Ctrl+Invio conferma, Esc annulla);
  trascina i bordi per ridimensionare la casella. Barra: tipo di carattere (Times New
  Roman o Liberation Serif), dimensione, B / I / U, colore, sfondo, cornice stile timbro,
  allineamento (sinistra, centro, destra, giustificato) per paragrafo, ¶ caratteri
  nascosti, 🎙 dettatura locale, «Salva testo…».
• Tasto destro su un testo già inserito: modifica, copia, incolla, elimina, tipo di
  carattere, dimensione, colore, sfondo, cornice. «📥 Incolla come nuovo testo qui».
• Trascinando un testo compaiono linee tratteggiate di allineamento (anche rispetto al
  testo originale del PDF) a cui il testo si aggancia.

═══ 9. ATTI GIUDIZIARI («📑 Atti») ═══
• «🔢 Numera / timbra le pagine…»: numerazione o timbro su tutte le pagine o su un intervallo.
• Omissis: «⬛ disegna rettangoli», «🔎 oscura il testo…» (ricerca di un testo),
  «🆔 oscura codici fiscali e IBAN». Il rettangolo è bianco con «... OMISSIS ...» in nero,
  in proporzione alla sua grandezza.
• «↩ Togli gli omissis della pagina corrente» / «Togli tutti gli omissis».
• «💾 Salva copia con omissis applicati…»: solo nella copia il testo sotto viene
  eliminato davvero; il documento originale resta intatto.
• «↩ Annulla» (Ctrl+Z) e «↪ Ripristina» (Ctrl+Y) valgono per testi aggiunti, timbri e omissis.

═══ 10. PAGINE ═══
• «📑 Pagine» (Ctrl+Maiusc+O): miniature di tutte le pagine. Trascina una pagina (o più
  pagine con Ctrl/Maiusc+clic): la linea rossa indica dove verrà inserita.
• Canc elimina le pagine selezionate; tasto destro: sposta all'inizio, alla fine o a una
  posizione precisa; doppio clic o «Salva la pagina come PDF…» la salva da sola
  (più pagine selezionate: in un unico PDF).
• Ctrl+Z annulla; «⟲ Ordine originale» ricomincia; −/+ o Ctrl+rotella cambiano la
  dimensione delle miniature.
• «Salva» sovrascrive il PDF; «Salva con nome…» crea un nuovo file. Evidenziazioni,
  segnalibri e testo aggiunto seguono le pagine; quelli delle pagine eliminate spariscono.

═══ 11. LETTURA AD ALTA VOCE (senza internet) ═══
• «🔊 Leggi» (Ctrl+Maiusc+L): legge dal punto in vista o il testo selezionato; premuto di
  nuovo mette in pausa e riprende. Ctrl+Maiusc+K ferma («⏹»).
• Tasto destro → «🔊 Leggi ad alta voce»: testo selezionato, da qui, dall'inizio della
  pagina, porzione evidenziata.
• Barra arancione: frase precedente/successiva, velocità, voce, «Segui il testo»; la
  frase letta è evidenziata in azzurro. Intestazioni e numeri di pagina sono saltati,
  abbreviazioni (art., c.c., c.p.c., d.lgs., Cass.) e date lette per esteso.
• «🎙 Voci…»: installa Piper (voci naturali), scarica o importa una voce italiana; la rete
  serve solo quella volta. In mancanza si usano le voci di sistema o eSpeak NG.
• I PDF scansionati vanno prima passati all'OCR.

═══ 12. SCORCIATOIE ═══
Ctrl+O apri · Ctrl+S salva · Ctrl+Maiusc+S salva con nome · Ctrl+P stampa · Ctrl+W
chiudi tab · Ctrl+Tab cambia tab · Ctrl+F cerca · Ctrl+G guida di lettura · F11 schermo
intero · Alt+←/→ indietro/avanti · Ctrl+Z / Ctrl+Y annulla/ripristina · Ctrl+Maiusc+L /
Ctrl+Maiusc+K leggi/ferma · Ctrl+Maiusc+E esporta EPUB · Ctrl+Maiusc+O pagine · F2 modifica segnalibro · Ctrl+B/I/U
nel testo aggiunto · Ctrl+Invio conferma testo · Esc annulla.
"""
        testo = testo.rstrip("\n") + "\n\n" + _sezione_configurazione() + "\n"
        dlg = QDialog(self)
        dlg.setWindowTitle("Help — Guida alle funzioni")
        dlg.resize(900, 720)
        layout = QVBoxLayout(dlg)
        area = QTextEdit()
        area.setReadOnly(True)
        righe_html = []
        for riga in testo.split("\n"):
            esc = html_lib.escape(riga)
            if riga.startswith("═══") or riga.startswith("GUIDA RAPIDA"):
                esc = f"<b>{esc}</b>"          # gli argomenti della guida in grassetto
            righe_html.append(esc)
        f=area.font(); f.setPointSize(14); area.setFont(f)   # carattere piu' grande
        area.setHtml("<pre style=\"font-family:inherit;font-size:14pt;white-space:pre-wrap;\">"
                     + "\n".join(righe_html) + "</pre>")
        layout.addWidget(area)
        chiudi = QPushButton("Chiudi")
        chiudi.clicked.connect(dlg.accept)
        layout.addWidget(chiudi)
        dlg.exec_()

    # --- Blocco: i documenti aperti nei tab all'ultima chiusura ------------
    def _leggi_blocco(self):
        """([{percorso, pagina}], percorso del documento attivo)"""
        try:
            dati = json.loads(str(self.settings.value("blocco_sessione", "") or ""))
            docs = [{"percorso": str(d["percorso"]), "pagina": int(d.get("pagina") or 0)}
                    for d in dati.get("documenti", []) if d.get("percorso")]
            return docs, dati.get("attivo")
        except Exception:
            return [], None

    def _salva_blocco_sessione(self):
        """Ricorda i documenti aperti (nell'ordine dei tab) per «Apri blocco»"""
        if not self.salva_blocco:
            return
        docs, visti = [], set()

        def aggiungi(v, posizione=None):
            p = v.percorso_originale or v.percorso_corrente
            if not p or v.documento is None:
                return
            k = self._chiave_percorso(p)
            if k in visti:
                return
            visti.add(k)
            voce = {"percorso": os.path.abspath(p), "pagina": v._pagina_corrente_stimata()}
            if posizione is None:
                docs.append(voce)
            else:
                docs.insert(min(posizione, len(docs)), voce)

        for i in range(self.tabs.count()):
            aggiungi(self.tabs.widget(i))
        for _s in self._splits:
            aggiungi(_s['viewer'], _s['indice'])
        if not docs:
            return          # nessun documento aperto: si tiene il blocco precedente
        attivo = self.visualizzatore_corrente()
        p_att = (attivo.percorso_originale or attivo.percorso_corrente) if attivo else None
        nuovo = {"documenti": docs,
                 "attivo": os.path.abspath(p_att) if p_att else None,
                 "nome": time.strftime("Chiusura %d-%m-%Y %H:%M"),
                 "data": time.strftime("%Y-%m-%d")}
        blocchi = self._leggi_blocchi()
        if not blocchi or blocchi[0].get("documenti") != docs:
            blocchi.insert(0, nuovo)
        else:
            blocchi[0]["attivo"] = nuovo["attivo"]
        self._scrivi_blocchi(blocchi[:4])
        self.settings.setValue("blocco_sessione", json.dumps(
            {"documenti": docs, "attivo": nuovo["attivo"]}, ensure_ascii=False))

    def apri_blocco(self, indice=0):
        """Riapre i documenti di uno dei quattro blocchi salvati"""
        blocchi = self._leggi_blocchi()
        if 0 <= indice < len(blocchi):
            docs = blocchi[indice].get("documenti", [])
            attivo = blocchi[indice].get("attivo")
        else:
            docs, attivo = self._leggi_blocco()
        if not docs:
            return
        mancanti = []
        for d in docs:
            if not os.path.exists(d["percorso"]):
                mancanti.append(d["percorso"])
                continue
            self.apri_pdf(d["percorso"], d["pagina"] or None)
        if attivo:
            v = self._visualizzatore_collegato(attivo)
            if v is not None:
                self._attiva_visualizzatore(v)
        if mancanti:
            QMessageBox.information(
                self, "Blocco",
                "Alcuni documenti non esistono più e non sono stati aperti:\n\n"
                + "\n".join(mancanti))

    @staticmethod
    def _vai_a_pagina_dopo(v: 'VisualizzatorePDF', pagina: Optional[int]):
        # Il layout si assesta dopo la visualizzazione: si attende un attimo
        if pagina:
            QTimer.singleShot(150, lambda: v._vai_a_pagina(pagina) if v.documento else None)

    # ------------------------------------------------------------------
    # Cronologia globale (indietro/avanti, anche tra documenti diversi)
    # ------------------------------------------------------------------
    def _visualizzatore_collegato(self, percorso) -> Optional['VisualizzatorePDF']:
        """Il tab che mostra il file indicato (anche se e' un EPUB/DOC convertito)"""
        if not percorso:
            return None
        chiave = self._chiave_percorso(percorso)
        for v in self._visualizzatori():
            for p in (v.percorso_originale, v.percorso_corrente):
                if p and self._chiave_percorso(p) == chiave:
                    return v
        return None

    @staticmethod
    def _id_cronologia(v) -> Optional[str]:
        return v.percorso_originale or v.percorso_corrente

    def nav_disponibile(self, verso: int) -> bool:
        return bool(self._nav_indietro if verso < 0 else self._nav_avanti)

    def _aggiorna_pulsanti_navigazione(self):
        for v in self._visualizzatori():
            v._aggiorna_stato_pulsanti()

    def registra_salto(self, v, partenza):
        """partenza = (indice pagina, frazione di pagina) da cui si sta saltando"""
        if partenza is None or not self._id_cronologia(v):
            return
        voce = (self._id_cronologia(v), partenza[0], partenza[1])
        if not self._nav_indietro or self._nav_indietro[-1] != voce:
            self._nav_indietro.append(voce)
            del self._nav_indietro[:-Config.NAVIGAZIONE_MAX_SALTI]
        self._nav_avanti.clear()
        self._aggiorna_pulsanti_navigazione()

    def naviga_cronologia(self, verso: int):
        """verso = -1 indietro, +1 avanti: torna alla posizione precedente/successiva,
        passando se serve a un altro tab (o riaprendo il documento)"""
        da, a = ((self._nav_indietro, self._nav_avanti) if verso < 0
                 else (self._nav_avanti, self._nav_indietro))
        v = self.visualizzatore_corrente()
        if v is None or v.documento is None:
            return
        pos = v._posizione_corrente()
        corrente = (self._id_cronologia(v), pos[0], pos[1]) if pos else None
        while da:
            dest = da.pop()
            vd = self._visualizzatore_collegato(dest[0])
            ritardo = 0
            if vd is None:
                if not os.path.exists(dest[0]):
                    continue
                self.apri_pdf(dest[0])
                vd = self._visualizzatore_collegato(dest[0])
                if vd is None:
                    continue
                ritardo = 150
            else:
                self._attiva_visualizzatore(vd)
            if corrente is not None:
                a.append(corrente)
            QTimer.singleShot(ritardo, lambda w=vd, p=(dest[1], dest[2]):
                              w._vai_a_posizione(p) if w.documento is not None else None)
            break
        self._aggiorna_pulsanti_navigazione()

    # ------------------------------------------------------------------
    # Collegamenti tra documenti
    # ------------------------------------------------------------------
    def _dati_pagina_ricerca(self, v, ip: int):
        cache = self._cache_ricerca.setdefault(self._chiave_percorso(v.percorso_corrente), {})
        dati = cache.get(ip)
        if dati is None:
            try:
                dati = _parole_pagina_per_ricerca(v.documento[ip])
            except Exception:
                dati = ([], [], [], [])
            cache[ip] = dati
        return dati

    def occorrenze_testo(self, v, testo: str, pagine=None, massimo: Optional[int] = None) -> list:
        """Occorrenze della frase (parole consecutive, tollerante a maiuscole, accenti e
        abbreviazioni) nel documento v: [{pagina, rects, testo, snippet}]"""
        parole = [p for p in (_normalizza_parola(x) for x in (testo or "").split()) if p]
        if not parole or v is None or v.documento is None:
            return []
        massimo = massimo or Config.COLLEGAMENTO_MAX_OCCORRENZE
        elementi = [("F", parole)]
        elenco = range(v.documento.page_count) if pagine is None else pagine
        risultati = []
        for ip in elenco:
            if not (0 <= ip < v.documento.page_count):
                continue
            dati = self._dati_pagina_ricerca(v, ip)
            for _i, usate, rects in _trova_con_frasi(dati, elementi, 0):
                orig = dati[1]
                a, b = max(0, usate[0] - 6), min(len(orig), usate[-1] + 7)
                trovato = " ".join(orig[usate[0]:usate[-1] + 1])
                snippet = (("… " if a > 0 else "") + " ".join(orig[a:usate[0]])
                           + " «" + trovato + "» " + " ".join(orig[usate[-1] + 1:b])
                           + (" …" if b < len(orig) else ""))
                risultati.append({"pagina": ip, "rects": rects, "testo": trovato,
                                  "snippet": " ".join(snippet.split())})
                if len(risultati) >= massimo:
                    return risultati
        return risultati

    def segui_collegamento(self, v_src, f):
        """Va al documento e al testo a cui punta il collegamento (clic sul testo collegato)"""
        c = f.collegamento if f is not None else None
        if not c:
            return
        dest = c.get("percorso")
        pos = v_src._posizione_corrente()
        vd = self._visualizzatore_collegato(dest)
        ritardo = 0
        if vd is None:
            if not dest or not os.path.exists(dest):
                QMessageBox.warning(self, "Documento non trovato",
                                    f"Il documento collegato non esiste più:\n\n{dest}")
                return
            self.apri_pdf(dest)
            vd = self._visualizzatore_collegato(dest)
            if vd is None:
                return
            ritardo = 150
        else:
            self._attiva_visualizzatore(vd)
        if pos is not None:
            self.registra_salto(v_src, pos)
        QTimer.singleShot(ritardo, lambda: self._raggiungi_testo_collegato(vd, c))

    def _raggiungi_testo_collegato(self, vd, c: dict):
        if vd.documento is None:
            return
        occ = []
        pag = c.get("pagina")
        if isinstance(pag, int) and 0 <= pag < vd.documento.page_count:
            occ = self.occorrenze_testo(vd, c["testo"], pagine=[pag], massimo=50)
        if occ and c.get("rect"):
            x0, y0 = c["rect"][0], c["rect"][1]
            occ.sort(key=lambda r: abs(r["rects"][0].y0 - y0) + abs(r["rects"][0].x0 - x0))
        if not occ:
            occ = self.occorrenze_testo(vd, c["testo"], massimo=1)
        if not occ and isinstance(pag, int) and 0 <= pag < vd.documento.page_count and c.get("rect"):
            occ = [{"pagina": pag, "rects": [fitz.Rect(*c["rect"])]}]   # testo non ritrovato: posizione salvata
        if not occ:
            vd.mostra_messaggio_temporaneo(
                f"⚠️ Testo del collegamento non trovato nel documento: «{c['testo']}»", 6000)
            return
        r = occ[0]
        self._scorri_a_risultato(vd, r)
        vd.canvas.mostra_freccia_rect(r['pagina'], r['rects'][0])
        vd.canvas.evidenzia_temporaneo(r['pagina'], r['rects'], Config.DURATA_LAMPEGGIO_COLLEGAMENTO_MS)

    def gestisci_collegamento(self, v, ip: int, rects: list, testo: str):
        """Prima chiamata: la stringa diventa la partenza (sottolineata in blu). Seconda
        chiamata, su un'altra stringa: e' la destinazione e il collegamento viene creato."""
        att = self.collegamento_in_attesa
        vs = self._visualizzatore_collegato(att['id']) if att else None
        if att is not None and vs is None:
            att = self.collegamento_in_attesa = None        # il documento di partenza e' stato chiuso
        if att is None:
            self.collegamento_in_attesa = {'id': self._id_cronologia(v), 'pagina': ip,
                                           'rects': rects, 'testo': testo}
            self._ridisegna_tab()
            breve = testo if len(testo) <= 50 else testo[:47] + "…"
            v.mostra_messaggio_temporaneo(
                f"🔗 Partenza: «{breve}». Ora vai al documento di destinazione e usa di nuovo "
                "Ctrl+Maiusc+trascina sulla stringa da raggiungere (Esc = annulla)", 9000)
            return
        if vs is v and att['pagina'] == ip and any(
                r.intersects(a) for r in rects for a in att['rects']):
            self.annulla_collegamento_in_attesa()           # stessa stringa: annulla
            return
        nuovo = Frammento(att['pagina'], att['rects'][0], "", att['testo'], vs.percorso_corrente)
        nuovo.rect_extra = list(att['rects'][1:])
        nuovo.senza_voce = True
        rc = rects[0]
        nuovo.collegamento = {
            "percorso": os.path.abspath(self._id_cronologia(v)), "testo": testo, "pagina": ip,
            "rect": [round(rc.x0, 2), round(rc.y0, 2), round(rc.x1, 2), round(rc.y1, 2)],
            "nome": v.nome_visualizzato or Path(v.percorso_corrente).name}
        self.frammenti_raccolta.append(nuovo)
        self.collegamento_in_attesa = None
        self.raccolta_modificata()
        self._richiedi_salvataggio({vs.percorso_corrente})
        self._messaggio("🔗 Collegamento creato (un clic sul testo azzurro lo segue)", 4000)

    def annulla_collegamento_in_attesa(self):
        if self.collegamento_in_attesa is not None:
            self.collegamento_in_attesa = None
            self._ridisegna_tab()
            self._messaggio("Partenza del collegamento annullata")

    def elimina_collegamento(self, f):
        if f is None or not any(x is f for x in self.frammenti_raccolta):
            return
        self.frammenti_raccolta = [x for x in self.frammenti_raccolta if x is not f]
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio("🧽 Collegamento eliminato")

    def _chiudi_tab(self, indice: int):
        if not (0 <= indice < self.tabs.count()):
            return
        # Modifiche non salvate: chiede se salvarle, scartarle o annullare la chiusura
        # (finche' il documento e' ancora aperto)
        visualizzatore = self.tabs.widget(indice)
        if visualizzatore.percorso_corrente and not self._risolvi_modifiche_pdf(
                visualizzatore.percorso_corrente, "chiudere il PDF", chiudendo=True):
            return
        if visualizzatore.percorso_corrente:
            self._cache_ricerca.pop(self._chiave_percorso(visualizzatore.percorso_corrente), None)
        self.tabs.removeTab(indice)
        visualizzatore.chiudi()
        visualizzatore.deleteLater()
        self._aggiorna_indicatori_salvataggio()
        if self.tabs.count() == 0 and not self._splits:
            self._nessun_documento_aperto()

    def _nessun_documento_aperto(self):
        """Non c'e' piu' alcun documento (ne' tab ne' pannello affiancato): si chiudono
        i pannelli della raccolta e della ricerca e si torna alla schermata iniziale"""
        if self._visualizzatori():
            return
        if self._schermo_intero:
            self.imposta_schermo_intero(False)
        self.azzera_ricerca(svuota_campo=True)       # chiude il pannello dei risultati
        self._aggiorna_lista_raccolta()
        if self._pannello_inserito:                  # chiude il pannello raccolta/segnalibri
            self.pannello_raccolta.hide()
            self.pannello_raccolta.setParent(None)
            self._pannello_inserito = False
        self.stack.setCurrentWidget(self.segnaposto)
        self.setWindowTitle(f"{Config.APP_NAME} v{Config.APP_VERSION}")

    # ------------------------------------------------------------------
    # Lettura a schermo intero
    # ------------------------------------------------------------------
    def commuta_schermo_intero(self):
        self.imposta_schermo_intero(not self._schermo_intero)

    def imposta_schermo_intero(self, attivo: bool):
        """Schermo intero: restano solo i documenti (anche affiancati, se la finestra e'
        divisa) con la loro barra degli strumenti, quindi si puo' continuare a evidenziare.
        Barra superiore, tab e pannelli (raccolta, segnalibri, ricerca) vengono nascosti:
        le evidenziazioni continuano a finire nella raccolta e si ritrovano all'uscita."""
        attivo = bool(attivo)
        if attivo == self._schermo_intero:
            return
        if attivo and not self._visualizzatori():
            return
        self._conferma_editor_testo()
        finestra = self.window()
        self._schermo_intero = attivo
        if attivo:
            self._era_massimizzata = finestra.isMaximized()
            m = self.layout_principale
            m.setContentsMargins(0, 0, 0, 0)
            m.setSpacing(0)
            self.contenitore_barra.hide()
            self.tabs.tabBar().hide()
            for _s in self._splits:
                _s['testata'].hide()
            # i pannelli laterali spariscono dallo splitter (la raccolta resta in memoria)
            self._aggiorna_indice_pdf()
            self._mostra_pannello_ricerca(False)
            finestra.showFullScreen()
        else:
            m = self._margini_layout
            self.layout_principale.setContentsMargins(m.left(), m.top(), m.right(), m.bottom())
            self.layout_principale.setSpacing(self._spaziatura_layout)
            self.contenitore_barra.show()
            self.tabs.tabBar().show()
            for _s in self._splits:
                _s['testata'].show()
            if self._era_massimizzata:
                finestra.showMaximized()
            else:
                finestra.showNormal()
            # riappare cio' che era visibile: raccolta/segnalibri e risultati di ricerca
            self._aggiorna_indice_pdf()
            self._mostra_pannello_ricerca(bool(self.risultati_ricerca))
        for v in self._visualizzatori():
            v.imposta_modalita_schermo_intero(attivo)
            v.aggiorna_pulsante_schermo_intero()
            QTimer.singleShot(0, v._applica_adatta_larghezza)
            QTimer.singleShot(0, v._assicura_pagine_visibili)

    def _chiudi_tab_da(self, indice: int):
        """Chiude il tab indicato e tutti quelli alla sua destra"""
        for i in range(self.tabs.count() - 1, indice - 1, -1):
            self._chiudi_tab(i)

    def _chiudi_tutti_tab(self):
        self._chiudi_tab_da(0)

    def _chiudi_tab_corrente(self):
        if self._split and self._split_attivo:
            self._chiudi_split()
        elif self.tabs.count():
            self._chiudi_tab(self.tabs.currentIndex())

    def _sposta_tab_corrente(self, passo: int):
        n = self.tabs.count()
        if n > 1:
            self.tabs.setCurrentIndex((self.tabs.currentIndex() + passo) % n)

    def _tab_cambiato(self, indice: int):
        self._conferma_editor_testo()
        self._split_attivo = False
        v = self.tabs.widget(indice) if indice >= 0 else None
        if v is not None and v.percorso_corrente:
            self.setWindowTitle(
                f"{Config.APP_NAME} - {v.nome_visualizzato or Path(v.percorso_corrente).name}")
        self._aggiorna_indicatori_salvataggio()
        if hasattr(self, "_n_nativi"):
            self._aggiorna_indice_pdf()

    def _tasto_guida(self, evento) -> bool:
        """Freccia su/giu' con la guida attiva: la sposta di una riga, qualunque
        sia il widget col focus (tranne dove servono per scrivere o scegliere)"""
        if not self.guida_attiva:
            return False
        if int(evento.modifiers()) & ~int(Qt.KeypadModifier):
            return False
        if not self.window().isActiveWindow() or QApplication.activePopupWidget() is not None:
            return False
        if isinstance(QApplication.focusWidget(), (QTextEdit, QPlainTextEdit, QSpinBox, QComboBox)):
            return False
        v = self.visualizzatore_corrente()
        if v is None:
            return False
        return v.guida_da_tastiera(-1 if evento.key() == Qt.Key_Up else 1)

    def eventFilter(self, oggetto, evento):
        if (evento.type() == QEvent.KeyPress and evento.key() in (Qt.Key_Up, Qt.Key_Down)
                and self._tasto_guida(evento)):
            return True
        if (evento.type() == QEvent.KeyPress
                and evento.key() in (Qt.Key_Return, Qt.Key_Enter, Qt.Key_Escape)
                and self.window().isActiveWindow() and QApplication.activePopupWidget() is None
                and not isinstance(QApplication.focusWidget(), (QTextEdit, QPlainTextEdit, QLineEdit))):
            for _v in self._visualizzatori():
                if _v.canvas._multi is not None:        # Invio conclude, Esc annulla la freccia
                    if evento.key() == Qt.Key_Escape:
                        _v.canvas.annulla_multi()
                    else:
                        _v.canvas.termina_multi()
                    return True
        if (self.collegamento_in_attesa is not None and evento.type() == QEvent.KeyPress
                and evento.key() == Qt.Key_Escape and self.window().isActiveWindow()
                and QApplication.activePopupWidget() is None
                and QApplication.activeModalWidget() is None
                and not isinstance(QApplication.focusWidget(), (EditorTestoInline, QLineEdit))):
            self.annulla_collegamento_in_attesa()
            return True
        # Esc esce dallo schermo intero (ma non mentre si scrive un testo sulla pagina)
        if (self._schermo_intero and evento.type() == QEvent.KeyPress
                and evento.key() == Qt.Key_Escape and self.window().isActiveWindow()
                and QApplication.activePopupWidget() is None
                and QApplication.activeModalWidget() is None
                and not isinstance(QApplication.focusWidget(), EditorTestoInline)):
            self.imposta_schermo_intero(False)
            return True
        if (self._split is not None and evento.type() == QEvent.MouseButtonPress
                and oggetto.isWidgetType()):
            self._aggiorna_pannello_da_widget(oggetto)
        # Clic con il tasto centrale su un tab = chiudilo
        barra = self.tabs.tabBar()
        if (oggetto is barra and evento.type() == QEvent.MouseButtonRelease
                and evento.button() == Qt.MiddleButton):
            i = barra.tabAt(evento.pos())
            if i >= 0:
                self._chiudi_tab(i)
                return True
        return super().eventFilter(oggetto, evento)

    # ------------------------------------------------------------------
    # OCR: crea una copia ricercabile senza toccare il documento originale
    # ------------------------------------------------------------------
    def avvia_ocr_corrente(self, apri_editor=False):
        self._ocr_apri_editor = bool(apri_editor)
        viewer = self.visualizzatore_corrente()
        if viewer is None or not viewer.percorso_corrente:
            QMessageBox.information(self, "OCR", "Apri prima un PDF da elaborare.")
            return
        sorgente = os.path.abspath(viewer.percorso_corrente)
        if not sorgente.lower().endswith(".pdf") or not os.path.isfile(sorgente):
            QMessageBox.warning(self, "OCR", "L'OCR è disponibile sui file PDF salvati su disco.")
            return
        # OCRmyPDF può essere disponibile come comando oppure come modulo Python.
        ocrmypdf_disponibile = bool(shutil.which("ocrmypdf"))
        if not ocrmypdf_disponibile:
            try:
                controllo = subprocess.run(
                    [sys.executable, "-m", "ocrmypdf", "--version"],
                    capture_output=True, text=True, timeout=10)
                ocrmypdf_disponibile = controllo.returncode == 0
            except Exception:
                ocrmypdf_disponibile = False
        if not ocrmypdf_disponibile:
            QMessageBox.information(
                self, "OCRmyPDF non installato",
                "Per usare l'OCR installa OCRmyPDF nello stesso Python del lettore:\n\n"
                "py -m pip install ocrmypdf\n\n"
                "Tesseract deve essere installato e deve contenere i modelli ita e eng.\n"
                "Il lettore cercherà anche Tesseract nelle cartelle di installazione comuni.")
            return
        nome = Path(sorgente)
        suggerito = str(nome.with_name(nome.stem + "_ricercabile.pdf"))
        destinazione, _ = QFileDialog.getSaveFileName(
            self, "Salva PDF con OCR", suggerito, "File PDF (*.pdf)")
        if not destinazione:
            return
        if not destinazione.lower().endswith(".pdf"):
            destinazione += ".pdf"
        if os.path.abspath(destinazione) == sorgente:
            QMessageBox.warning(self, "Destinazione non valida",
                                "Scegli un nome diverso: il PDF originale non verrà modificato.")
            return
        if os.path.exists(destinazione):
            risposta = QMessageBox.question(
                self, "Sovrascrivere?", f"Il file esiste già:\n{destinazione}\n\nSovrascriverlo?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if risposta != QMessageBox.Yes:
                return
            try:
                os.remove(destinazione)
            except OSError as e:
                QMessageBox.critical(self, "Errore", f"Impossibile sostituire il file:\n{e}")
                return

        self.btn_ocr.setEnabled(False)
        self.btn_ocr.setText("⏳ OCR…")
        self._ocr_worker = LavoratoreOCR(sorgente, destinazione, parent=self)
        self._ocr_worker.terminato.connect(self._ocr_terminato)
        self._ocr_worker.start()

    def _ocr_terminato(self, successo: bool, percorso: str, messaggio: str):
        self.btn_ocr.setEnabled(True)
        self.btn_ocr.setText("🔎 OCR")
        if successo:
            if getattr(self, "_ocr_apri_editor", False):
                try:
                    if fitz is None:
                        raise RuntimeError("PyMuPDF non è disponibile.")
                    # Mostra il testo OCR come testo continuo: elimina gli a capo
                    # tra righe, blocchi e pagine, sostituendoli con un singolo spazio.
                    # La normalizzazione evita anche spazi multipli accidentali.
                    with fitz.open(percorso) as documento_ocr:
                        parti_pagine = []
                        for pagina in documento_ocr:
                            testo_pagina = pagina.get_text("text", sort=True) or ""
                            testo_pagina = re.sub(r"\s+", " ", testo_pagina).strip()
                            if testo_pagina:
                                parti_pagine.append(testo_pagina)
                        testo_ocr = " ".join(parti_pagine)
                    editor = FinestraEditorOCR(testo_ocr, Path(percorso).stem, self)
                    self._finestra_editor_ocr = editor
                    editor.show()
                    editor.raise_()
                    editor.activateWindow()
                except Exception as e:
                    QMessageBox.critical(self, "Editor OCR",
                                         f"Non riesco ad aprire il testo riconosciuto:\\n{e}")
            risposta = QMessageBox.question(
                self, "OCR completato",
                "È stato creato il PDF ricercabile.\n\n"
                f"{percorso}\n\nVuoi aprirlo in una nuova scheda?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.Yes)
            if risposta == QMessageBox.Yes:
                self.apri_pdf(percorso)
        else:
            QMessageBox.critical(
                self, "Errore OCR",
                "Non è stato possibile completare l'OCR.\n\n" + messaggio +
                "\n\nControlla che Tesseract e i dati linguistici ita/eng siano installati.")
        worker = getattr(self, "_ocr_worker", None)
        if worker is not None:
            worker.deleteLater()
            self._ocr_worker = None

    # ------------------------------------------------------------------
    # Apertura file (dialogo + drag & drop)
    # ------------------------------------------------------------------
    def apri_da_altra_istanza(self, percorsi: list, pagina: int):
        """File arrivati da un secondo avvio del programma: si aprono qui"""
        if self.isMinimized():
            self.showNormal()
        self.show()
        self.raise_()
        self.activateWindow()
        for percorso in percorsi:
            self.apri_pdf(percorso, pagina if pagina and pagina > 0 else None)

    def apri_file(self):
        percorsi, _ = QFileDialog.getOpenFileNames(
            self, "Seleziona uno o più file", "",
            "Tutti i supportati (*.pdf *.epub *.odt *.ott *.docx *.dotx *.doc *.rtf);;"
            "File PDF (*.pdf);;File EPUB (*.epub);;"
            "Documenti (*.odt *.ott *.docx *.dotx *.doc *.rtf)"
        )
        for percorso in percorsi:
            self.apri_pdf(percorso)

    def dragEnterEvent(self, event):
        if event.mimeData().hasFormat(MIME_TAB):
            event.acceptProposedAction()
        elif event.mimeData().hasUrls() and any(
            url.isLocalFile() and url.toLocalFile().lower().endswith(Config.ESTENSIONI_APRIBILI)
            for url in event.mimeData().urls()
        ):
            event.acceptProposedAction()
        else:
            event.ignore()

    def dropEvent(self, event):
        self._mostra_ombra_split(None)
        if event.mimeData().hasFormat(MIME_TAB):
            self._rilascio_tab(event)
            return
        percorsi = [
            url.toLocalFile()
            for url in event.mimeData().urls()
            if url.isLocalFile() and url.toLocalFile().lower().endswith(Config.ESTENSIONI_APRIBILI)
        ]
        if not percorsi:
            event.ignore()
            return
        event.acceptProposedAction()
        for percorso in percorsi:
            self.apri_pdf(percorso)

    # ------------------------------------------------------------------
    # Spostamento dei tab tra finestre / istanze
    # ------------------------------------------------------------------
    def avvia_trascinamento_tab(self, v: 'VisualizzatorePDF', hot_spot: QPoint):
        """Avvia il drag & drop di un tab (chiamato dalla barra dei tab).
        Esito: rilasciato su un'altra finestra -> il tab si sposta li';
        rilasciato fuori da ogni finestra -> si apre in una nuova istanza."""
        indice = self.tabs.indexOf(v)
        if indice < 0 or not v.percorso_corrente:
            return
        # Il tab verra' riaperto altrove leggendo il file: prima si decide delle modifiche
        if not self._risolvi_modifiche_pdf(v.percorso_corrente, "spostare il tab", chiudendo=False):
            return
        dati = {
            "percorso": v.percorso_corrente,
            "pagina": v._pagina_corrente_stimata(),
            "sorgente": self._id_finestra,
        }
        mime = QMimeData()
        mime.setData(MIME_TAB, json.dumps(dati).encode("utf-8"))

        barra = self.tabs.tabBar()
        drag = QDrag(barra)
        drag.setMimeData(mime)
        drag.setPixmap(barra.grab(barra.tabRect(indice)))
        drag.setHotSpot(hot_spot)
        azione = drag.exec_(Qt.MoveAction | Qt.CopyAction, Qt.MoveAction)
        pos_rilascio = QCursor.pos()

        if azione == Qt.MoveAction:
            # Un'altra finestra ha preso in carico il tab
            QTimer.singleShot(0, lambda: self._tab_spostato_altrove(v))
        elif azione == Qt.IgnoreAction and self.tabs.count() > 1:
            # Rilasciato nel vuoto: il tab diventa una nuova istanza
            if self._avvia_nuova_istanza(dati["percorso"], dati["pagina"], pos_rilascio):
                QTimer.singleShot(0, lambda: self._tab_spostato_altrove(v))
        # CopyAction = rilasciato su questa stessa finestra: nessuna modifica

    def _tab_spostato_altrove(self, v: 'VisualizzatorePDF'):
        self._dimentica_porzioni_di(v.percorso_corrente)
        indice = self.tabs.indexOf(v)
        if indice >= 0:
            self._chiudi_tab(indice)
        if self.tabs.count() == 0:
            self.close()  # finestra rimasta senza tab: ha esaurito il suo scopo

    def _rilascio_tab(self, event):
        """Un tab e' stato rilasciato su questa finestra"""
        try:
            dati = json.loads(bytes(event.mimeData().data(MIME_TAB)).decode("utf-8"))
            percorso = dati["percorso"]
        except Exception:
            event.ignore()
            return
        if dati.get("sorgente") == self._id_finestra:
            # Tab rilasciato sulla propria finestra: al centro di un documento divide la
            # finestra, altrimenti non c'e' nulla da spostare
            zona = self._zona_split(event.pos(), event.mimeData())
            if zona is not None:
                QTimer.singleShot(0, lambda z=zona: self.dividi_con_tab(z[0], z[1], z[3]))
            event.setDropAction(Qt.CopyAction)
            event.accept()
            return
        self.apri_pdf(percorso, dati.get("pagina"))
        self.activateWindow()
        self.raise_()
        event.setDropAction(Qt.MoveAction)
        event.accept()

    def _avvia_nuova_istanza(self, percorso: str, pagina: int, pos: QPoint) -> bool:
        """Lancia un nuovo processo del programma con il PDF indicato,
        posizionando la finestra dove e' stato rilasciato il tab"""
        if getattr(sys, "frozen", False):
            comando = [sys.executable]
        else:
            comando = [sys.executable, os.path.abspath(sys.argv[0])]
        comando += [percorso, f"--pagina={pagina}", f"--pos={pos.x()},{pos.y()}"]
        try:
            if IS_WINDOWS:
                # CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP: nessuna console,
                # e il nuovo processo non dipende da questo
                subprocess.Popen(comando, creationflags=0x08000000 | 0x00000200, close_fds=True)
            else:
                subprocess.Popen(comando, start_new_session=True, close_fds=True)
            return True
        except Exception as e:
            QMessageBox.critical(self, "Errore", f"Impossibile aprire una nuova finestra:\n\n{e}")
            return False

    # ------------------------------------------------------------------
    # Raccolta di porzioni (condivisa tra i tab)
    # ------------------------------------------------------------------
    @property
    def guida_attiva(self) -> bool:
        return self.guida_modo != "off"

    def imposta_sfondo_schermo_intero(self, chiave: str):
        """Sceglie il colore dello spazio attorno al documento a schermo intero (tutti i tab)"""
        if chiave not in Config.SFONDI_SCHERMO_INTERO:
            return
        self.sfondo_schermo_intero = chiave
        self.settings.setValue("sfondo_schermo_intero", chiave)
        for v in self._visualizzatori():
            v.aggiorna_menu_sfondo()
            v.aggiorna_sfondo_schermo_intero()

    def imposta_tratto_modo(self, modo: str):
        """Sceglie il tratto del pennarello (dritto / mano libera) in tutti i tab"""
        if modo not in [k for k, _ in Config.TRATTO_MODI]:
            return
        self.tratto_modo = modo
        self.settings.setValue("tratto_modo", modo)
        for v in self._visualizzatori():
            v.aggiorna_menu_tratto()

    def imposta_guida_modo(self, modo: str):
        """Sceglie il tipo di guida di lettura (off / freccia / fascia / entrambe) in tutti i tab"""
        if modo not in [k for k, _ in Config.GUIDA_MODI]:
            return
        self.guida_modo = modo
        self.settings.setValue("guida_modo", modo)
        if modo != "off":
            self.guida_ultimo_modo = modo
            self.settings.setValue("guida_ultimo_modo", modo)
        for v in self._visualizzatori():
            v.aggiorna_menu_guida()
            v.canvas._guida = None
            v.canvas._guida_tastiera = False
            v.canvas.update()
            v.canvas._aggiorna_guida(
                v.canvas.mapFromGlobal(QCursor.pos()) if self.guida_attiva and v.canvas.underMouse()
                else None)
        # Con la guida attiva le frecce vanno alla pagina (non alla casella di ricerca)
        corrente = self.visualizzatore_corrente()
        if modo != "off" and corrente is not None and not self.campo_ricerca.hasFocus():
            corrente.scroll.setFocus()

    def imposta_colore(self, chiave: str):
        """Sceglie il colore per le prossime evidenziazioni (tutti i tab)"""
        if chiave not in Config.COLORI_EVIDENZIAZIONE:
            return
        self.colore_evidenziazione = chiave
        self.settings.setValue("colore_evidenziazione", chiave)
        for v in self._visualizzatori():
            v._aggiorna_pulsanti_colore()

    def imposta_sottolinea_colore(self, chiave: str):
        if chiave not in Config.COLORI_SOTTOLINEATURA:
            return
        self.sottolinea_colore = chiave
        self.settings.setValue("sottolinea_colore", chiave)
        for v in self._visualizzatori():
            v.aggiorna_pulsante_colore_sott()

    def cambia_colore_sottolineatura(self, f: Frammento, chiave: str):
        if (f is None or not f.sottolineatura or chiave not in Config.COLORI_SOTTOLINEATURA
                or (f.colore_sott or Config.COLORE_SOTTOLINEATURA_PREDEFINITO) == chiave):
            return
        f.colore_sott = chiave
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio(f"🎨 Sottolineatura {Config.COLORI_SOTTOLINEATURA[chiave]['nome'].lower()}")

    def cambia_colore_frammento(self, f: Frammento, chiave: str):
        """Cambia il colore di un'evidenziazione gia' fatta (salvataggio differito)"""
        if (f is None or chiave not in Config.COLORI_EVIDENZIAZIONE
                or f.colori_usati() == {chiave}):
            return
        f.colore = chiave
        f.col_rect, f.col_tratti, f.col_sel = [], [], []   # tutta la voce dello stesso colore
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio(f"🎨 Evidenziazione in {Config.COLORI_EVIDENZIAZIONE[chiave]['nome'].lower()}")

    def raccolta_modificata(self):
        """Ridisegna le evidenziazioni in tutti i tab"""
        for v in self._visualizzatori():
            v.canvas.update()
        self._aggiorna_lista_raccolta()

    def _messaggio(self, testo: str, durata_ms: int = 2500):
        v = self.visualizzatore_corrente()
        if v is not None:
            v.mostra_messaggio_temporaneo(testo, durata_ms)

    def voci_raccolta(self) -> List[Frammento]:
        """Le voci vere della raccolta (esclusi i segni verticali, che restano solo
        evidenziati sul PDF)"""
        if not self.raccolta_gerarchica:
            return [f for f in self.frammenti_raccolta if not f.senza_voce]
        return [f for _k, _p, voci in self._gruppi_raccolta() for f in voci]

    def svuota_raccolta(self):
        # La raccolta ora e' persistente: chiede conferma prima di perderla
        if self.frammenti_raccolta:
            risposta = QMessageBox.question(
                self, "Svuota raccolta",
                f"Eliminare tutte le {len(self.voci_raccolta())} porzioni raccolte?\n"
                + ("L'operazione non si puo' annullare." if Config.SALVATAGGIO_AUTOMATICO else
                   "I PDF vengono modificati solo quando li salvi (puoi anche scartare le modifiche)."),
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No
            )
            if risposta != QMessageBox.Yes:
                return
        # Rimuove l'allegato dai PDF che contenevano porzioni (scrittura differita)
        self._richiedi_salvataggio(list(self._percorsi_caricati.values()))
        self.frammenti_raccolta = [f for f in self.frammenti_raccolta
                                   if f.segnalibro or f.sottolineatura or f.collegamento]
        self.raccolta_modificata()
        self._messaggio("🗑️ Raccolta svuotata (segnalibri e sottolineature restano)")

    def copia_raccolta_negli_appunti(self):
        voci = self.voci_raccolta()
        if not voci:
            return

        html_combinato = self._costruisci_html_raccolta()
        testo_combinato = self._costruisci_testo_raccolta()

        mime = QMimeData()
        mime.setHtml(html_combinato)
        mime.setText(testo_combinato)
        QApplication.clipboard().setMimeData(mime)

        self._messaggio(f"📋 {len(voci)} porzioni copiate negli appunti")

    def esporta_raccolta_in_pdf(self):
        """Crea il PDF della raccolta in un file temporaneo e lo mostra in una
        finestra separata: il salvataggio avviene solo dopo averlo controllato"""
        if not self.voci_raccolta():
            return
        try:
            descrittore, temporaneo = tempfile.mkstemp(prefix="raccolta_anteprima_", suffix=".pdf",
                                                      dir=str(CARTELLA_TEMP_APP))
            os.close(descrittore)
        except Exception as e:
            QMessageBox.critical(self, "Errore esportazione", f"Impossibile creare l'anteprima:\n\n{e}")
            return
        try:
            html_combinato = self._costruisci_html_raccolta()
            html_completo = f"""<!doctype html>
<html lang="it">
<head><meta charset="utf-8"></head>
<body style="{ESPORTA_STILE_BASE}">{html_combinato}</body>
</html>"""
            scrivi_pdf_da_html(html_completo, temporaneo)
        except Exception as e:
            self._elimina_file_temporaneo(temporaneo)
            QMessageBox.critical(self, "Errore esportazione", f"Impossibile creare il PDF:\n\n{e}")
            return

        anteprima = AnteprimaEsportazione(self, temporaneo)
        if anteprima.lettore.numero_tab() == 0:
            # l'anteprima non si e' aperta (errore gia' mostrato): niente da salvare
            anteprima.close()
            return
        vive = []
        for w in getattr(self, "_finestre_anteprima", []):
            try:
                if w.isVisible():
                    vive.append(w)
            except RuntimeError:
                pass        # finestra gia' chiusa e distrutta da Qt
        self._finestre_anteprima = vive
        geo = self.geometry()
        anteprima.move(geo.x() + 40 + 30 * len(self._finestre_anteprima), geo.y() + 40)
        anteprima.show()
        anteprima.raise_()
        anteprima.activateWindow()
        self._finestre_anteprima.append(anteprima)
        self._messaggio("👁 Anteprima pronta: controllala, poi salvala o chiudila", 4000)

    @staticmethod
    def _elimina_file_temporaneo(percorso: str):
        try:
            os.remove(percorso)
        except OSError:
            pass

    def _costruisci_html_raccolta(self) -> str:
        """HTML della raccolta per l'esportazione: tutto in Liberation Serif 12
        (grassetto, corsivo e sottolineato restano)"""
        return _uniforma_font_html(self._unisci_html_raccolta())

    def _unisci_html_raccolta(self) -> str:
        """Unisce l'HTML di ciascuna porzione raccolta, separandole con un
        po' di spazio verticale."""
        separatore = f'<div style="height:{Config.SPAZIO_TRA_FRAMMENTI_EM}em;"></div>'
        if not self.raccolta_gerarchica:
            return separatore.join(self._html_voce(f) for f in self.voci_raccolta())
        blocchi = []
        for _chiave, percorso, voci in self._gruppi_raccolta():
            nome = Path(percorso).name if percorso else "(senza file)"
            titolo = ('<p align="center" style="text-align:center;margin:0 0 1.6em 0;">'
                      f'<img src="{segnalibro_png_data_uri()}" style="height:1em;" />&nbsp;'
                      f'<b><u>{html_lib.escape(nome)}</u></b></p>')
            blocchi.append(titolo + separatore.join(self._html_voce(f) for f in voci))
        return separatore.join(blocchi)

    def _costruisci_testo_raccolta(self) -> str:
        """Testo semplice della raccolta (con il nome del file prima di ogni gruppo, se gerarchica)"""
        if not self.raccolta_gerarchica:
            return "\n\n".join(self._testo_voce(f) for f in self.voci_raccolta())
        blocchi = []
        for _chiave, percorso, voci in self._gruppi_raccolta():
            nome = Path(percorso).name if percorso else "(senza file)"
            blocchi.append(nome + "\n\n" + "\n\n".join(self._testo_voce(f) for f in voci))
        return "\n\n\n".join(blocchi)

    # ------------------------------------------------------------------
    # Salvataggio / ripristino della raccolta DENTRO i PDF
    # ------------------------------------------------------------------
    def _visualizzatore_di(self, percorso) -> Optional['VisualizzatorePDF']:
        """Il tab in cui e' aperto il PDF indicato (None se non e' aperto)"""
        if not percorso:
            return None
        chiave = self._chiave_percorso(percorso)
        for v in self._visualizzatori():
            if v.percorso_corrente and self._chiave_percorso(v.percorso_corrente) == chiave:
                return v
        return None

    @staticmethod
    def _frammento_a_dict(f: Frammento) -> dict:
        d = {
            "pagina": f.pagina,
            "rect": [f.rect_pdf.x0, f.rect_pdf.y0, f.rect_pdf.x1, f.rect_pdf.y1],
            "html": f.html,
            "testo": f.testo,
            "colore": f.colore,
        }
        if f.senza_voce:
            d["senza_voce"] = True
        if f.segnalibro:
            d["segnalibro"] = True
        if f.segn_titolo:
            d["segn_titolo"] = f.segn_titolo
        if f.segn_colore:
            d["segn_colore"] = f.segn_colore
        if f.uid:
            d["uid"] = f.uid
        if f.cont_di:
            d["cont_di"] = f.cont_di
        if f.parentesi:
            d["parentesi"] = True
        if f.collegamento:
            d["collegamento"] = f.collegamento
        if f.sottolineatura:
            d["sottolineatura"] = True
            if f.forma:
                d["forma"] = f.forma
            if f.freccia:
                d["freccia"] = True
            d["colore_sott"] = f.colore_sott
        if f.rect_extra:
            d["rect_extra"] = [[r.x0, r.y0, r.x1, r.y1] for r in f.rect_extra]
        if len(f.colori_usati()) > 1:     # parti di colori diversi
            d["col_rect" if not f.tratto else "col_sel"] = f.colori_rettangoli()
            if f.tratto:
                d["col_tratti"] = f.colori_tratti()
        if f.tratto:
            d["tratto"] = f.tratto
            d["spessore"] = f.spessore
            if f.tratti_extra:
                d["tratti_extra"] = f.tratti_extra
            if f.rect_sel:
                d["rect_sel"] = [[r.x0, r.y0, r.x1, r.y1] for r in f.rect_sel]
        return d

    @staticmethod
    def _dict_a_frammento(d: dict, percorso: str) -> Frammento:
        f = Frammento(
            int(d["pagina"]), fitz.Rect(*d["rect"]),
            d.get("html", ""), d.get("testo", ""), percorso,
        )
        if d.get("colore") in Config.COLORI_EVIDENZIAZIONE:
            f.colore = d["colore"]
        f.senza_voce = bool(d.get("senza_voce"))
        f.segnalibro = bool(d.get("segnalibro"))
        f.segn_titolo = d.get("segn_titolo") or None
        f.segn_colore = d.get("segn_colore") if d.get("segn_colore") in Config.COLORI_SEGNALIBRO else None
        f.uid = d.get("uid") or None
        f.cont_di = d.get("cont_di") or None
        f.parentesi = bool(d.get("parentesi"))
        c = d.get("collegamento")
        if isinstance(c, dict) and c.get("percorso") and c.get("testo"):
            f.collegamento = {"percorso": str(c["percorso"]), "testo": str(c["testo"]),
                              "pagina": int(c.get("pagina") or 0), "rect": c.get("rect"),
                              "nome": str(c.get("nome") or "")}
            f.senza_voce = True
        f.sottolineatura = bool(d.get("sottolineatura"))
        f.freccia = f.sottolineatura and bool(d.get("freccia"))
        f.forma = d.get("forma") if (f.sottolineatura and d.get("forma") in Config.NOMI_FORMA) else None
        f.colore_sott = d.get("colore_sott") if d.get("colore_sott") in Config.COLORI_SOTTOLINEATURA else None
        f.rect_extra = [fitz.Rect(*r) for r in d.get("rect_extra", [])]
        for nome in ("col_rect", "col_tratti", "col_sel"):
            setattr(f, nome, [c if c in Config.COLORI_EVIDENZIAZIONE else f.colore
                              for c in d.get(nome, [])])
        if d.get("tratto"):
            f.tratto = [[float(x), float(y)] for x, y in d["tratto"]]
            f.tratti_extra = [[[float(x), float(y)] for x, y in t]
                              for t in d.get("tratti_extra", [])]
            f.rect_sel = [fitz.Rect(*r) for r in d.get("rect_sel", [])]
            f.spessore = d.get("spessore") or Config.SPESSORE_EVIDENZIATORE_PT
        return f

    def _dopo_apertura_pdf(self, v: 'VisualizzatorePDF'):
        """Appena aperto un tab: legge le porzioni salvate nel PDF e allinea
        l'evidenziazione della voce selezionata nell'elenco"""
        self._ripristina_porzioni_documento(v)
        self._aggiorna_indice_pdf()
        self._selezione_lista_cambiata()

    def _ripristina_porzioni_documento(self, v: 'VisualizzatorePDF', migra: bool = True):
        """Alla prima apertura di un PDF in questa sessione, legge le
        porzioni salvate al suo interno e le aggiunge all'elenco."""
        percorso = v.percorso_corrente
        if not percorso or v.documento is None:
            return
        chiave = self._chiave_percorso(percorso)
        if chiave in self._percorsi_caricati:
            # porzioni gia' in memoria (documento chiuso e riaperto): usano il percorso attuale
            for f in self.frammenti_raccolta:
                if f.percorso_documento and self._chiave_percorso(f.percorso_documento) == chiave:
                    f.percorso_documento = percorso
            return
        self._percorsi_caricati[chiave] = percorso

        nome = Config.NOME_ALLEGATO_RACCOLTA
        try:
            if nome not in v.documento.embfile_names():
                return
            dati = json.loads(v.documento.embfile_get(nome).decode("utf-8"))
            salvate = [self._dict_a_frammento(d, percorso) for d in dati.get("frammenti", [])]
        except Exception as e:
            # Non sovrascrivere dati che non si riesce a leggere
            self._salvataggio_bloccato.add(chiave)
            QMessageBox.warning(
                self, "Raccolta non leggibile",
                f"Questo PDF contiene una raccolta salvata che non è stato possibile leggere:\n\n{e}\n\n"
                "Per non perderla, in questa sessione le nuove porzioni NON verranno "
                "salvate nel PDF."
            )
            return

        if not salvate:
            return
        self.frammenti_raccolta.extend(salvate)
        self.raccolta_modificata()
        n_voci = len([f for f in salvate if not f.senza_voce])
        if n_voci:
            self._messaggio(f"📚 Ripristinate {n_voci} porzioni salvate in questo PDF", 4000)

        # PDF salvato con la vecchia versione (solo allegato): aggiunge ora le
        # annotazioni standard, cosi' le evidenziazioni si vedono anche altrove
        if (migra and Config.SCRIVI_ANNOTAZIONI_PDF and Config.MIGRA_ANNOTAZIONI_ALL_APERTURA
                and os.access(percorso, os.W_OK)
                and v.documento.can_save_incrementally()
                and not (documento_ha_annotazioni_app(v.documento)
                         and documento_ha_segnalibri_app(v.documento))):
            self._richiedi_salvataggio({percorso})

    def _dimentica_porzioni_di(self, percorso):
        """Toglie dalla raccolta in memoria le porzioni di un PDF (che sono
        gia' salvate al suo interno): usato quando il tab passa a un'altra
        finestra/istanza, che le rileggera' dal PDF."""
        if not percorso:
            return
        chiave = self._chiave_percorso(percorso)
        self.frammenti_raccolta = [
            f for f in self.frammenti_raccolta
            if not (f.percorso_documento and self._chiave_percorso(f.percorso_documento) == chiave)
        ]
        self._percorsi_caricati.pop(chiave, None)
        self._percorsi_da_salvare.pop(chiave, None)
        self.raccolta_modificata()
        self._aggiorna_indicatori_salvataggio()

    def _richiedi_salvataggio(self, percorsi):
        """Segna i PDF con modifiche non ancora scritte. Con
        Config.SALVATAGGIO_AUTOMATICO la scrittura avviene poco dopo l'ultima
        modifica; altrimenti solo quando l'utente salva (Salva / Ctrl+S) o,
        chiudendo, sceglie di salvare."""
        for percorso in percorsi:
            if percorso:
                chiave = self._chiave_percorso(percorso)
                if chiave not in self._salvataggio_bloccato:
                    self._percorsi_da_salvare[chiave] = percorso
        if Config.SALVATAGGIO_AUTOMATICO:
            self._timer_salvataggio.start(Config.RITARDO_SALVATAGGIO_MS)
        self._aggiorna_indicatori_salvataggio()

    def _ha_modifiche(self, percorso) -> bool:
        return bool(percorso) and self._chiave_percorso(percorso) in self._percorsi_da_salvare

    def _aggiorna_indicatori_salvataggio(self):
        """Pallino sul tab dei PDF modificati e stato dei pulsanti Salva/Scarta"""
        for i in range(self.tabs.count()):
            v = self.tabs.widget(i)
            if not v.percorso_corrente:
                continue
            nome = v.nome_visualizzato or Path(v.percorso_corrente).name
            testo = ("● " + nome) if self._ha_modifiche(v.percorso_corrente) else nome
            if self.tabs.tabText(i) != testo:
                self.tabs.setTabText(i, testo)
        self._aggiorna_testata_split()
        v = self.visualizzatore_corrente()
        modificato = v is not None and self._ha_modifiche(v.percorso_corrente)
        self.btn_salva.setEnabled(v is not None and bool(v.percorso_corrente))
        self.btn_epub.setEnabled(v is not None and bool(v.percorso_corrente))
        self.btn_scarta.setEnabled(modificato)
        self.btn_stampa.setEnabled(v is not None and v.documento is not None)
        self.btn_organizza.setEnabled(v is not None and v.documento is not None
                                      and bool(v.percorso_corrente))
        self.btn_leggi.setEnabled(v is not None and v.documento is not None
                                  or self.lettura_vocale.stato != "fermo")

    def salva_pdf_corrente(self):
        """Scrive nel PDF del tab corrente le modifiche non salvate"""
        self._conferma_editor_testo()
        v = self.visualizzatore_corrente()
        if v is None or not v.percorso_corrente:
            return
        if not self._ha_modifiche(v.percorso_corrente):
            self._messaggio("Nessuna modifica da salvare")
            return
        if self._file_mancante(v.percorso_corrente):
            QMessageBox.warning(
                self, "File non trovato",
                f"Il PDF non si trova più nella posizione originale:\n\n{v.percorso_corrente}\n\n"
                "Scegli dove salvare una copia con le modifiche.")
            self.salva_con_nome_corrente()
            return
        chiave = self._chiave_percorso(v.percorso_corrente)
        self._riscrittura_rifiutata.discard(chiave)  # con un salvataggio esplicito si puo' richiedere di nuovo
        if self._salva_porzioni_modificate(solo=[chiave]):
            self._messaggio("💾 Modifiche salvate nel PDF")

    def _annulla_corrente(self, ripristina: bool):
        v = self.visualizzatore_corrente()
        if v is not None:
            v.annulla_modifica(ripristina)

    def _navigazione_corrente(self, verso: int):
        """Alt+freccia: indietro/avanti nella cronologia dei collegamenti del tab corrente"""
        v = self.visualizzatore_corrente()
        if v is None:
            return
        v.naviga_indietro() if verso < 0 else v.naviga_avanti()

    def _stampa_cups(self, sorgente, pagine: list, stampante) -> bool:
        """Linux: invia a CUPS (comando 'lp') il PDF delle sole pagine scelte, senza
        trasformarle in immagini: il testo resta vettoriale, i dati inviati sono pochi KB per
        pagina e la stampante/driver fa il resto, come le altre applicazioni.
        Restituisce True se la stampa e' stata accodata, False per ripiegare sul metodo
        a immagini."""
        lp = shutil.which("lp")
        if not lp:
            return False
        # I lavori lunghi possono bloccare la coda o la stampante: si inviano a blocchi.
        # Il numero e' pari, cosi' in fronte-retro ogni blocco inizia su un foglio nuovo.
        per_blocco = 30
        blocchi = [pagine[i:i + per_blocco] for i in range(0, len(pagine), per_blocco)]
        copie = max(1, stampante.copyCount())
        giri, copie_lavoro = 1, copie
        if len(blocchi) > 1 and copie > 1 and stampante.collateCopies():
            giri, copie_lavoro = copie, 1     # copie fascicolate: una copia intera alla volta
        totale, inviati = giri * len(blocchi), 0
        tmp = None
        try:
            dati = sorgente.tobytes(garbage=0, deflate=False)
            titolo = Path(self.visualizzatore_corrente().percorso_corrente or "PDF").name
            cmd = [lp, "-n", str(copie_lavoro), "-o", "fit-to-page"]
            nome = (stampante.printerName() or "").strip()
            if nome:
                cmd += ["-d", nome]
            # "off" va detto esplicitamente: senza l'opzione CUPS usa il predefinito
            # della stampante, che puo' essere il fronte-retro
            duplex = {QPrinter.DuplexNone: "one-sided",
                      QPrinter.DuplexLongSide: "two-sided-long-edge",
                      QPrinter.DuplexShortSide: "two-sided-short-edge"}.get(stampante.duplex())
            if duplex:
                cmd += ["-o", f"sides={duplex}"]
            if stampante.colorMode() == QPrinter.GrayScale:
                cmd += ["-o", "print-color-mode=monochrome"]
            if stampante.collateCopies() and stampante.copyCount() > 1:
                cmd += ["-o", "collate=true"]
            for _giro in range(giri):
                for blocco in blocchi:
                    d = fitz.open("pdf", dati)
                    try:
                        d.select(blocco)
                        fd, tmp = tempfile.mkstemp(suffix=".pdf", prefix="leggi_pdf_stampa_")
                        os.close(fd)
                        # garbage=3 toglie dal file i dati delle pagine non incluse
                        d.save(tmp, garbage=3, deflate=False)
                    finally:
                        d.close()
                    parte = f" ({inviati + 1} di {totale})" if totale > 1 else ""
                    r = subprocess.run(cmd + ["-t", titolo + parte, tmp],
                                       capture_output=True, text=True, timeout=60)
                    if r.returncode != 0:
                        raise RuntimeError("lp: " + r.stderr.strip())
                    inviati += 1
                    os.remove(tmp)
                    tmp = None
            self._messaggio(f"🖨 {len(pagine)} pagine inviate alla stampante", 4000)
            return True
        except Exception as e:
            traceback.print_exc()
            if not inviati:
                return False
            # una parte e' gia' in coda: il metodo di riserva la stamperebbe due volte
            QMessageBox.warning(
                self, "Stampa",
                f"Inviati solo {inviati} blocchi su {totale} (da {per_blocco} pagine).\n"
                f"Controlla la coda prima di stampare le pagine mancanti.\n\n{e}")
            return True
        finally:
            if tmp:
                try:
                    os.remove(tmp)
                except OSError:
                    pass

    def _pagine_da_stampare(self, stampante, n: int, corrente: int) -> list:
        """Indici (da 0) delle pagine scelte nel dialogo di stampa.
        Su Linux il campo "Pages" e "Page Set" non passano da printRange()/fromPage():
        Qt li lascia tra le opzioni CUPS, che vanno lette (e tolte, per non applicarle
        due volte se si stampa tramite QPainter). Solleva ValueError se l'intervallo
        scritto non e' valido."""
        chiave = QPrintEngine.PrintEnginePropertyKey(0xfe00)   # PPK_CupsOptions
        motore = stampante.printEngine()
        valore = motore.property(chiave)
        elenco = list(valore) if isinstance(valore, (list, tuple)) else []
        opzioni = dict(zip(elenco[::2], elenco[1::2]))
        intervalli = str(opzioni.pop("page-ranges", "")).strip()
        parita = opzioni.pop("page-set", "")
        if elenco:
            motore.setProperty(chiave, [x for coppia in opzioni.items() for x in coppia])

        if stampante.printRange() == QPrinter.CurrentPage:
            return [corrente]
        if intervalli:
            scelte = set()
            for parte in filter(None, (x.strip() for x in intervalli.split(","))):
                m = re.fullmatch(r"(\d*)\s*(-?)\s*(\d*)", parte)
                if not m or not (m.group(1) or m.group(3)):
                    raise ValueError(intervalli)
                da = int(m.group(1) or 1)
                a = int(m.group(3) or n) if m.group(2) else da
                if da < 1 or a < da or da > n:
                    raise ValueError(intervalli)
                scelte.update(range(da - 1, min(a, n)))
            pagine = sorted(scelte)
        elif stampante.printRange() == QPrinter.PageRange:
            da, a = max(1, stampante.fromPage()), min(n, stampante.toPage())
            pagine = list(range(da - 1, a))
        else:
            pagine = list(range(n))
        # pari/dispari riferite al numero di pagina del documento
        if parita in ("odd", "even"):
            resto = 0 if parita == "odd" else 1
            pagine = [p for p in pagine if p % 2 == resto]
        if stampante.pageOrder() == QPrinter.LastPageFirst:
            pagine.reverse()
            stampante.setPageOrder(QPrinter.FirstPageFirst)   # ordine gia' applicato qui
        return pagine

    def stampa_corrente(self):
        """Stampa il PDF del tab corrente, comprese le modifiche non ancora salvate"""
        self._conferma_editor_testo()
        v = self.visualizzatore_corrente()
        if v is None or v.documento is None:
            return
        doc = v.documento
        n = doc.page_count
        stampante = QPrinter(QPrinter.HighResolution)
        stampante.setDocName(Path(v.percorso_corrente).name if v.percorso_corrente else "PDF")
        dlg = QPrintDialog(stampante, self)
        dlg.setOption(QAbstractPrintDialog.PrintPageRange, True)
        dlg.setOption(QAbstractPrintDialog.PrintCurrentPage, True)
        dlg.setMinMax(1, n)
        # spiegazione del campo "Pages" (presente solo nel dialogo Qt di Linux)
        suggerimento = (
            "Pagine singole e intervalli, separati da virgole.\n"
            "Esempio: 1,3,5-7 stampa le pagine 1, 3, 5, 6 e 7.\n"
            "Gli intervalli vanno scritti per intero (non 5-) e non devono sovrapporsi.\n"
            f"Il documento ha {n} pagine.")
        for nome in ("pagesRadioButton", "pagesLineEdit"):
            campo = dlg.findChild(QWidget, nome)
            if campo is not None:
                campo.setToolTip(suggerimento)
        if dlg.exec_() != QDialog.Accepted:
            return
        try:
            pagine = self._pagine_da_stampare(stampante, n, v._pagina_corrente_stimata())
        except ValueError as e:
            QMessageBox.warning(
                self, "Stampa",
                f"Intervallo di pagine non valido: {e}\n\n"
                f"Esempio: 1,3,5-7 (il documento ha {n} pagine).")
            return
        if not pagine:
            return

        # Copia in memoria con le evidenziazioni (anche quelle non ancora salvate):
        # sul PDF originale non si tocca nulla
        sorgente, copia = doc, None
        try:
            copia = fitz.open("pdf", doc.tobytes())
            if Config.SCRIVI_ANNOTAZIONI_PDF and v.percorso_corrente:
                chiave = self._chiave_percorso(v.percorso_corrente)
                porzioni = [f for f in self.frammenti_raccolta
                            if f.percorso_documento and not f.segnalibro
                            and self._chiave_percorso(f.percorso_documento) == chiave]
                sincronizza_annotazioni_pdf(copia, porzioni)
            sorgente = copia
        except Exception:
            # si stampa l'originale (senza le evidenziazioni non ancora salvate)
            if copia is not None:
                copia.close()
            copia = None

        # Linux: stampa diretta del PDF tramite CUPS (veloce); se non e' possibile si ripiega
        # sul metodo a immagini qui sotto
        if sys.platform.startswith("linux") and self._stampa_cups(sorgente, pagine, stampante):
            if copia is not None:
                copia.close()
            return

        copie = 1 if stampante.supportsMultipleCopies() else max(1, stampante.copyCount())
        progresso = QProgressDialog("Stampa in corso…", "Annulla", 0, len(pagine) * copie, self)
        progresso.setWindowTitle(Config.APP_NAME)
        progresso.setWindowModality(Qt.WindowModal)
        progresso.setMinimumDuration(0)
        painter = QPainter()
        try:
            def imposta_orientamento(p):
                """Orizzontale o verticale secondo la forma della pagina (larghezza e
                altezza di fitz.Rect sono proprieta', non funzioni)"""
                r = sorgente[p].rect
                orizzontale = r.width > r.height
                try:
                    stampante.setPageOrientation(
                        QPageLayout.Landscape if orizzontale else QPageLayout.Portrait)
                except AttributeError:        # Qt precedente alla 5.15
                    stampante.setOrientation(
                        QPrinter.Landscape if orizzontale else QPrinter.Portrait)

            imposta_orientamento(pagine[0])
            if not painter.begin(stampante):
                QMessageBox.warning(self, "Stampa", "Impossibile avviare la stampa.")
                return
            fatte, primo = 0, True
            for _c in range(copie):
                for p in pagine:
                    progresso.setValue(fatte)
                    QApplication.processEvents()
                    if progresso.wasCanceled():
                        painter.end()
                        return
                    if not primo:
                        imposta_orientamento(p)
                        stampante.newPage()
                    primo = False
                    pg = sorgente[p]
                    area = QRectF(stampante.pageRect(QPrinter.DevicePixel))
                    w_pt, h_pt = pg.rect.width, pg.rect.height
                    s = min(area.width() / w_pt, area.height() / h_pt)   # pixel di stampante per punto
                    k = 300.0 / 72.0        # 300 dpi bastano per testo nitido senza immagini enormi
                    pix = pg.get_pixmap(matrix=fitz.Matrix(k, k), colorspace=fitz.csRGB, alpha=False)
                    img = QImage(pix.samples, pix.width, pix.height, pix.stride,
                                 QImage.Format_RGB888)
                    w, h = w_pt * s, h_pt * s
                    painter.drawImage(QRectF(area.left() + (area.width() - w) / 2,
                                             area.top() + (area.height() - h) / 2, w, h), img)
                    fatte += 1
            painter.end()
            progresso.setValue(len(pagine) * copie)
            self._messaggio(f"🖨 {len(pagine)} pagine inviate alla stampante", 4000)
        except Exception as e:
            if painter.isActive():
                painter.end()
            QMessageBox.warning(self, "Stampa", f"Stampa non riuscita:\n\n{e}")
        finally:
            if copia is not None:
                copia.close()

    def ruota_documento_corrente(self):
        """Ruota tutte le pagine del PDF attivo di 90 gradi a ogni clic.
        Evidenziazioni, segnalibri, risultati di ricerca e testo aggiunto ruotano
        insieme alle pagine."""
        self._conferma_editor_testo()
        v = self.visualizzatore_corrente()
        if v is None or v.documento is None:
            return
        try:
            # Memorizza una sola volta le rotazioni iniziali, così ogni clic
            # aggiunge 90° rispetto all'orientamento originale.
            if not hasattr(v, "_rotazioni_originali") or v._rotazioni_originali is None:
                v._rotazioni_originali = [
                    v.documento[i].rotation for i in range(v.documento.page_count)
                ]
                v._rotazione_aggiunta = 0

            # Altezze (in punti) delle pagine PRIMA della rotazione: servono a
            # riportare nel nuovo orientamento le coordinate di evidenziazioni ecc.
            altezze = [v.documento[i].rect.height for i in range(v.documento.page_count)]

            v._rotazione_aggiunta = (getattr(v, "_rotazione_aggiunta", 0) + 90) % 360
            for i, rotazione in enumerate(v._rotazioni_originali):
                v.documento[i].set_rotation((rotazione + v._rotazione_aggiunta) % 360)
            self._ruota_contenuti_pdf(v, altezze)

            # Ricostruisce le pagine renderizzate per riflettere il nuovo orientamento.
            v._coda_rendering = []
            v.canvas.pagine = []
            v._prepara_pagine_documento()
            v._assicura_pagine_visibili()

            angolo = v._rotazione_aggiunta
            self.btn_ruota.setText(f"↻ Ruota ({angolo}°)")
            self.btn_ruota.setToolTip(
                f"Rotazione aggiunta: {angolo}°. Ogni clic ruota di altri 90°."
            )
        except Exception as e:
            QMessageBox.warning(
                self, "Rotazione non riuscita",
                f"Impossibile ruotare il documento:\n\n{e}"
            )

    def _ruota_contenuti_pdf(self, v, altezze: list):
        """Dopo una rotazione oraria di 90° delle pagine di v, porta nel nuovo
        orientamento le coordinate delle evidenziazioni/segnalibri della raccolta e
        dei risultati di ricerca: un punto (x, y) di una pagina alta h diventa (h - y, x).
        Il testo aggiunto a mano e' un'annotazione del PDF e ruota da solo con la pagina."""
        if not v.percorso_corrente:
            return
        chiave = self._chiave_percorso(v.percorso_corrente)
        self._rotazione_modificata.add(chiave)
        self._richiedi_salvataggio({v.percorso_corrente})   # la rotazione si salva nel PDF

        def ruota_rect(r, h):
            return fitz.Rect(h - r.y1, r.x0, h - r.y0, r.x1)

        def ruota_punti(pts, h):
            return [[round(h - y, 2), round(x, 2)] for x, y in pts]

        for f in self.frammenti_raccolta:
            if (not f.percorso_documento
                    or self._chiave_percorso(f.percorso_documento) != chiave
                    or not (0 <= f.pagina < len(altezze))):
                continue
            h = altezze[f.pagina]
            f.rect_pdf = ruota_rect(f.rect_pdf, h)
            f.rect_extra = [ruota_rect(r, h) for r in f.rect_extra]
            f.rect_sel = [ruota_rect(r, h) for r in f.rect_sel]
            if f.tratto:
                f.tratto = ruota_punti(f.tratto, h)
                f.tratti_extra = [ruota_punti(t, h) for t in f.tratti_extra]
            f.__dict__.pop('_geo_segn', None)

        for r in self.risultati_ricerca:
            if r['chiave'] == chiave and 0 <= r['pagina'] < len(altezze):
                h = altezze[r['pagina']]
                r['rects'] = [ruota_rect(rc, h) for rc in r['rects']]
        self._cache_ricerca.pop(chiave, None)       # parole in coordinate vecchie

        v.canvas.__dict__.pop('_cache_parole_copia', None)
        v.canvas._copia_stato = None
        v.canvas._copia_flash = None
        v.canvas._frammento_freccia = None
        v.canvas._freccia_rect = None

    # ------------------------------------------------------------------
    # Organizzazione delle pagine (spostare / eliminare)
    # ------------------------------------------------------------------
    # ------------------------------------------------------------------
    # Lettura ad alta voce
    # ------------------------------------------------------------------
    def _crea_barra_lettura(self) -> QFrame:
        self.lettura_vocale = LetturaVocale(self)
        lv = self.lettura_vocale
        lv.voce = self.settings.value("lettura_voce", "", type=str) or ""
        try:
            lv.velocita = float(self.settings.value("lettura_velocita", 1.0))
        except (TypeError, ValueError):
            lv.velocita = 1.0
        lv.stato_cambiato.connect(self._lettura_stato)
        lv.frase_cambiata.connect(self._lettura_frase)
        lv.errore.connect(self._lettura_errore)
        lv.terminata.connect(lambda: self._messaggio("🔊 Lettura terminata", 3000))
        self._lettura_frase_prec = None
        self._lettura_scroll_auto = False
        self._lettura_scroll_manuale = 0.0
        self._lettura_animazione = None

        barra = QFrame()
        barra.setObjectName("barraLettura")
        barra.setStyleSheet("#barraLettura { background: #fff4e0; border: 1px solid #f0c27a;"
                            " border-radius: 6px; }")
        h = QHBoxLayout(barra)
        h.setContentsMargins(8, 3, 8, 3)
        h.setSpacing(6)
        h.addWidget(QLabel("🔊"))
        self.btn_lettura_prec = QPushButton("⏮")
        self.btn_lettura_prec.setFixedWidth(36)
        self.btn_lettura_prec.setToolTip("Frase precedente")
        self.btn_lettura_prec.clicked.connect(lv.frase_precedente)
        h.addWidget(self.btn_lettura_prec)
        self.btn_lettura_play = QPushButton("▶ Leggi")
        self.btn_lettura_play.setFixedWidth(104)
        self.btn_lettura_play.setToolTip("Avvia, metti in pausa o riprendi la lettura (Ctrl+Maiusc+L)")
        self.btn_lettura_play.clicked.connect(self.leggi_o_pausa)
        h.addWidget(self.btn_lettura_play)
        self.btn_lettura_succ = QPushButton("⏭")
        self.btn_lettura_succ.setFixedWidth(36)
        self.btn_lettura_succ.setToolTip("Frase successiva")
        self.btn_lettura_succ.clicked.connect(lv.frase_successiva)
        h.addWidget(self.btn_lettura_succ)
        self.btn_lettura_stop = QPushButton("⏹")
        self.btn_lettura_stop.setFixedWidth(36)
        self.btn_lettura_stop.setToolTip("Ferma la lettura (Ctrl+Maiusc+K)")
        self.btn_lettura_stop.clicked.connect(lv.ferma)
        h.addWidget(self.btn_lettura_stop)
        h.addSpacing(8)
        h.addWidget(QLabel("Velocità"))
        self.cursore_lettura_velocita = QSlider(Qt.Horizontal)
        self.cursore_lettura_velocita.setRange(50, 200)
        self.cursore_lettura_velocita.setSingleStep(5)
        self.cursore_lettura_velocita.setPageStep(10)
        self.cursore_lettura_velocita.setFixedWidth(100)
        self.cursore_lettura_velocita.setValue(int(round(lv.velocita * 100)))
        self.cursore_lettura_velocita.valueChanged.connect(self._lettura_velocita_cambiata)
        h.addWidget(self.cursore_lettura_velocita)
        self.label_lettura_velocita = QLabel(f"{int(round(lv.velocita * 100))}%")
        self.label_lettura_velocita.setMinimumWidth(46)
        h.addWidget(self.label_lettura_velocita)
        self.combo_lettura_voce = QComboBox()
        self.combo_lettura_voce.setSizeAdjustPolicy(QComboBox.AdjustToMinimumContentsLengthWithIcon)
        self.combo_lettura_voce.setMinimumContentsLength(16)
        self.combo_lettura_voce.setMaximumWidth(260)
        self.combo_lettura_voce.setToolTip("Voce con cui leggere")
        self.combo_lettura_voce.activated.connect(self._lettura_voce_scelta)
        h.addWidget(self.combo_lettura_voce)
        btn_voci = QPushButton("🎙 Voci…")
        btn_voci.setToolTip("Installa Piper, scarica o importa voci italiane")
        btn_voci.clicked.connect(self.mostra_voci_lettura)
        h.addWidget(btn_voci)
        self.check_lettura_segui = QCheckBox("Segui")
        self.check_lettura_segui.setToolTip("Scorre il documento per tenere in vista la frase letta")
        self.check_lettura_segui.setChecked(self.settings.value("lettura_segui", True, type=bool))
        self.check_lettura_segui.toggled.connect(
            lambda v: self.settings.setValue("lettura_segui", v))
        h.addWidget(self.check_lettura_segui)
        self.label_lettura_stato = QLabel()
        self.label_lettura_stato.setStyleSheet("color:#7a5a20;")
        self.label_lettura_stato.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Preferred)
        self.label_lettura_stato.setMinimumWidth(60)
        h.addWidget(self.label_lettura_stato, 1)
        btn_chiudi = QPushButton("✕")
        btn_chiudi.setFixedWidth(28)
        btn_chiudi.setToolTip("Ferma la lettura e nasconde questa barra")
        btn_chiudi.clicked.connect(self.chiudi_barra_lettura)
        h.addWidget(btn_chiudi)
        # contenitore scorrevole: in una finestra stretta i controlli non si accavallano
        barra.setMinimumWidth(barra.sizeHint().width() - 40)
        contenitore = QScrollArea()
        contenitore.setWidget(barra)
        contenitore.setWidgetResizable(True)
        contenitore.setFrameShape(QFrame.NoFrame)
        contenitore.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        contenitore.setHorizontalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        contenitore.setFixedHeight(barra.sizeHint().height() + 12)
        contenitore.hide()
        self.barra_lettura = contenitore
        self._lettura_stato("fermo")
        return contenitore

    def _popola_voci_lettura(self):
        lv = self.lettura_vocale
        voci = lv.voci_disponibili()
        self.combo_lettura_voce.blockSignals(True)
        self.combo_lettura_voce.clear()
        for chiave, etichetta in voci:
            self.combo_lettura_voce.addItem(etichetta, chiave)
        if not voci:
            self.combo_lettura_voce.addItem("(nessuna voce: premi «🎙 Voci…»)", "")
        i = self.combo_lettura_voce.findData(lv.voce)
        if i < 0 and voci:
            i = 0
            lv.voce = voci[0][0]
        self.combo_lettura_voce.setCurrentIndex(max(0, i))
        self.combo_lettura_voce.blockSignals(False)

    def _lettura_voce_scelta(self, _indice: int):
        chiave = self.combo_lettura_voce.currentData() or ""
        if not chiave:
            return
        self.settings.setValue("lettura_voce", chiave)
        self.lettura_vocale.imposta_voce(chiave)

    def _lettura_velocita_cambiata(self, valore: int):
        self.label_lettura_velocita.setText(f"{valore}%")
        self.settings.setValue("lettura_velocita", valore / 100.0)
        self.lettura_vocale.imposta_velocita(valore / 100.0)

    def mostra_voci_lettura(self):
        dlg = FinestraVoci(self, self.lettura_vocale)
        dlg.exec_()
        self._popola_voci_lettura()

    def chiudi_barra_lettura(self):
        self.lettura_vocale.ferma()
        self.barra_lettura.hide()

    def _mostra_barra_lettura(self):
        if not self.barra_lettura.isVisible():
            self._popola_voci_lettura()
            self.barra_lettura.show()

    def leggi_o_pausa(self):
        """▶/⏸: se ferma avvia dalla posizione corrente (o dalla selezione),
        altrimenti mette in pausa / riprende"""
        lv = self.lettura_vocale
        if lv.stato == "fermo":
            self.avvia_lettura()
        elif lv.stato in ("lettura", "pausa"):
            lv.alterna_pausa()

    def avvia_lettura(self, v=None, pagina: Optional[int] = None, y: float = 0.0,
                      area: Optional[list] = None):
        """Legge da (pagina, y) in poi; senza indicazioni dalla selezione attiva o
        dalla parte del documento in vista. area = [(pagina, fitz.Rect)] legge solo
        quel testo."""
        self._conferma_editor_testo()
        if fitz is None:
            return
        v = v or self.visualizzatore_corrente()
        if v is None or v.documento is None:
            return
        self._mostra_barra_lettura()
        if area is None and pagina is None:
            sel = v.canvas.selezione_corrente
            if sel is not None:
                area = [(sel['pagina'], r_) for r_ in v._rects_pdf_selezione(sel)]
            else:
                pagina = v._pagina_corrente_stimata()
                scala = v.canvas.scala or 1.0
                y_vista = v.scroll.verticalScrollBar().value()
                y = max(0.0, (y_vista - v.canvas.offset_y_pagina(pagina)) / scala)
        try:
            estrattore = (EstrattoreFrasi(v.documento, area=area) if area
                          else EstrattoreFrasi(v.documento, pagina or 0, y))
        except Exception as e:
            self._lettura_errore(f"Impossibile leggere il testo del documento:\n{e}")
            return
        self._lettura_aggancia_scorrimento(v)
        self.lettura_vocale.avvia(v, estrattore)

    def leggi_da_punto(self, v, pos: QPoint):
        """Menu contestuale: «Leggi da qui»"""
        trovato = v.canvas.trova_pagina_e_punto_locale(pos)
        if trovato is None:
            return
        scala = v.canvas.scala or 1.0
        self.avvia_lettura(v, trovato[0], max(0.0, trovato[1].y() / scala - 4))

    def leggi_frammento(self, v, f):
        """Menu contestuale: legge una porzione evidenziata"""
        try:
            rects = f.rettangoli_testo() if hasattr(f, "rettangoli_testo") else f.rettangoli()
        except Exception:
            rects = []
        rects = [r for r in rects if r is not None]
        if not rects:
            return
        area = [(f.pagina, fitz.Rect(r).normalize() + (-1, -1, 1, 1)) for r in rects]
        self.avvia_lettura(v, area=area)

    def _lettura_aggancia_scorrimento(self, v):
        """Distingue lo scorrimento fatto dall'utente da quello automatico: se
        l'utente sta guardando altrove, la lettura non lo riporta indietro subito"""
        barra = v.scroll.verticalScrollBar()
        if getattr(barra, "_aggancio_lettura", False):
            return
        barra._aggancio_lettura = True

        def _mosso(*_):
            if not self._lettura_scroll_auto:
                self._lettura_scroll_manuale = time.monotonic()
        barra.valueChanged.connect(_mosso)

    def _lettura_stato(self, stato: str):
        testi = {"fermo": "▶ Leggi", "preparazione": "⏳ Carico…", "lettura": "⏸ Pausa",
                 "pausa": "▶ Riprendi"}
        self.btn_lettura_play.setText(testi.get(stato, "▶ Leggi"))
        attivo = stato != "fermo"
        self.btn_lettura_prec.setEnabled(attivo)
        self.btn_lettura_succ.setEnabled(attivo)
        self.btn_lettura_stop.setEnabled(attivo)
        if hasattr(self, "btn_leggi"):
            self.btn_leggi.setText({"lettura": "⏸ Pausa", "pausa": "▶ Riprendi",
                                    "preparazione": "⏳ Leggi"}.get(stato, "🔊 Leggi"))
        if stato == "fermo":
            self.label_lettura_stato.setText("")
        elif stato == "preparazione":
            self.label_lettura_stato.setText("Carico la voce…")
        else:
            f = self.lettura_vocale.frase_corrente()
            if f is not None:
                anteprima = f.originale if len(f.originale) <= 70 else f.originale[:67] + "…"
                self.label_lettura_stato.setText(f"pag. {f.pagina + 1} · {anteprima}")

    def _lettura_frase(self, f):
        """Evidenzia la frase che si sta leggendo e, se serve, la porta in vista"""
        lv = self.lettura_vocale
        v = lv.visualizzatore
        prec = self._lettura_frase_prec
        self._lettura_frase_prec = f
        for ff in (prec, f):
            if ff is None:
                continue
            for viz in self._visualizzatori():
                if viz.documento is not None:
                    for p in ff.parti:
                        viz.canvas.aggiorna_area_pagina(p)
        if f is None or v is None:
            return
        anteprima = f.originale if len(f.originale) <= 70 else f.originale[:67] + "…"
        self.label_lettura_stato.setText(f"pag. {f.pagina + 1} · {anteprima}")
        if self.check_lettura_segui.isChecked() and lv.stato == "lettura":
            self._lettura_segui(v, f)

    def _lettura_segui(self, v, f):
        if time.monotonic() - self._lettura_scroll_manuale < 4.0:
            return          # l'utente ha appena scorso il documento: non lo si disturba
        primo = f.primo_rettangolo()
        if primo is None or primo[1] is None:
            return
        p, r = primo
        if p >= len(v.canvas.pagine):
            return
        scala = v.canvas.scala or 1.0
        y_top = v.canvas.offset_y_pagina(p) + r.y0 * scala
        ultimo_p = max(f.parti)
        ultimi = f.parti[ultimo_p]
        y_bottom = v.canvas.offset_y_pagina(ultimo_p) + (max(x.y1 for x in ultimi) if ultimi else r.y1) * scala
        barra = v.scroll.verticalScrollBar()
        alt = v.scroll.viewport().height()
        attuale = barra.value()
        if y_top >= attuale + alt * 0.08 and y_bottom <= attuale + alt * 0.85:
            return          # gia' in vista
        meta = max(barra.minimum(), min(barra.maximum(), int(y_top - alt * 0.25)))
        if self._lettura_animazione is not None:
            self._lettura_animazione.stop()
        anim = QVariantAnimation(self)
        anim.setDuration(380)
        anim.setEasingCurve(QEasingCurve.InOutCubic)
        anim.setStartValue(float(attuale))
        anim.setEndValue(float(meta))

        def _passo(val):
            self._lettura_scroll_auto = True
            barra.setValue(int(round(val)))
            self._lettura_scroll_auto = False
        anim.valueChanged.connect(_passo)
        self._lettura_animazione = anim
        anim.start()

    def _lettura_errore(self, testo: str):
        self._mostra_barra_lettura()
        QMessageBox.warning(self, "Lettura ad alta voce", testo)

    def organizza_pagine_corrente(self):
        """Apre la finestra con le miniature delle pagine del PDF attivo, dove si
        possono riordinare trascinandole ed eliminare; il risultato si salva nel
        file stesso o in un nuovo file."""
        self._conferma_editor_testo()
        if fitz is None:
            return
        if self._split and self._split_attivo:
            self.riunisci_split()       # il documento riorganizzato si riapre in un tab
        v = self.visualizzatore_corrente()
        if v is None or v.documento is None or not v.percorso_corrente:
            return
        percorso = v.percorso_corrente
        if self._file_mancante(percorso):
            QMessageBox.warning(
                self, "File non trovato",
                f"Il PDF non si trova più nella posizione originale:\n\n{percorso}\n\n"
                "Salvalo prima con «Salva con nome…».")
            return
        # Le pagine si riorganizzano a partire dal file su disco: prima vanno
        # salvate (o scartate) le modifiche ancora in memoria
        if self._ha_modifiche(percorso):
            if not self._risolvi_modifiche_pdf(percorso, "riorganizzare le pagine",
                                               chiudendo=False):
                return
            if self._ha_modifiche(percorso):
                return
        v = self._visualizzatore_di(percorso)
        if v is None or v.documento is None:
            return
        convertito = bool(v.nome_visualizzato)      # EPUB/DOC convertito in cache
        sovrascrivibile = not convertito and os.access(percorso, os.W_OK)
        pagina = v._pagina_corrente_stimata()
        try:
            dlg = FinestraOrganizzaPagine(
                self, percorso, v.nome_visualizzato or Path(percorso).name,
                salva_cb=lambda ordine, dest: self._applica_ordine_pagine(
                    percorso, ordine, dest, pagina),
                consenti_sovrascrivi=sovrascrivibile, pagina_corrente=pagina)
        except Exception as e:
            QMessageBox.warning(self, "Organizza pagine",
                                f"Impossibile aprire il documento:\n\n{e}")
            return
        dlg.exec_()

    def _raccolta_rimappata(self, dati: bytes, mappa: dict, k_origine: str,
                            sovrascrivi: bool) -> Tuple[bytes, int]:
        """Allegato interno della raccolta con i numeri di pagina aggiornati al nuovo
        ordine; le porzioni delle pagine eliminate spariscono. Restituisce i nuovi
        dati e il numero di porzioni eliminate. Solleva ValueError se illeggibile."""
        try:
            contenuto = json.loads(dati.decode("utf-8"))
            frammenti = contenuto.get("frammenti", [])
            if not isinstance(frammenti, list):
                raise ValueError("formato non riconosciuto")
        except Exception as e:
            raise ValueError(str(e))
        # Il file viene riscritto: non si potra' piu' tornare all'originale
        # tagliando le aggiunte in coda (vedi _ripristina_pdf_originale)
        contenuto.pop("base", None)
        tenuti, uid_eliminati, eliminati = [], set(), 0
        for fr in frammenti:
            try:
                p = int(fr.get("pagina", -1))
            except (TypeError, ValueError):
                p = -1
            if p in mappa:
                fr["pagina"] = mappa[p]
                tenuti.append(fr)
            else:
                if fr.get("uid"):
                    uid_eliminati.add(fr["uid"])
                if not fr.get("senza_voce"):
                    eliminati += 1
        for fr in tenuti:
            if fr.get("cont_di") and fr["cont_di"] in uid_eliminati:
                # la voce a cui apparteneva e' stata eliminata: resta come evidenziazione
                fr.pop("cont_di", None)
                fr["senza_voce"] = True
            c = fr.get("collegamento")
            if (sovrascrivi and isinstance(c, dict) and c.get("percorso")
                    and self._chiave_percorso(c["percorso"]) == k_origine):
                p = c.get("pagina")
                c["pagina"] = mappa.get(p) if isinstance(p, int) else p
        contenuto["frammenti"] = tenuti
        return json.dumps(contenuto, ensure_ascii=False).encode("utf-8"), eliminati

    def _applica_ordine_pagine(self, origine: str, ordine: list, dest: Optional[str],
                               pagina: int = 0) -> bool:
        """Scrive il PDF `origine` con le pagine nell'ordine `ordine` (indici delle
        pagine originali; quelle assenti vengono eliminate) in `dest`, oppure sopra
        l'originale se dest e' None. Evidenziazioni, segnalibri, testo aggiunto e
        indice seguono le pagine. True se riuscito."""
        if not ordine:
            return False
        k_origine = self._chiave_percorso(origine)
        sovrascrivi = dest is None or self._chiave_percorso(dest) == k_origine
        if not sovrascrivi and self._visualizzatore_di(dest) is not None:
            QMessageBox.warning(
                self, "File già aperto",
                "Il file di destinazione è già aperto in un altro tab: chiudilo oppure "
                "scegli un altro nome.")
            return False
        destinazione = origine if sovrascrivi else dest
        mappa = {vecchia: nuova for nuova, vecchia in enumerate(ordine)}
        temporaneo = destinazione + ".tmp"
        porzioni_eliminate = 0
        try:
            d = fitz.open(origine)
        except Exception as e:
            QMessageBox.warning(self, "Organizza pagine", f"Impossibile aprire il PDF:\n\n{e}")
            return False
        try:
            if self._pdf_ha_firme(d) and QMessageBox.question(
                    self, "PDF firmato",
                    "Il PDF contiene firme digitali: riorganizzandone le pagine le firme "
                    "non saranno più valide.\n\nProcedere comunque?",
                    QMessageBox.Yes | QMessageBox.No, QMessageBox.No) != QMessageBox.Yes:
                return False
            # select() toglie gli allegati incorporati: si conservano e si rimettono,
            # con la raccolta aggiornata ai nuovi numeri di pagina
            allegati = []
            for nome in d.embfile_names():
                info = d.embfile_info(nome)
                dati = d.embfile_get(nome)
                if nome == Config.NOME_ALLEGATO_RACCOLTA:
                    try:
                        dati, porzioni_eliminate = self._raccolta_rimappata(
                            dati, mappa, k_origine, sovrascrivi)
                    except ValueError as e:
                        if QMessageBox.question(
                                self, "Raccolta non leggibile",
                                f"La raccolta salvata nel PDF non è leggibile ({e}): le sue "
                                "evidenziazioni non verranno aggiornate al nuovo ordine "
                                "delle pagine.\n\nProcedere comunque?",
                                QMessageBox.Yes | QMessageBox.No,
                                QMessageBox.No) != QMessageBox.Yes:
                            return False
                allegati.append((nome, dati, info.get("filename") or nome,
                                 info.get("description") or ""))
            cifrato = bool(getattr(d, "is_encrypted", False))
            d.select([int(i) for i in ordine])
            for nome in list(d.embfile_names()):
                d.embfile_del(nome)
            for nome, dati, nome_file, descrizione in allegati:
                d.embfile_add(nome, dati, filename=nome_file, desc=descrizione)
            opzioni = {"garbage": 3, "deflate": True}
            if cifrato:
                opzioni = {"garbage": 0, "deflate": True, "encryption": fitz.PDF_ENCRYPT_KEEP}
            d.save(temporaneo, **opzioni)
        except Exception as e:
            self._elimina_file_temporaneo(temporaneo)
            QMessageBox.critical(self, "Organizza pagine",
                                 f"Impossibile scrivere il PDF riorganizzato:\n\n{e}")
            return False
        finally:
            d.close()
        if not self._pdf_valido(temporaneo, len(ordine)):
            self._elimina_file_temporaneo(temporaneo)
            QMessageBox.critical(self, "Organizza pagine",
                                 "Il PDF riorganizzato non risulta valido: il file non è "
                                 "stato modificato.")
            return False

        # Il tab si chiude e si riapre sul file riorganizzato; le porzioni vengono
        # rilette dal PDF (dove hanno gia' i nuovi numeri di pagina)
        v = self._visualizzatore_di(origine)
        indice = self.tabs.indexOf(v) if v is not None else -1
        nuova_pagina = mappa.get(pagina)
        if nuova_pagina is None:
            successive = [mappa[p] for p in mappa if p > pagina]
            nuova_pagina = min(successive) if successive else len(ordine) - 1
        aveva_ricerca = any(r.get('chiave') == k_origine for r in self.risultati_ricerca)
        if sovrascrivi:
            self._dimentica_porzioni_di(origine)
            for insieme in (self._rotazione_modificata, self._modulo_modificato,
                            self._toc_modificato):
                insieme.discard(k_origine)
        else:
            self._dimentica_porzioni_di(dest)    # se era gia' stato aperto in questa sessione
            self._cache_ricerca.pop(self._chiave_percorso(dest), None)
        self._cache_ricerca.pop(k_origine, None)
        if indice >= 0:
            self._chiudi_tab(indice)
            if self.tabs.indexOf(v) >= 0:        # chiusura annullata
                self._elimina_file_temporaneo(temporaneo)
                return False
        try:
            os.replace(temporaneo, destinazione)
        except Exception as e:
            self._elimina_file_temporaneo(temporaneo)
            QMessageBox.critical(self, "Organizza pagine",
                                 f"Impossibile sostituire il file:\n\n{e}")
            self.apri_pdf(origine, pagina)
            return False

        if sovrascrivi:
            self._aggiorna_collegamenti_verso(k_origine, mappa)
        self.apri_pdf(destinazione, nuova_pagina)
        if 0 <= indice < self.tabs.count() - 1:
            self.tabs.tabBar().moveTab(self.tabs.count() - 1, indice)
            self.tabs.setCurrentIndex(indice)
        if aveva_ricerca and self.campo_ricerca.text().strip():
            self.cerca_nei_pdf()
        messaggio = f"📑 Pagine riorganizzate: {len(ordine)} pagine"
        if not sovrascrivi:
            messaggio += f" salvate in {Path(destinazione).name}"
        if porzioni_eliminate:
            messaggio += f" ({porzioni_eliminate} porzioni eliminate con le pagine)"
        self._messaggio(messaggio, 5000)
        return True

    def _aggiorna_collegamenti_verso(self, k_origine: str, mappa: dict):
        """I collegamenti di altri PDF (in memoria) che puntano al documento
        riorganizzato seguono le pagine; se la pagina e' stata eliminata il testo
        verra' cercato in tutto il documento."""
        da_salvare = set()
        for f in self.frammenti_raccolta:
            c = f.collegamento
            if (not c or not c.get("percorso") or not f.percorso_documento
                    or self._chiave_percorso(c["percorso"]) != k_origine
                    or self._chiave_percorso(f.percorso_documento) == k_origine):
                continue
            p = c.get("pagina")
            if isinstance(p, int):
                c["pagina"] = mappa.get(p)
                da_salvare.add(f.percorso_documento)
        if da_salvare:
            self._richiedi_salvataggio(da_salvare)

    def esporta_epub_corrente(self):
        """Esporta in EPUB il documento del tab corrente, cosi' come si trova in memoria"""
        self._conferma_editor_testo()
        v = self.visualizzatore_corrente()
        if v is None or v.documento is None or not v.percorso_corrente:
            return
        nome = v.nome_visualizzato or Path(v.percorso_corrente).name
        cartella = Path(v.percorso_originale or v.percorso_corrente).parent
        suggerito = cartella / (Path(nome).stem + ".epub")
        if nome.lower().endswith(".epub"):        # mai proporre di sovrascrivere il libro di partenza
            suggerito = cartella / (Path(nome).stem + "-esportato.epub")
        dest, _ = QFileDialog.getSaveFileName(self, "Esporta in EPUB", str(suggerito),
                                              "File EPUB (*.epub)")
        if not dest:
            return
        if not dest.lower().endswith(".epub"):
            dest += ".epub"
        omissis = {i: r for i, r in (getattr(v, "omissis", None) or {}).items() if r}
        copia = None
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            if omissis:     # il testo coperto non deve ricomparire nell'EPUB
                copia = crea_copia_con_omissis(v.documento, omissis, True)[0]
            esito = esporta_pdf_in_epub(copia or v.documento, dest, Path(nome).stem)
        except Exception as e:
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, "Esporta in EPUB", f"Impossibile creare l'EPUB:\n\n{e}")
            return
        finally:
            if copia is not None:
                copia.close()
        QApplication.restoreOverrideCursor()
        testo = (f"EPUB salvato: {Path(dest).name}\n"
                 f"Collegamenti conservati: {esito['link']}")
        if esito["persi"]:
            testo += f"\nCollegamenti senza una destinazione utilizzabile: {esito['persi']}"
        if omissis:
            testo += "\nOmissis applicati: il testo coperto non è nell'EPUB."
        if esito["senza_testo"]:
            testo += (f"\n\n{esito['senza_testo']} pagine senza testo (scansioni): nell'EPUB sono "
                      "immagini. Per avere il testo passa prima il PDF all'OCR.")
        QMessageBox.information(self, "Esporta in EPUB", testo)

    def salva_con_nome_corrente(self):
        """Salva il PDF del tab corrente (con le modifiche non ancora salvate) in un
        altro file; il tab passa al nuovo file e l'originale resta com'e' su disco."""
        self._conferma_editor_testo()
        if self._split and self._split_attivo:
            self.riunisci_split()       # il nuovo file si apre in un tab
        v = self.visualizzatore_corrente()
        if v is None or not v.percorso_corrente or v.documento is None:
            return
        origine = v.percorso_corrente
        dest, _ = QFileDialog.getSaveFileName(
            self, "Salva PDF con nome", origine, "File PDF (*.pdf)")
        if not dest:
            return
        if not dest.lower().endswith(".pdf"):
            dest += ".pdf"
        k_origine, k_dest = self._chiave_percorso(origine), self._chiave_percorso(dest)
        if k_dest == k_origine:
            # stesso file: equivale a "Salva" (se il file esiste ancora)
            if os.path.exists(origine):
                self.salva_pdf_corrente()
            else:
                QMessageBox.warning(
                    self, "File non trovato",
                    "Il PDF originale non esiste più in questa posizione: "
                    "scegli un'altra cartella o un altro nome.")
            return
        if self._visualizzatore_di(dest) is not None:
            QMessageBox.warning(
                self, "File già aperto",
                "Il file di destinazione è già aperto in un altro tab: chiudilo oppure "
                "scegli un altro nome.")
            return
        porzioni = self._scrivi_copia_con_modifiche(v, dest)
        if porzioni is None:
            return

        # Le modifiche ora stanno nel nuovo file: l'originale resta com'e' su disco
        pagina = v._pagina_corrente_stimata()
        indice = self.tabs.indexOf(v)
        self.testo_modificato = False
        self._percorsi_da_salvare.pop(k_origine, None)
        self._percorsi_da_salvare.pop(k_dest, None)
        self._percorsi_caricati.pop(k_origine, None)
        self._modulo_modificato.discard(k_origine)
        self._toc_modificato.discard(k_origine)
        self._percorsi_caricati[k_dest] = dest      # le porzioni sono gia' in memoria
        self.frammenti_raccolta = [
            f for f in self.frammenti_raccolta
            if not (f.percorso_documento
                    and self._chiave_percorso(f.percorso_documento) in (k_origine, k_dest))
        ] + porzioni
        self._chiudi_tab(indice)
        self.apri_pdf(dest, pagina)
        if self.tabs.count() - 1 != indice and 0 <= indice < self.tabs.count():
            self.tabs.tabBar().moveTab(self.tabs.count() - 1, indice)
            self.tabs.setCurrentIndex(indice)
        self.raccolta_modificata()
        self._messaggio(f"💾 Salvato come {Path(dest).name}", 4000)

    def _file_mancante(self, percorso) -> bool:
        return bool(percorso) and not os.path.exists(percorso)

    def _scrivi_copia_con_modifiche(self, v, dest):
        """Scrive in `dest` una copia del PDF aperto in `v` con le modifiche in memoria.
        Restituisce le porzioni (riferite a dest) oppure None se fallita/annullata."""
        origine = v.percorso_corrente
        k_origine = self._chiave_percorso(origine)
        testi = istantanea_testi_aggiunti(v.documento)
        porzioni = []
        for f in self.frammenti_raccolta:
            if f.percorso_documento and self._chiave_percorso(f.percorso_documento) == k_origine:
                c = copy.copy(f)
                c.percorso_documento = dest
                porzioni.append(c)

        esisteva = os.path.exists(dest)
        try:
            da_disco = (os.path.exists(origine)
                        and k_origine not in self._modulo_modificato
                        and k_origine not in self._toc_modificato)
            if da_disco:
                shutil.copyfile(origine, dest)
            else:
                # file originale assente o modifiche (moduli, indice) solo in memoria:
                # si parte dal documento aperto
                opzioni = {"garbage": 0, "deflate": True}
                if getattr(v.documento, "is_encrypted", False):
                    opzioni["encryption"] = fitz.PDF_ENCRYPT_KEEP
                with open(dest, "wb") as fh:
                    fh.write(v.documento.tobytes(**opzioni))
            self._scrivi_raccolta_nel_pdf(
                dest, porzioni_override=porzioni, testi_override=testi,
                rotazioni_override=[v.documento[i].rotation
                                    for i in range(v.documento.page_count)])
        except SalvataggioNonConsentito:
            if not esisteva:
                self._elimina_file_temporaneo(dest)
            return None
        except Exception as e:
            if not esisteva:
                self._elimina_file_temporaneo(dest)
            QMessageBox.critical(self, "Errore salvataggio",
                                 f"Impossibile salvare il PDF:\n\n{e}")
            return None
        return porzioni

    def _salva_copia_file_mancante(self, v) -> bool:
        """Il PDF non e' piu' al suo posto: propone di salvarne una copia con le
        modifiche. True se le modifiche sono state salvate."""
        origine = v.percorso_corrente
        if QMessageBox.question(
                self, "File non trovato",
                f"Il PDF non si trova più nella posizione originale:\n\n{origine}\n\n"
                "Salvare una copia con le modifiche in un altro file?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.Yes) != QMessageBox.Yes:
            return False
        dest, _ = QFileDialog.getSaveFileName(
            self, "Salva PDF con nome", origine, "File PDF (*.pdf)")
        if not dest:
            return False
        if not dest.lower().endswith(".pdf"):
            dest += ".pdf"
        k_origine, k_dest = self._chiave_percorso(origine), self._chiave_percorso(dest)
        if k_dest != k_origine and self._visualizzatore_di(dest) is not None:
            QMessageBox.warning(
                self, "File già aperto",
                "Il file di destinazione è già aperto in un altro tab: chiudilo oppure "
                "scegli un altro nome.")
            return False
        porzioni = self._scrivi_copia_con_modifiche(v, dest)
        if porzioni is None:
            return False
        self._percorsi_da_salvare.pop(k_origine, None)
        self._percorsi_da_salvare.pop(k_dest, None)
        self._modulo_modificato.discard(k_origine)
        self._toc_modificato.discard(k_origine)
        self._aggiorna_indicatori_salvataggio()
        return True

    def scarta_modifiche_corrente(self):
        v = self.visualizzatore_corrente()
        if v is None or not self._ha_modifiche(v.percorso_corrente):
            return
        risposta = QMessageBox.question(
            self, "Scarta modifiche",
            f"Scartare le modifiche non salvate a «{Path(v.percorso_corrente).name}»?\n"
            "Le evidenziazioni tornano come sono scritte nel file.",
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No
        )
        if risposta == QMessageBox.Yes:
            self._scarta_modifiche(v.percorso_corrente)
            self._messaggio("↩ Modifiche scartate")

    def _scarta_modifiche(self, percorso):
        """Butta le modifiche in memoria di un PDF aperto e rilegge le
        evidenziazioni dal file"""
        self.testo_modificato = False
        chiave = self._chiave_percorso(percorso)
        self._modulo_modificato.discard(chiave)
        self._percorsi_da_salvare.pop(chiave, None)
        self.frammenti_raccolta = [
            f for f in self.frammenti_raccolta
            if not (f.percorso_documento and self._chiave_percorso(f.percorso_documento) == chiave)
        ]
        self._percorsi_caricati.pop(chiave, None)
        v = self._visualizzatore_di(percorso)
        if v is not None:
            v.canvas.chiudi_editor_testo(False, silenzioso=True)
        if v is not None and v.documento is not None:
            try:
                nuovo = fitz.open(percorso)
                vecchio, v.documento = v.documento, nuovo
                vecchio.close()
            except Exception:
                pass
            self._ripristina_porzioni_documento(v, migra=False)
            if chiave in self._rotazione_modificata:
                # il file su disco ha la sua rotazione: si riallineano pagine e cache
                self._rotazione_modificata.discard(chiave)
                try:
                    v._rotazioni_originali = [v.documento[i].rotation
                                              for i in range(v.documento.page_count)]
                    v._rotazione_aggiunta = 0
                    v._coda_rendering = []
                    v.canvas.pagine = []
                    v._prepara_pagine_documento()
                    v.canvas.__dict__.pop('_cache_parole_copia', None)
                    self._cache_ricerca.pop(chiave, None)
                    self.btn_ruota.setText("↻ Ruota 90°")
                except Exception:
                    pass
            # le pagine gia' renderizzate mostrano ancora il testo scartato
            for pg in v.canvas.pagine:
                pg.pixmap = None
            v._assicura_pagine_visibili()
        self.raccolta_modificata()
        self._aggiorna_indicatori_salvataggio()

    def _risolvi_modifiche_pdf(self, percorso, azione: str, chiudendo: bool) -> bool:
        """Se il PDF ha modifiche non salvate chiede se salvarle o scartarle.
        True = si puo' procedere; False = l'utente ha annullato (o il
        salvataggio e' fallito e non vuole perdere le modifiche)."""
        self._conferma_editor_testo()
        if not self._ha_modifiche(percorso):
            return True
        chiave = self._chiave_percorso(percorso)
        if Config.SALVATAGGIO_AUTOMATICO:
            risposta = QMessageBox.Save
        else:
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Question)
            box.setWindowTitle("Modifiche non salvate")
            box.setText(f"Le evidenziazioni di «{Path(percorso).name}» sono state modificate "
                        f"e non sono ancora salvate nel PDF.\n\nSalvarle prima di {azione}?")
            box.setStandardButtons(QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
            box.setDefaultButton(QMessageBox.Save)
            risposta = box.exec_()
        if risposta == QMessageBox.Cancel:
            return False
        if risposta == QMessageBox.Save:
            self._riscrittura_rifiutata.discard(chiave)
            if self._file_mancante(percorso):
                v_m = self._visualizzatore_di(percorso)
                if v_m is not None and v_m.documento is not None:
                    if self._salva_copia_file_mancante(v_m):
                        return True
            elif self._salva_porzioni_modificate(solo=[chiave]):
                return True
            if not chiudendo:
                return False
            r = QMessageBox.question(
                self, "Salvataggio non riuscito",
                "Le modifiche non sono state salvate nel PDF.\n"
                "Se chiudi ora andranno perse. Chiudere comunque?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No
            )
            if r != QMessageBox.Yes:
                return False
        # Scartate (o salvataggio fallito e utente d'accordo a perderle)
        if chiudendo:
            self._dimentica_porzioni_di(percorso)
        else:
            self._scarta_modifiche(percorso)
        return True

    def _salva_porzioni_modificate(self, solo=None) -> bool:
        """Scrive le modifiche in sospeso (tutte, oppure solo le chiavi indicate).
        Restituisce False se almeno un salvataggio e' fallito: quei PDF restano
        segnati come modificati."""
        self._timer_salvataggio.stop()
        if solo is None:
            da_salvare, self._percorsi_da_salvare = self._percorsi_da_salvare, {}
        else:
            da_salvare = {k: self._percorsi_da_salvare.pop(k)
                          for k in solo if k in self._percorsi_da_salvare}
        tutto_ok = True
        mancanti = []
        for chiave, percorso in da_salvare.items():
            if chiave in self._salvataggio_bloccato:
                continue
            if not os.path.exists(percorso):
                # file spostato/rinominato/eliminato: le modifiche restano in sospeso
                tutto_ok = False
                self._percorsi_da_salvare[chiave] = percorso
                mancanti.append(percorso)
                continue
            try:
                self._scrivi_raccolta_nel_pdf(percorso)
            except SalvataggioNonConsentito:
                # gia' comunicato all'utente (una volta sola per PDF)
                tutto_ok = False
                self._percorsi_da_salvare[chiave] = percorso
            except Exception as e:
                tutto_ok = False
                self._percorsi_da_salvare[chiave] = percorso
                QMessageBox.warning(
                    self, "Raccolta non salvata nel PDF",
                    f"Non è stato possibile salvare la raccolta dentro:\n{percorso}\n\n{e}\n\n"
                    "Le porzioni restano nell'elenco finché il programma è aperto, "
                    "ma alla chiusura andranno perse."
                )
        self._aggiorna_indicatori_salvataggio()
        if mancanti:
            elenco = "\n".join(mancanti)
            QMessageBox.warning(
                self, "File non trovato",
                "Il PDF non si trova più nella posizione originale (è stato spostato, "
                f"rinominato o eliminato):\n\n{elenco}\n\n"
                "Le modifiche sono ancora in memoria e non sono state salvate: "
                "usa «Salva con nome…» per scriverle in un nuovo file.")
        return tutto_ok

    def _chiedi_riscrittura(self, percorso: str):
        """Per un PDF che non consente il salvataggio incrementale (cifrato o
        riparato in apertura) l'unico modo di tenere la raccolta DENTRO il
        PDF e' riscriverlo per intero: chiede conferma (una sola volta per
        PDF in questa sessione). Solleva SalvataggioNonConsentito se rifiutata."""
        chiave = self._chiave_percorso(percorso)
        if chiave in self._riscrittura_rifiutata:
            raise SalvataggioNonConsentito()

        risposta = QMessageBox.question(
            self, "Riscrivere il PDF?",
            "Questo PDF non consente il salvataggio incrementale (è cifrato o "
            "è stato riparato in apertura), quindi per salvare la raccolta al "
            "suo interno il file va riscritto per intero.\n\n"
            "ATTENZIONE: eventuali firme digitali del PDF potrebbero non essere "
            "più valide.\n\n"
            "Riscrivere il PDF? Se rispondi No, le porzioni restano nell'elenco "
            "solo finché il programma è aperto.",
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No
        )
        if risposta != QMessageBox.Yes:
            self._riscrittura_rifiutata.add(chiave)
            raise SalvataggioNonConsentito()

    def _salva_intero(self, percorso: str, doc):
        """Salva `doc` riscrivendo il file per intero. Scrittura sicura:
        prima un file temporaneo accanto al PDF, poi la sostituzione
        atomica dell'originale (il temporaneo sparisce). Chiude `doc` e
        restituisce il PDF riaperto. Se fallisce solleva
        SalvataggioNonConsentito e l'originale resta intatto."""
        temporaneo = percorso + ".tmp"
        try:
            opzioni = {}
            if doc.is_encrypted:
                opzioni["encryption"] = fitz.PDF_ENCRYPT_KEEP
            doc.save(temporaneo, garbage=0, deflate=True, **opzioni)
            doc.close()
            os.replace(temporaneo, percorso)
            return fitz.open(percorso)
        except Exception as e:
            self._riscrittura_rifiutata.add(self._chiave_percorso(percorso))
            if os.path.exists(temporaneo):
                try:
                    os.remove(temporaneo)
                except OSError:
                    pass
            QMessageBox.warning(
                self, "Riscrittura non riuscita",
                f"Non è stato possibile riscrivere il PDF:\n\n{e}\n\n"
                "Le porzioni restano nell'elenco finché il programma è aperto, "
                "ma alla chiusura andranno perse."
            )
            raise SalvataggioNonConsentito()

    @staticmethod
    def _salva_incrementale(doc):
        if hasattr(doc, "saveIncr"):
            doc.saveIncr()
        else:
            doc.save(doc.name, incremental=True, encryption=fitz.PDF_ENCRYPT_KEEP)

    @staticmethod
    def _pdf_valido(percorso: str, n_pagine: int) -> bool:
        """Il file si riapre senza che MuPDF debba ripararlo e ha lo stesso
        numero di pagine?"""
        try:
            d = fitz.open(percorso)
            try:
                return (not getattr(d, "is_repaired", False)) and d.page_count == n_pagine
            finally:
                d.close()
        except Exception:
            return False

    def _salva_incrementale_sicuro(self, percorso: str, doc):
        """Salvataggio incrementale a prova di file corrotto. Restituisce
        (documento_riaperto, riuscito).

        1) Un secondo salvataggio incrementale sullo stesso Document gia' aperto
           puo' scrivere una tabella xref sbagliata (e il PDF poi non si apre in
           Acrobat/Foxit): per questo, dopo ogni salvataggio, il documento viene
           CHIUSO e RIAPERTO.
        2) Il file scritto viene controllato; se non risulta valido viene
           riportato alla dimensione originale (il salvataggio incrementale
           aggiunge solo in coda, quindi il contenuto di prima e' intatto).
           In quel caso `riuscito` e' False e il documento riaperto e' quello
           originale, senza le modifiche."""
        dimensione = os.path.getsize(percorso)
        n_pagine = doc.page_count
        errore = False
        try:
            self._salva_incrementale(doc)
        except Exception:
            errore = True
        try:
            doc.close()
        except Exception:
            pass
        if errore or not self._pdf_valido(percorso, n_pagine):
            try:
                with open(percorso, "r+b") as fh:
                    fh.truncate(dimensione)
            except OSError:
                pass
            return fitz.open(percorso), False
        return fitz.open(percorso), True

    # ---- Ripristino del PDF originale quando la raccolta viene svuotata ----
    @staticmethod
    def _base_da_file(percorso: str) -> Optional[dict]:
        """Dimensione, impronta e numero di '%%EOF' del file ADESSO (prima di
        aggiungervi le evidenziazioni)"""
        try:
            with open(percorso, "rb") as fh:
                dati = fh.read()
            return {"dimensione": len(dati), "sha1": hashlib.sha1(dati).hexdigest(),
                    "eof": dati.count(b"%%EOF"), "revisioni": 1}
        except OSError:
            return None

    @staticmethod
    def _leggi_base_originale(doc) -> Optional[dict]:
        try:
            nome = Config.NOME_ALLEGATO_RACCOLTA
            if nome not in doc.embfile_names():
                return None
            dati = json.loads(doc.embfile_get(nome).decode("utf-8"))
            base = dati.get("base")
            if (isinstance(base, dict) and isinstance(base.get("sha1"), str)
                    and all(isinstance(base.get(k), int) for k in ("dimensione", "eof", "revisioni"))):
                return base
        except Exception:
            pass
        return None

    def _ripristina_pdf_originale(self, percorso: str, doc):
        """Se il PDF e' ancora esattamente 'originale + aggiunte di questo
        programma' lo riporta com'era prima del primo salvataggio, tagliando
        le aggiunte in coda (salvataggio incrementale = solo aggiunte).
        Sicuro perche' si verifica che: i primi byte coincidano con l'originale
        (impronta SHA-1), non ci siano altre revisioni oltre a quelle del
        programma (conteggio dei '%%EOF') e che il risultato sia un PDF valido.
        Restituisce (riuscito, documento): il documento puo' essere stato riaperto."""
        if not Config.RIPRISTINA_PDF_ORIGINALE:
            return False, doc
        base = self._leggi_base_originale(doc)
        if not base:
            return False, doc
        temporaneo = percorso + ".tmp"
        try:
            if os.path.getsize(percorso) <= base["dimensione"]:
                return False, doc
            with open(percorso, "rb") as fh:
                dati = fh.read()
            if dati.count(b"%%EOF") != base["eof"] + base["revisioni"]:
                return False, doc          # qualcun altro ha aggiunto revisioni
            originale = dati[:base["dimensione"]]
            if hashlib.sha1(originale).hexdigest() != base["sha1"]:
                return False, doc          # il file e' stato sostituito/riscritto
            with open(temporaneo, "wb") as fh:
                fh.write(originale)
            if not self._pdf_valido(temporaneo, doc.page_count):
                os.remove(temporaneo)
                return False, doc
        except Exception:
            try:
                if os.path.exists(temporaneo):
                    os.remove(temporaneo)
            except OSError:
                pass
            return False, doc
        try:
            doc.close()
            os.replace(temporaneo, percorso)
            return True, fitz.open(percorso)
        except Exception:
            try:
                if os.path.exists(temporaneo):
                    os.remove(temporaneo)
            except OSError:
                pass
            return False, fitz.open(percorso)

    @staticmethod
    def _pdf_ha_firme(doc) -> bool:
        try:
            if not doc.is_form_pdf:
                return False
            for pagina in doc:
                for w in (pagina.widgets() or []):
                    if w.field_type == fitz.PDF_WIDGET_TYPE_SIGNATURE:
                        return True
        except Exception:
            return True        # nel dubbio non si tocca
        return False

    def _compatta_pdf(self, percorso: str, doc):
        """Riscrive il PDF senza gli oggetti rimasti inutilizzati dalle
        revisioni precedenti. Nessuna perdita di qualita': le immagini e i
        font non vengono ricompressi ne' modificati. Si sostituisce il file
        solo se il risultato e' valido e piu' piccolo. Restituisce il
        documento (riaperto se il file e' stato sostituito)."""
        if not Config.COMPATTA_PDF_ALLA_RIMOZIONE:
            return doc
        temporaneo = percorso + ".tmp"
        try:
            if doc.is_encrypted or self._pdf_ha_firme(doc):
                return doc
            doc.save(temporaneo, garbage=4, deflate=True)
            if (os.path.getsize(temporaneo) >= os.path.getsize(percorso)
                    or not self._pdf_valido(temporaneo, doc.page_count)):
                os.remove(temporaneo)
                return doc
            doc.close()
            os.replace(temporaneo, percorso)
            return fitz.open(percorso)
        except Exception:
            try:
                if os.path.exists(temporaneo):
                    os.remove(temporaneo)
            except OSError:
                pass
            if getattr(doc, "is_closed", False):
                return fitz.open(percorso)
            return doc

    def _scrivi_raccolta_nel_pdf(self, percorso: str, porzioni_override=None,
                                 rotazioni_override=None,
                                 testi_override=None):
        chiave = self._chiave_percorso(percorso)
        if porzioni_override is not None:
            porzioni = list(porzioni_override)
        else:
            porzioni = [
                f for f in self.frammenti_raccolta
                if f.percorso_documento and self._chiave_percorso(f.percorso_documento) == chiave
            ]
        nome = Config.NOME_ALLEGATO_RACCOLTA

        def applica_modifiche(d, scrivi_base=True):
            """Allegato interno + annotazioni standard. False = nulla da scrivere"""
            presente = nome in d.embfile_names()
            annot_presenti = documento_ha_annotazioni_app(d)
            segn_presenti = documento_ha_segnalibri_app(d)
            if not porzioni and not presente and not annot_presenti and not segn_presenti:
                return False
            if porzioni:
                # Dati per poter riportare il PDF com'era (vedi _ripristina_pdf_originale)
                base = None
                if scrivi_base and Config.RIPRISTINA_PDF_ORIGINALE:
                    if presente:
                        base = self._leggi_base_originale(d)
                        if base:
                            base = dict(base, revisioni=base["revisioni"] + 1)
                    elif not annot_presenti and not segn_presenti:
                        base = self._base_da_file(percorso)
                dati_json = {"versione": 1,
                             "frammenti": [self._frammento_a_dict(f) for f in porzioni]}
                if base:
                    dati_json["base"] = base
                payload = json.dumps(dati_json, ensure_ascii=False).encode("utf-8")
                if presente:
                    # elimina + ricrea: piu' affidabile di embfile_upd, che
                    # in alcune versioni di PyMuPDF non accetta i bytes
                    d.embfile_del(nome)
                d.embfile_add(
                    nome, payload, filename=nome,
                    desc="Porzioni raccolte con PDF Study Desk",
                )
            elif presente:
                d.embfile_del(nome)
            # Annotazioni standard (visibili anche in Acrobat, Foxit, ...)
            if Config.SCRIVI_ANNOTAZIONI_PDF or annot_presenti:
                sincronizza_annotazioni_pdf(
                    d, porzioni if Config.SCRIVI_ANNOTAZIONI_PDF else []
                )
            # Segnalibri (navigabili da Foxit, Acrobat, ...)
            if Config.SCRIVI_SEGNALIBRI_PDF or segn_presenti:
                sincronizza_segnalibri_pdf(
                    d, porzioni if Config.SCRIVI_SEGNALIBRI_PDF else []
                )
            return True

        # Se il PDF e' aperto in un tab si lavora su quel documento, altrimenti lo si apre
        v = self._visualizzatore_di(percorso)
        usa_aperto = v is not None and v.documento is not None
        doc = v.documento if usa_aperto else fitz.open(percorso)

        def aggiorna_riferimento(nuovo):
            nonlocal doc
            if usa_aperto:
                v.documento = nuovo
            doc = nuovo

        try:
            rotazione_diversa = False
            if rotazioni_override is not None and len(rotazioni_override) == doc.page_count:
                # copia salvata con nome: ha la rotazione del file di partenza, non quella
                # attuale. Va impostata prima di rimettere il testo (coordinate ruotate)
                for i, r in enumerate(rotazioni_override):
                    if doc[i].rotation != r:
                        doc[i].set_rotation(r)
                        rotazione_diversa = True
            if testi_override is not None:
                ripristina_testi_aggiunti(doc, testi_override)
            testi = istantanea_testi_aggiunti(doc)
            if (not porzioni and not testi and chiave not in getattr(self, "_toc_modificato", ())
                    and chiave not in self._rotazione_modificata and not rotazione_diversa
                    and chiave not in self._modulo_modificato):
                # Raccolta svuotata: se possibile il PDF torna esattamente com'era
                # (non se ci sono testi aggiunti a mano: andrebbero persi)
                ripristinato, nuovo = self._ripristina_pdf_originale(percorso, doc)
                aggiorna_riferimento(nuovo)
                if ripristinato:
                    return

            scritto = applica_modifiche(doc)
            if not scritto and not doc.is_dirty:
                return  # niente da scrivere: il file non viene toccato

            if doc.can_save_incrementally():
                nuovo, riuscito = self._salva_incrementale_sicuro(percorso, doc)
                aggiorna_riferimento(nuovo)
                if riuscito:
                    if not porzioni:
                        aggiorna_riferimento(self._compatta_pdf(percorso, doc))
                    return
                # Salvataggio incrementale non valido (file ripristinato): si
                # rifanno le modifiche sul file originale e lo si riscrive per intero
                # (il file riscritto non e' piu' quello di partenza: niente "base")
                applica_modifiche(doc, scrivi_base=False)
                ripristina_testi_aggiunti(doc, testi)

            self._chiedi_riscrittura(percorso)
            try:
                nuovo = self._salva_intero(percorso, doc)
            except SalvataggioNonConsentito:
                # il documento puo' essere stato chiuso a meta': riaprilo
                if getattr(doc, "is_closed", False):
                    aggiorna_riferimento(fitz.open(percorso))
                raise
            aggiorna_riferimento(nuovo)
        finally:
            if not usa_aperto:
                doc.close()

    # ------------------------------------------------------------------
    # Pannello elenco della raccolta
    # ------------------------------------------------------------------
    def _membri_voce(self, f: Frammento) -> list:
        """Porzioni di continuazione (pagine successive) della voce"""
        if not f.uid:
            return []
        return [x for x in self.frammenti_raccolta if x.cont_di == f.uid]

    def _testo_voce(self, f: Frammento) -> str:
        """Testo dell'intera voce, comprese le parti su altre pagine"""
        membri = self._membri_voce(f)
        if not membri:
            return f.testo
        parti = sorted([f] + membri, key=lambda x: x.pagina)
        return "\n".join(x.testo for x in parti if x.testo)

    def _html_voce(self, f: Frammento) -> str:
        membri = self._membri_voce(f)
        if not membri:
            return f.html
        parti = sorted([f] + membri, key=lambda x: x.pagina)
        return "".join(x.html for x in parti if x.html)

    def _parti_voce_raccolta(self, numero: int, f: Frammento,
                             con_nome: bool = True) -> Tuple[str, str]:
        """(testata, anteprima): la testata e' il rigo con numero e pagina,
        l'anteprima il testo mostrato nella voce (evidenziato)"""
        testo_base = f.segn_titolo if (f.segnalibro and f.segn_titolo) else self._testo_voce(f)
        if testo_base:
            # Spazi e a-capo uniformati; troncato solo se l'interruttore e' disattivo
            anteprima = " ".join(testo_base.split())
            if (not self.raccolta_testo_intero
                    and len(anteprima) > Config.ANTEPRIMA_MAX_CARATTERI):
                anteprima = anteprima[:Config.ANTEPRIMA_MAX_CARATTERI].rstrip() + "…"
        elif f.tratto:
            anteprima = "🖍 [evidenziazione su immagine]"
        else:
            anteprima = "🖼️ [immagine]"
        nome = Path(f.percorso_documento).name if f.percorso_documento else ""
        testata = f"{numero}. Pag. {f.pagina + 1}" + (f" — {nome}" if nome and con_nome else "")
        return testata, anteprima

    def _imposta_testo_intero(self, attivo: bool):
        """Interruttore accanto a «Raccolta»: testo delle voci intero o abbreviato"""
        self.raccolta_testo_intero = bool(attivo)
        self.settings.setValue("raccolta_testo_intero", "true" if attivo else "false")
        self._aggiorna_lista_raccolta()

    def _testo_voce_raccolta(self, numero: int, f: Frammento) -> str:
        testata, anteprima = self._parti_voce_raccolta(numero, f)
        return f"{testata}\n{anteprima}"

    def _frammento_selezionato(self) -> Optional[Frammento]:
        items = self.lista_raccolta.selectedItems()
        if not items:
            return None
        indice = items[0].data(Qt.UserRole)
        if indice is None or not (0 <= indice < len(self.frammenti_raccolta)):
            return None
        return self.frammenti_raccolta[indice]

    def _aggiorna_lista_raccolta(self):
        """Ricostruisce l'elenco dalla raccolta, mantenendo (se ancora
        presente) la voce selezionata, e mostra/nasconde il pannello."""
        precedente = self._frammento_selezionato()

        # Gerarchia: un'intestazione per ogni file di provenienza e, sotto, le sue voci.
        # L'ordine (gruppi e voci) e' lo stesso usato per copia ed esportazione in PDF
        if self.raccolta_gerarchica:
            gruppi = self._gruppi_raccolta()
        else:
            gruppi = [(None, None, [f for f in self.frammenti_raccolta
                                    if f.percorso_documento and not f.senza_voce])]
        indici = {id(f): i for i, f in enumerate(self.frammenti_raccolta)}

        self.lista_raccolta.blockSignals(True)
        self.lista_raccolta.clear()
        numero = 0
        for chiave, percorso, voci in gruppi:
            if self.raccolta_gerarchica:
                nome_file = Path(percorso).name if percorso else "(senza file)"
                intestazione = QListWidgetItem("📄 " + nome_file)
                intestazione.setData(RUOLO_GRUPPO, chiave)
                intestazione.setData(RUOLO_TESTATA, nome_file)
                intestazione.setData(RUOLO_CONTEGGIO, len(voci))
                intestazione.setToolTip(percorso or "")
                self.lista_raccolta.addItem(intestazione)
            for f in voci:
                numero += 1
                testata, anteprima = self._parti_voce_raccolta(numero, f, con_nome=not self.raccolta_gerarchica)
                item = QListWidgetItem(f"{testata}\n{anteprima}")
                item.setData(Qt.UserRole, indici[id(f)])
                if self.raccolta_gerarchica:
                    item.setData(RUOLO_LIVELLO, 1)
                item.setData(RUOLO_TESTATA, testata)
                item.setData(RUOLO_ANTEPRIMA, anteprima)
                item.setData(RUOLO_COLORE, f.colore)
                testo_tip = self._testo_voce(f)
                tooltip = testo_tip[:500] if testo_tip else "Porzione senza testo (immagine)"
                if f.percorso_documento:
                    tooltip += f"\n\n{f.percorso_documento}"
                item.setToolTip(tooltip)
                self.lista_raccolta.addItem(item)
                if f is precedente:
                    self.lista_raccolta.setCurrentItem(item)
        self.lista_raccolta.blockSignals(False)

        n = numero
        self.label_raccolta.setText(f"📚 Raccolta ({n})")
        n_segn = self._ricostruisci_lista_segnalibri()
        self.pannello_raccolta.setTabText(0, f"📚 Raccolta ({n})")
        self._aggiorna_indice_pdf(n, n_segn)

        self._selezione_lista_cambiata()

    # ------------------------------------------------------------------
    # Indice nativo del PDF (segnalibri/outline gia' presenti nel file)
    # ------------------------------------------------------------------
    @staticmethod
    def _voci_indice_nativo(doc) -> list:
        """Voci [livello, titolo, pagina(1-based), dettagli] dell'indice del PDF,
        escluse quelle create dall'app stessa (gruppi dei segnalibri/raccolta)."""
        try:
            toc = doc.get_toc(simple=False)
        except Exception:
            return []
        propri = (Config.TITOLO_SEGNALIBRI_RACCOLTA, Config.TITOLO_SEGNALIBRI_UTENTE)
        voci, saltando = [], False
        for i, v in enumerate(toc):
            livello, titolo = v[0], str(v[1] or "")
            if livello == 1:
                saltando = titolo in propri
            if saltando:
                continue
            det = dict(v[3]) if len(v) > 3 and isinstance(v[3], dict) else {}
            det["idx"] = i                      # posizione nell'indice completo del PDF
            voci.append([v[0], v[1], v[2], det])
        return voci

    def _aggiorna_indice_pdf(self, n: Optional[int] = None, n_segn: Optional[int] = None):
        """Ricostruisce l'elenco Segnalibri (propri + nativi del PDF corrente) e
        mostra/nasconde il pannello di sinistra."""
        if n is None:
            n = self.label_raccolta_conteggio()
        if n_segn is None:
            n_segn = self._ricostruisci_lista_segnalibri()
        nativi = self._n_nativi
        totale = n_segn + nativi
        self.pannello_raccolta.setTabText(0, f"📚 Raccolta ({n})")
        self.pannello_raccolta.setTabText(1, f"🔖 Segnalibri ({totale})")
        if n == 0 and totale:
            self.pannello_raccolta.setCurrentIndex(1)
        elif not totale and self.pannello_raccolta.currentIndex() == 1:
            self.pannello_raccolta.setCurrentIndex(0)

        # Quando compaiono le prime voci, inserisce il pannello ma lo lascia
        # compresso: resta visibile la maniglia con i tre puntini verticali,
        # che permette di aprirlo manualmente. Se era gia' aperto, non lo
        # comprime durante gli aggiornamenti della raccolta.
        mostra = bool(n or totale) and not self._schermo_intero
        if mostra and not self._pannello_inserito:
            self.splitter.insertWidget(0, self.pannello_raccolta)
            self.pannello_raccolta.show()
            self._pannello_inserito = True
            self._imposta_dimensioni_splitter()
            self.splitter.commuta(self.pannello_raccolta)
        elif not mostra and self._pannello_inserito:
            self.pannello_raccolta.hide()
            self.pannello_raccolta.setParent(None)
            self._pannello_inserito = False

    def label_raccolta_conteggio(self) -> int:
        return sum(1 for i in range(self.lista_raccolta.count())
                   if self.lista_raccolta.item(i).data(Qt.UserRole) is not None)

    @staticmethod
    def _qcolor_voce_indice(det: dict) -> Optional[QColor]:
        """Colore della voce nel PDF SOLO se e' uno dei colori dei segnalibri dell'app
        (cioe' scelto da qui); qualunque altro colore (nero, blu dell'autore del PDF...)
        e' trattato come 'nessuno' e la voce appare col colore predefinito (rosso)"""
        c = det.get("color")
        if not c or len(c) < 3:
            return None
        q = QColor(int(round(c[0] * 255)), int(round(c[1] * 255)), int(round(c[2] * 255)))
        for d in Config.COLORI_SEGNALIBRO.values():
            r = d["colore"]
            if abs(r.red() - q.red()) < 3 and abs(r.green() - q.green()) < 3 and abs(r.blue() - q.blue()) < 3:
                return q
        return None

    def _voce_indice_selezionata(self):
        """Voce selezionata se e' un segnalibro nativo del PDF, altrimenti None"""
        items = self.lista_segnalibri.selectedItems()
        if items and items[0].data(RUOLO_NATIVO):
            return items[0]
        return None

    def _vai_a_voce_indice(self, item):
        v = self.visualizzatore_corrente()
        dati = item.data(RUOLO_NATIVO) if item is not None else None
        if v is None or v.documento is None or not dati:
            return
        pagina, det = dati["pagina"], dati["det"]
        link = {"page": (pagina - 1) if isinstance(pagina, int) else -1, "to": dati["to"]}
        for k in ("nameddest", "name", "uri"):
            if det.get(k):
                link[k] = det[k]
        if not v._vai_a_destinazione(link):
            v.mostra_messaggio_temporaneo("Destinazione del segnalibro non trovata")
            return
        # freccia a scomparsa nel margine, all'altezza del testo del segnalibro
        if isinstance(pagina, int) and 0 < pagina <= len(v.canvas.pagine):
            rect = self._rettangolo_testo_voce(v.documento, pagina - 1, dati["to"],
                                               dati["titolo"])
            v.canvas.mostra_freccia_rect(pagina - 1, rect)
            v.canvas.update()

    @staticmethod
    def _rettangolo_testo_voce(doc, indice: int, punto, titolo: str):
        """Rettangolo (punti PDF) del testo a cui punta il segnalibro: la riga col
        titolo piu' vicina alla destinazione; se non si trova, una fascia alla
        quota indicata."""
        y = float(punto.y) if punto is not None and punto.y == punto.y else 0.0
        x = float(punto.x) if punto is not None and punto.x == punto.x else 0.0
        try:
            pagina = doc[indice]
            y = min(max(y, 0.0), float(pagina.rect.height))
            testo = " ".join(str(titolo or "").split())
            candidati = []
            for chiave in (testo[:60], testo[:25]):
                if len(chiave) >= 3:
                    candidati = pagina.search_for(chiave)
                    if candidati:
                        break
            if candidati:
                # preferisce le righe a o sotto la destinazione (tolleranza 40 pt sopra)
                migliore = min(candidati, key=lambda r: (abs(r.y0 - y) if r.y0 >= y - 40 else
                                                         1000 + abs(r.y0 - y)))
                if abs(migliore.y0 - y) <= 150:
                    return fitz.Rect(migliore)
        except Exception:
            pass
        return fitz.Rect(max(0.0, x), y, max(0.0, x) + 100, y + 14)

    def _applica_modifica_indice(self, item, **modifiche):
        v = self.visualizzatore_corrente()
        dati = item.data(RUOLO_NATIVO)
        if v is None or v.documento is None or not dati:
            return False
        if not modifica_voce_indice(v.documento, dati["idx"], dati["titolo"], **modifiche):
            QMessageBox.warning(self, "Segnalibro non modificato",
                                "Non è stato possibile modificare questo segnalibro del PDF.")
            return False
        self._toc_modificato.add(self._chiave_percorso(v.percorso_corrente))
        self._richiedi_salvataggio({v.percorso_corrente})
        self._aggiorna_indice_pdf()
        return True

    def modifica_testo_voce_indice(self, item):
        if item is None:
            return
        self._avvia_modifica_inline(item)

    def _avvia_modifica_inline(self, item):
        """Modifica del testo direttamente dentro la voce dell'elenco (nessuna finestra)"""
        if item is None:
            return
        self.pannello_raccolta.setCurrentIndex(1)
        self.lista_segnalibri.setCurrentItem(item)
        self.lista_segnalibri.scrollToItem(item)
        self.lista_segnalibri.editItem(item)

    def _conferma_testo_segnalibro(self, riga: int, testo: str):
        """Il testo scritto dentro la voce e' stato confermato"""
        item = self.lista_segnalibri.item(riga)
        if item is None:
            return
        testo = " ".join(testo.split()) if item.data(RUOLO_NATIVO) else testo.strip()
        dati = item.data(RUOLO_NATIVO)
        if dati:
            if not testo or testo == dati["titolo"]:
                return
            if self._applica_modifica_indice(item, titolo=testo):
                self._messaggio("✏️ Testo del segnalibro modificato")
            return
        i = item.data(Qt.UserRole)
        if i is None or not (0 <= i < len(self.frammenti_raccolta)):
            return
        f = self.frammenti_raccolta[i]
        originale = " ".join((f.testo or "").split())
        nuovo = testo if testo and testo != originale else None
        if nuovo == f.segn_titolo:
            return
        f.segn_titolo = nuovo
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio("✏️ Testo del segnalibro modificato")

    def cambia_colore_voce_indice(self, item, chiave):
        """chiave: una di Config.COLORI_SEGNALIBRO oppure None (= colore originale/nessuno)"""
        if item is None:
            return
        if chiave is None:
            colore = None
        else:
            c = Config.COLORI_SEGNALIBRO[chiave]["colore"]
            colore = (round(c.redF(), 4), round(c.greenF(), 4), round(c.blueF(), 4))
        if self._applica_modifica_indice(item, colore=colore):
            self._messaggio("🎨 Colore del segnalibro modificato")

    def elimina_voce_indice(self, item):
        if item is None:
            return
        v = self.visualizzatore_corrente()
        dati = item.data(RUOLO_NATIVO)
        if v is None or v.documento is None or not dati:
            return
        if not elimina_voce_indice_pdf(v.documento, dati["idx"], dati["titolo"]):
            QMessageBox.warning(self, "Segnalibro non eliminato",
                                "Non è stato possibile eliminare questo segnalibro del PDF.")
            return
        self._toc_modificato.add(self._chiave_percorso(v.percorso_corrente))
        self._richiedi_salvataggio({v.percorso_corrente})
        self._aggiorna_indice_pdf()
        self._messaggio("🔖 Segnalibro eliminato")

    def sposta_voce_indice(self, item):
        """Il segnalibro nativo punta alla pagina/posizione che si sta guardando"""
        v = self.visualizzatore_corrente()
        if item is None or v is None or not v.canvas.pagine:
            return
        pagina = v._pagina_corrente_stimata()
        y_px = v.scroll.verticalScrollBar().value() - v.canvas.offset_y_pagina(pagina)
        y_pt = max(0.0, y_px / max(v.canvas.scala, 0.01))
        if self._applica_modifica_indice(item, destinazione=(pagina, (0.0, y_pt))):
            self._messaggio(f"📍 Segnalibro spostato a pag. {pagina + 1}")

    def _sposta_segnalibro_selezionato(self):
        self.sposta_voce_indice(self._voce_indice_selezionata())

    def _modifica_testo_selezione(self):
        item = self._voce_indice_selezionata()
        if item is not None:
            self.modifica_testo_voce_indice(item)
        else:
            self.modifica_testo_segnalibro(self._segnalibro_selezionato())

    def _chiavi_colore_voce(self, item) -> Optional[str]:
        """Chiave del colore predefinito piu' vicino a quello della voce (per la spunta)"""
        c = self._qcolor_voce_indice(item.data(RUOLO_NATIVO)["det"])
        if c is None:
            return None
        for k, d in Config.COLORI_SEGNALIBRO.items():
            q = d["colore"]
            if abs(q.red() - c.red()) < 3 and abs(q.green() - c.green()) < 3 and abs(q.blue() - c.blue()) < 3:
                return k
        return "?"

    def _riempi_menu_colore_indice(self, menu, item):
        corrente = self._chiavi_colore_voce(item)
        # nessun colore nel PDF = si vede col colore predefinito dei segnalibri
        corrente = corrente or Config.COLORE_SEGNALIBRO_PREDEFINITO
        for chiave, dati in Config.COLORI_SEGNALIBRO.items():
            pm = QPixmap(14, 14)
            pm.fill(dati["colore"])
            a = menu.addAction(QIcon(pm), dati["nome"])
            a.setCheckable(True)
            a.setChecked(chiave == corrente)
            a.triggered.connect(lambda _=False, k=chiave, it=item: self.cambia_colore_voce_indice(it, k))

    def _chiave_gruppo(self, f: Frammento) -> str:
        return self._chiave_percorso(f.percorso_documento) if f.percorso_documento else ""

    def _gruppi_raccolta(self) -> list:
        """[(chiave, percorso, [voci])] nell'ordine di visualizzazione: i file nell'ordine
        di prima comparsa nella raccolta, le voci di ciascun file nel loro ordine"""
        ordine, mappa = [], {}
        for f in self.frammenti_raccolta:
            if f.senza_voce:
                continue
            k = self._chiave_gruppo(f)
            if k not in mappa:
                mappa[k] = (f.percorso_documento, [])
                ordine.append(k)
            mappa[k][1].append(f)
        return [(k, mappa[k][0], mappa[k][1]) for k in ordine]

    def _seleziona_frammento(self, f):
        if f is None:
            return
        for r in range(self.lista_raccolta.count()):
            it = self.lista_raccolta.item(r)
            i = it.data(Qt.UserRole)
            if i is not None and 0 <= i < len(self.frammenti_raccolta) and self.frammenti_raccolta[i] is f:
                self.lista_raccolta.setCurrentItem(it)
                return

    def inserisci_voce_raccolta(self, nuovo: Frammento):
        """Aggiunge una nuova voce alla raccolta. Se il suo testo sta prima (nel documento)
        di quello di altre voci dello stesso PDF, la mette prima della prima di esse;
        altrimenti in fondo."""
        def posizione(f):
            return (f.pagina, f.rect_pdf.y0, f.rect_pdf.x0)
        chiave = (self._chiave_percorso(nuovo.percorso_documento)
                  if nuovo.percorso_documento else None)
        p_nuovo = posizione(nuovo)
        indice = None
        for i, f in enumerate(self.frammenti_raccolta):
            if f.senza_voce or not f.percorso_documento:
                continue
            if self._chiave_percorso(f.percorso_documento) != chiave:
                continue
            if posizione(f) > p_nuovo:
                indice = i
                break
        if indice is None:
            self.frammenti_raccolta.append(nuovo)
        else:
            self.frammenti_raccolta.insert(indice, nuovo)
        self.ultima_voce_aggiunta = nuovo

    CAMPI_PARTE_VOCE = ("pagina", "rect_pdf", "rect_extra", "tratto", "tratti_extra", "rect_sel",
                        "col_rect", "col_tratti", "col_sel", "html", "testo", "spessore",
                        "parentesi", "colore")

    @staticmethod
    def _posizione_voce(f) -> tuple:
        return (f.pagina, f.rect_pdf.y0, f.rect_pdf.x0)

    def riposiziona_voce(self, f: Frammento):
        """Rimette la voce al suo posto nell'ordine del documento (dopo che il suo testo
        e' cambiato, es. e' stato aggiunto testo che sta prima del suo)"""
        self.frammenti_raccolta = [x for x in self.frammenti_raccolta if x is not f]
        self.inserisci_voce_raccolta(f)

    def ultima_voce_valida(self, voci: list):
        """L'ultima voce aggiunta (non per forza l'ultima dell'elenco)"""
        u = getattr(self, "ultima_voce_aggiunta", None)
        if u is not None and any(x is u for x in voci):
            return u
        return voci[-1]

    def scorri_a_ultima_voce_raccolta(self):
        """Porta in vista l'ultima voce aggiunta"""
        voci = [f for f in self.frammenti_raccolta if not f.senza_voce]
        if not voci:
            return
        voci = voci[:-1] + [self.ultima_voce_valida(voci)]
        for r in range(self.lista_raccolta.count()):
            it = self.lista_raccolta.item(r)
            i = it.data(Qt.UserRole)
            if i is not None and 0 <= i < len(self.frammenti_raccolta) \
                    and self.frammenti_raccolta[i] is voci[-1]:
                self.lista_raccolta.scrollToItem(it)
                return

    # ------------------------------------------------------------------
    # Segnalibri
    # ------------------------------------------------------------------
    def imposta_segnalibro(self, f: Frammento, attivo: bool):
        """Trasforma una evidenziazione in segnalibro (attivo=True) o viceversa.
        Un segnalibro non ha colore, sta nella scheda "Segnalibri" e non fa parte degli snippet."""
        if f is None or not any(x is f for x in self.frammenti_raccolta):
            return
        if attivo and f.senza_voce and not f.segnalibro:
            return                       # es. segni verticali a margine: non sono snippet
        f.segnalibro = bool(attivo)
        f.senza_voce = bool(attivo)
        f.__dict__.pop('_geo_segn', None)
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio("🔖 Segnalibro aggiunto" if attivo else "🖍 Tornata evidenziazione")

    def elimina_segnalibro(self, f: Frammento):
        if f is None or not any(x is f for x in self.frammenti_raccolta):
            return
        self.frammenti_raccolta = [x for x in self.frammenti_raccolta if x is not f]
        self._richiedi_salvataggio({f.percorso_documento})
        self.lista_segnalibri.blockSignals(True)
        self.lista_segnalibri.clearSelection()
        self.lista_segnalibri.setCurrentItem(None)
        self.lista_segnalibri.blockSignals(False)
        self.raccolta_modificata()
        self._messaggio("🔖 Segnalibro eliminato")

    def _segnalibro_selezionato(self) -> Optional[Frammento]:
        items = self.lista_segnalibri.selectedItems()
        if not items:
            return None
        i = items[0].data(Qt.UserRole)
        if i is None or not (0 <= i < len(self.frammenti_raccolta)):
            return None
        return self.frammenti_raccolta[i]

    @staticmethod
    def _colore_segnalibro(f: Frammento) -> QColor:
        return Config.COLORI_SEGNALIBRO.get(
            f.segn_colore or Config.COLORE_SEGNALIBRO_PREDEFINITO,
            Config.COLORI_SEGNALIBRO[Config.COLORE_SEGNALIBRO_PREDEFINITO])["colore"]

    def _aggiorna_pulsanti_segnalibri(self):
        c = self._segnalibro_selezionato() is not None
        nativo = self._voce_indice_selezionata() is not None
        self.btn_elimina_segnalibro.setEnabled(c or nativo)
        self.btn_modifica_segnalibro.setEnabled(c or nativo)
        self.btn_colore_segnalibro.setEnabled(c or nativo)
        self.btn_sposta_segnalibro.setEnabled(nativo)

    def _popola_menu_colore_segnalibro(self):
        f = self._segnalibro_selezionato()
        self.menu_colore_segnalibro.clear()
        nativo = self._voce_indice_selezionata()
        if f is None and nativo is not None:
            self._riempi_menu_colore_indice(self.menu_colore_segnalibro, nativo)
            return
        if f is None:
            return
        corrente = f.segn_colore or Config.COLORE_SEGNALIBRO_PREDEFINITO
        for chiave, dati in Config.COLORI_SEGNALIBRO.items():
            pm = QPixmap(14, 14)
            pm.fill(dati["colore"])
            a = self.menu_colore_segnalibro.addAction(QIcon(pm), dati["nome"])
            a.setCheckable(True)
            a.setChecked(chiave == corrente)
            a.triggered.connect(lambda _=False, k=chiave, fr=f: self.cambia_colore_segnalibro(fr, k))

    def modifica_testo_segnalibro(self, f: Frammento):
        """Cambia il testo mostrato per QUESTO segnalibro (vuoto = testo evidenziato)"""
        if f is None or not f.segnalibro:
            return
        indice = next((i for i, x in enumerate(self.frammenti_raccolta) if x is f), None)
        for r in range(self.lista_segnalibri.count()):
            it = self.lista_segnalibri.item(r)
            if indice is not None and it.data(Qt.UserRole) == indice and not it.data(RUOLO_NATIVO):
                self._avvia_modifica_inline(it)   # si scrive dentro la voce (vuoto = testo evidenziato)
                return

    def cambia_colore_segnalibro(self, f: Frammento, chiave: str):
        """Cambia il colore di QUESTO segnalibro, senza toccare gli altri"""
        if f is None or not f.segnalibro or chiave not in Config.COLORI_SEGNALIBRO:
            return
        nuovo = None if chiave == Config.COLORE_SEGNALIBRO_PREDEFINITO else chiave
        if nuovo == f.segn_colore:
            return
        f.segn_colore = nuovo
        self._richiedi_salvataggio({f.percorso_documento})
        self.raccolta_modificata()
        self._messaggio(f"🎨 Segnalibro {Config.COLORI_SEGNALIBRO[chiave]['nome'].lower()}")

    def elimina_segnalibro_selezionato(self):
        nativo = self._voce_indice_selezionata()
        if nativo is not None:
            self.elimina_voce_indice(nativo)
        else:
            self.elimina_segnalibro(self._segnalibro_selezionato())

    def _segnalibri_ordinati(self) -> list:
        """Segnalibri del solo PDF del tab corrente, nell'ordine di posizione nel documento"""
        v = self.visualizzatore_corrente()
        if v is None or not v.percorso_corrente:
            return []
        chiave = self._chiave_percorso(v.percorso_corrente)
        segn = [f for f in self.frammenti_raccolta
                if f.segnalibro and f.percorso_documento
                and self._chiave_gruppo(f) == chiave]
        segn.sort(key=lambda f: (f.pagina, f.rect_pdf.y0, f.rect_pdf.x0))
        return segn

    def _ricostruisci_lista_segnalibri(self) -> int:
        """Elenco Segnalibri: quelli creati dall'app e quelli gia' presenti nel
        PDF (indice nativo), con la stessa veste, in ordine di posizione.
        Restituisce il numero dei soli segnalibri dell'app."""
        selezionato = self.lista_segnalibri.selectedItems()
        prec_app = self._segnalibro_selezionato()
        prec_nat = (selezionato[0].data(RUOLO_NATIVO)["idx"]
                    if selezionato and selezionato[0].data(RUOLO_NATIVO) else None)
        indici = {id(f): i for i, f in enumerate(self.frammenti_raccolta)}
        segn = self._segnalibri_ordinati()
        v = self.visualizzatore_corrente()
        voci = []
        if v is not None and v.documento is not None:
            voci = self._voci_indice_nativo(v.documento)

        elementi = []       # (pagina, y, x, tipo, oggetto)
        for f in segn:
            elementi.append((f.pagina, f.rect_pdf.y0, f.rect_pdf.x0, "app", f))
        for voce in voci:
            pagina = voce[2] - 1 if isinstance(voce[2], int) and voce[2] > 0 else 0
            punto = voce[3].get("to")
            y = float(punto.y) if punto is not None and punto.y == punto.y else 0.0
            elementi.append((pagina, y, 0.0, "nativo", voce))
        elementi.sort(key=lambda e: (e[0], e[1], e[2]))

        self.lista_segnalibri.blockSignals(True)
        self.lista_segnalibri.clear()
        for numero, (pagina, _y, _x, tipo, ogg) in enumerate(elementi, start=1):
            if tipo == "app":
                f = ogg
                testata, anteprima = self._parti_voce_raccolta(numero, f, con_nome=False)
                item = QListWidgetItem(f"{testata}\n{anteprima}")
                item.setData(Qt.UserRole, indici[id(f)])
                item.setData(RUOLO_ACCENTO, QColor(self._colore_segnalibro(f)))
                item.setToolTip((f.testo[:500] if f.testo else "Segnalibro senza testo")
                                + (f"\n\n{f.percorso_documento}" if f.percorso_documento else ""))
            else:
                livello, titolo, pag_toc, det = ogg
                titolo = " ".join(str(titolo or "").split()) or "(senza titolo)"
                testata = f"{numero}. Pag. {pagina + 1}"
                anteprima = titolo
                item = QListWidgetItem(f"{testata}\n{anteprima}")
                item.setData(RUOLO_NATIVO, {"idx": det["idx"], "titolo": str(ogg[1] or ""),
                                            "pagina": pag_toc, "to": det.get("to"), "det": det})
                colore = self._qcolor_voce_indice(det) or Config.COLORI_SEGNALIBRO[
                    Config.COLORE_SEGNALIBRO_PREDEFINITO]["colore"]
                item.setData(RUOLO_ACCENTO, QColor(colore))
                item.setToolTip(titolo)
            item.setData(RUOLO_TESTATA, testata)
            item.setData(RUOLO_ANTEPRIMA, anteprima)
            item.setFlags(item.flags() | Qt.ItemIsEditable)
            self.lista_segnalibri.addItem(item)
            if (tipo == "app" and ogg is prec_app) or (
                    tipo == "nativo" and prec_nat is not None and ogg[3]["idx"] == prec_nat):
                self.lista_segnalibri.setCurrentItem(item)
        self.lista_segnalibri.blockSignals(False)
        self._n_nativi = len(voci)
        self._aggiorna_pulsanti_segnalibri()
        return len(segn)

    def _menu_lista_segnalibri(self, pos):
        item = self.lista_segnalibri.itemAt(pos)
        if item is None:
            return
        self.lista_segnalibri.setCurrentItem(item)
        if item.data(RUOLO_NATIVO):
            menu = QMenu(self)
            a_vai = menu.addAction("📍 Vai alla pagina")
            a_testo = menu.addAction("✏️ Modifica testo…")
            self._riempi_menu_colore_indice(menu.addMenu("🎨 Colore del segnalibro"), item)
            a_sposta = menu.addAction("📍 Sostituisci con la posizione corrente")
            a_el = menu.addAction("🗑️ Elimina segnalibro")
            scelta = menu.exec_(self.lista_segnalibri.viewport().mapToGlobal(pos))
            if scelta == a_vai:
                self._vai_a_voce_indice(item)
            elif scelta == a_testo:
                self.modifica_testo_voce_indice(item)
            elif scelta == a_sposta:
                self.sposta_voce_indice(item)
            elif scelta == a_el:
                self.elimina_voce_indice(item)
            return
        f = self._segnalibro_selezionato()
        menu = QMenu(self)
        a_vai = menu.addAction("📍 Vai alla pagina")
        a_testo = menu.addAction("✏️ Modifica testo…")
        colori = aggiungi_voci_colore_segnalibro(menu, f.segn_colore)
        a_evid = menu.addAction("🖍 Trasforma in evidenziazione")
        a_el = menu.addAction("🗑️ Elimina segnalibro")
        scelta = menu.exec_(self.lista_segnalibri.viewport().mapToGlobal(pos))
        if scelta in colori:
            self.cambia_colore_segnalibro(f, colori[scelta])
        elif scelta == a_testo:
            self.modifica_testo_segnalibro(f)
        elif scelta == a_vai:
            self._vai_a_frammento_da_item(item)
        elif scelta == a_evid:
            self.imposta_segnalibro(f, False)
        elif scelta == a_el:
            self.elimina_segnalibro(f)

    def _chiave_di_dati(self, dati):
        """Chiave del file a cui appartiene l'elemento (intestazione o voce)"""
        if dati is None:
            return None
        if dati[0] is not None:
            return dati[0]
        try:
            return self._chiave_gruppo(self.frammenti_raccolta[dati[1]])
        except (IndexError, TypeError):
            return None

    def _drop_valido(self, src, dst) -> bool:
        """Lo spostamento src -> dst e' consentito?"""
        if src is None:
            return False
        if not self.raccolta_gerarchica:
            return src[1] is not None
        k = src[0] if src[0] is not None else self._chiave_di_dati(src)
        if src[0] is not None:                      # un file intero: solo verso un altro file
            return dst is None or self._chiave_di_dati(dst) != k
        return dst is None or self._chiave_di_dati(dst) == k   # una voce: solo dentro il proprio file

    def _drop_raccolta(self, src, dst, sopra: bool):
        """Esegue lo spostamento e ridisegna sempre l'elenco"""
        if src is not None and self._drop_valido(src, dst):
            self._drop_raccolta_interno(src, dst, sopra)
        self._aggiorna_lista_raccolta()

    def _drop_raccolta_interno(self, src, dst, sopra: bool):
        """Trascinamento nell'elenco. src/dst = (chiave_gruppo, indice) oppure None.
        - intestazione di file: si sposta (con tutte le sue voci) prima o dopo un altro file;
        - voce: si sposta solo all'interno del proprio file."""
        if not self.raccolta_gerarchica:
            self._drop_raccolta_piatta(src, dst, sopra)
            return
        gruppi = self._gruppi_raccolta()
        ordine = [g[0] for g in gruppi]
        percorsi = {g[0]: g[1] for g in gruppi}
        per_gruppo = {g[0]: list(g[2]) for g in gruppi}
        prima = {k: list(v) for k, v in per_gruppo.items()}
        vecchio_ordine = list(ordine)
        selezionata = self._frammento_selezionato()

        def chiave_di(dati):
            if dati[0] is not None:
                return dati[0]
            return self._chiave_gruppo(self.frammenti_raccolta[dati[1]])

        try:
            if src[0] is not None:                       # si sposta un file intero
                k = src[0]
                if k not in ordine:
                    return
                if dst is None:
                    ordine.remove(k)
                    ordine.append(k)
                else:
                    kd = chiave_di(dst)
                    if kd == k or kd not in ordine:
                        return
                    primo_figlio = (dst[0] is None
                                    and per_gruppo[kd][0] is self.frammenti_raccolta[dst[1]])
                    prima_del_gruppo = sopra and (dst[0] is not None or primo_figlio)
                    ordine.remove(k)
                    i = ordine.index(kd)
                    ordine.insert(i if prima_del_gruppo else i + 1, k)
            else:                                        # si sposta una voce
                f = self.frammenti_raccolta[src[1]]
                k = self._chiave_gruppo(f)
                lista = per_gruppo[k]
                if dst is None:
                    lista.remove(f)
                    lista.append(f)
                else:
                    if chiave_di(dst) != k:
                        return                           # fuori dal proprio file: non ammesso
                    if dst[0] is not None:               # sull'intestazione del proprio file
                        lista.remove(f)
                        lista.insert(0, f)
                    else:
                        g = self.frammenti_raccolta[dst[1]]
                        if g is f:
                            return
                        lista.remove(f)
                        i = next(j for j, x in enumerate(lista) if x is g)
                        lista.insert(i if sopra else i + 1, f)
        except (IndexError, ValueError, StopIteration):
            return

        modificati = {percorsi[k] for k in per_gruppo
                      if len(per_gruppo[k]) == len(prima[k])
                      and any(a is not b for a, b in zip(per_gruppo[k], prima[k]))
                      and percorsi[k]}
        if not modificati and ordine == vecchio_ordine:
            return
        nuovi = [f for k in ordine for f in per_gruppo[k]]
        self._applica_nuovo_ordine(nuovi, modificati, selezionata)

    def _drop_raccolta_piatta(self, src, dst, sopra: bool):
        """Elenco semplice: ogni voce si sposta liberamente prima o dopo un'altra"""
        try:
            f = self.frammenti_raccolta[src[1]]
        except (IndexError, TypeError):
            return
        vecchie = [x for x in self.frammenti_raccolta if not x.senza_voce]
        nuove = [x for x in vecchie if x is not f]
        if dst is None or dst[1] is None:
            nuove.append(f)
        else:
            try:
                g = self.frammenti_raccolta[dst[1]]
            except IndexError:
                return
            if g is f:
                return
            i = next((j for j, x in enumerate(nuove) if x is g), None)
            if i is None:
                return
            nuove.insert(i if sopra else i + 1, f)
        if all(a is b for a, b in zip(nuove, vecchie)):
            return

        def per_pdf(lista):
            d = {}
            for x in lista:
                if x.percorso_documento:
                    d.setdefault(self._chiave_percorso(x.percorso_documento), []).append(id(x))
            return d
        prima, dopo = per_pdf(vecchie), per_pdf(nuove)
        modificati = {x.percorso_documento for x in nuove if x.percorso_documento
                      and prima.get(self._chiave_percorso(x.percorso_documento))
                      != dopo.get(self._chiave_percorso(x.percorso_documento))}
        self._applica_nuovo_ordine(nuove, modificati, self._frammento_selezionato())

    def _imposta_gerarchica(self, attivo: bool):
        """Interruttore «Per file»: raccolta gerarchica o elenco semplice"""
        self.raccolta_gerarchica = bool(attivo)
        self.settings.setValue("raccolta_gerarchica", "true" if attivo else "false")
        self._aggiorna_lista_raccolta()

    def _applica_nuovo_ordine(self, nuovi: list, modificati: set, selezionata=None):
        # Le voci prendono il posto delle voci; i segni verticali restano dove sono
        it = iter(nuovi)
        self.frammenti_raccolta = [f if f.senza_voce else next(it) for f in self.frammenti_raccolta]
        # Gli indici cambiano: la vecchia selezione non vale piu'
        self.lista_raccolta.blockSignals(True)
        self.lista_raccolta.clearSelection()
        self.lista_raccolta.setCurrentItem(None)
        self.lista_raccolta.blockSignals(False)
        if modificati:
            self._richiedi_salvataggio(modificati)   # l'ordine dentro ogni PDF viene salvato
        self.raccolta_modificata()
        self._seleziona_frammento(selezionata)
        self._messaggio("↕ Ordine della raccolta aggiornato")

    def _elimina_gruppo(self, chiave):
        voci = [f for f in self.frammenti_raccolta
                if not f.senza_voce and self._chiave_gruppo(f) == chiave]
        if not voci:
            return
        nome = Path(voci[0].percorso_documento).name if voci[0].percorso_documento else "(senza file)"
        r = QMessageBox.question(self, "Elimina voci",
                                 f"Eliminare le {len(voci)} voci di «{nome}»?",
                                 QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
        if r != QMessageBox.Yes:
            return
        ids = {id(f) for f in voci}
        uids = {f.uid for f in voci if f.uid}
        self.frammenti_raccolta = [f for f in self.frammenti_raccolta
                                   if id(f) not in ids and f.cont_di not in uids]
        self._richiedi_salvataggio({voci[0].percorso_documento})
        self.lista_raccolta.blockSignals(True)
        self.lista_raccolta.clearSelection()
        self.lista_raccolta.setCurrentItem(None)
        self.lista_raccolta.blockSignals(False)
        self.raccolta_modificata()
        self._messaggio(f"🗑️ {len(voci)} voci eliminate")

    def _selezione_lista_cambiata(self):
        f = self._frammento_selezionato()
        self.btn_elimina_voce.setEnabled(f is not None)
        # La voce scelta si evidenzia (in arancio) nel tab del suo PDF
        for v in self._visualizzatori():
            if v.canvas.frammento_evidenziato is not f:
                v.canvas.frammento_evidenziato = f
                v.canvas.update()

    def elimina_voce_selezionata(self):
        f = self._frammento_selezionato()
        if f is None:
            return
        self.frammenti_raccolta = [x for x in self.frammenti_raccolta
                                   if x is not f and not (f.uid and x.cont_di == f.uid)]
        self._richiedi_salvataggio({f.percorso_documento})
        # Azzera la selezione PRIMA di ricostruire l'elenco: gli indici
        # sono cambiati e la vecchia riga punterebbe alla voce successiva
        self.lista_raccolta.blockSignals(True)
        self.lista_raccolta.clearSelection()
        self.lista_raccolta.setCurrentItem(None)
        self.lista_raccolta.blockSignals(False)
        self.raccolta_modificata()  # ricostruisce l'elenco e ridisegna tutti i tab
        self._messaggio(f"🗑️ Voce eliminata ({len(self.voci_raccolta())} rimaste)")

    def elimina_frammento(self, f: Frammento):
        """Elimina una singola evidenziazione/porzione (anche dal PDF, a salvataggio differito)"""
        if not any(x is f for x in self.frammenti_raccolta):
            return
        membri = self._membri_voce(f)
        if membri:
            # eliminata la parte iniziale di una voce su piu' pagine: la prima delle
            # parti rimaste diventa la voce vera e propria
            nuova = membri[0]
            nuova.cont_di = None
            nuova.senza_voce = False
            nuova.uid = f.uid
            for x in membri[1:]:
                x.cont_di = f.uid
        self.frammenti_raccolta = [x for x in self.frammenti_raccolta if x is not f]
        self._richiedi_salvataggio({f.percorso_documento})
        self.lista_raccolta.blockSignals(True)
        self.lista_raccolta.clearSelection()
        self.lista_raccolta.setCurrentItem(None)
        self.lista_raccolta.blockSignals(False)
        self.raccolta_modificata()
        self._messaggio("🧽 Disegno eliminato" if f.forma else
                        ("🧽 Freccia eliminata" if f.freccia else "🧽 Sottolineatura eliminata")
                        if f.sottolineatura
                        else "🧽 Evidenziazione eliminata")

    @staticmethod
    def _componente_contigua(n: int, indice: int, toccano) -> list:
        """Indici delle parti collegate a 'indice' da una catena di parti che si toccano
        (toccano(i, j) -> bool): l'evidenziazione contigua e senza interruzioni"""
        trovati, da_vedere = {indice}, [indice]
        while da_vedere:
            i = da_vedere.pop()
            for j in range(n):
                if j not in trovati and toccano(i, j):
                    trovati.add(j)
                    da_vedere.append(j)
        return sorted(trovati)

    def _parti_evidenziazione_pagina(self, f: Frammento, parole: list) -> list:
        """Tutte le parti (rettangoli e tratti) delle evidenziazioni della pagina di 'f',
        di qualunque voce: dizionari con voce, tipo ('r'/'t'), indice, riquadro in
        coordinate PDF e parole coperte."""
        parti = []
        for g in self.frammenti_raccolta:
            if (g.pagina != f.pagina or g.percorso_documento != f.percorso_documento
                    or g.sottolineatura or g.forma or g.freccia or g.segnalibro
                    or g.collegamento):
                continue
            for k, r in enumerate(g.rettangoli_testo()):
                parti.append({"f": g, "t": "r", "i": k, "box": fitz.Rect(r),
                              "w": _indici_parole(parole, [r])})
            if g.tratto:
                mezzo = (g.spessore or Config.SPESSORE_EVIDENZIATORE_PT) / 2
                for k, t in enumerate(g.tutti_tratti()):
                    xs, ys = [x for x, _ in t], [y for _, y in t]
                    parti.append({"f": g, "t": "t", "i": k,
                                  "box": fitz.Rect(min(xs) - mezzo, min(ys) - mezzo,
                                                   max(xs) + mezzo, max(ys) + mezzo),
                                  "w": _indici_parole_sotto_tratti(
                                      parole, [t], g.spessore or Config.SPESSORE_EVIDENZIATORE_PT)})
        return parti

    def _rimuovi_parti_voce(self, g: Frammento, v: 'VisualizzatorePDF',
                            via_t: set, via_r: set) -> None:
        """Toglie da una voce i tratti e i rettangoli indicati (indici); se non resta
        nulla la voce sparisce, altrimenti il testo si ricalcola su cio' che resta."""
        aveva_testo = bool(g.testo)
        if g.tratto:
            tratti, cols = g.tutti_tratti(), g.colori_tratti()
            rect_cols = g.colori_rettangoli()
            rect = list(g.rect_sel)
            tratti_n = [t for i, t in enumerate(tratti) if i not in via_t]
            cols_n = [c for i, c in enumerate(cols) if i not in via_t]
            rect_n = [r for i, r in enumerate(rect) if i not in via_r]
            rcols_n = [c for i, c in enumerate(rect_cols) if i not in via_r]
            if tratti_n:
                g.tratto, g.tratti_extra, g.col_tratti = tratti_n[0], tratti_n[1:], cols_n
                g.rect_sel, g.col_sel = rect_n, rcols_n
                g.aggiorna_bbox()
            elif rect_n:          # restano solo selezioni rettangolari
                g.tratto, g.tratti_extra, g.col_tratti, g.spessore = None, [], [], None
                g.rect_sel, g.col_sel = [], []
                g.rect_pdf, g.rect_extra, g.col_rect = rect_n[0], rect_n[1:], rcols_n
            else:
                self.elimina_frammento(g)
                return
        else:
            rects, cols = g.rettangoli(), g.colori_rettangoli()
            rects_n = [r for i, r in enumerate(rects) if i not in via_r]
            cols_n = [c for i, c in enumerate(cols) if i not in via_r]
            if not rects_n:
                self.elimina_frammento(g)
                return
            g.rect_pdf, g.rect_extra, g.col_rect = rects_n[0], rects_n[1:], cols_n
        if aveva_testo:
            try:
                pag = v.documento[g.pagina]
                indici = _indici_frammento(pag.get_text("words"), g)
                if indici:
                    g.html, g.testo = estrai_frammento_strutturato(pag, None, indici=indici)
                else:
                    uri = crea_data_uri_regione(pag, g.rect_pdf, 2)
                    g.html = ('<div style="text-align:center;">'
                              f'<img src="{uri}" style="max-width:100%; height:auto;" /></div>')
                    g.testo = ""
            except Exception:
                pass
        g.__dict__.pop('_geo_segn', None)
        self._richiedi_salvataggio({g.percorso_documento})

    def elimina_parte_frammento(self, f: Frammento, v: 'VisualizzatorePDF', pos: QPoint):
        """Elimina la parte di evidenziazione sotto 'pos' (coordinate del canvas), insieme
        a tutta l'evidenziazione che la prolunga senza interruzione, anche se composta da
        voci diverse. Una voce resta con il resto del testo; sparisce solo se non rimane
        nulla."""
        canvas = v.canvas
        if f.sottolineatura or f.pagina >= len(canvas.pagine) or v.documento is None:
            self.elimina_frammento(f)
            return
        sc = canvas.scala
        pagina = canvas.pagine[f.pagina]
        ox, oy = canvas.offset_x_pagina(pagina), canvas.offset_y_pagina(f.pagina)
        idx_t = idx_r = None
        if f.tratto:
            spess = (f.spessore or Config.SPESSORE_EVIDENZIATORE_PT) * sc
            for i, t in enumerate(f.tutti_tratti()):
                punti = [QPointF(x * sc + ox, y * sc + oy) for x, y in t]
                if canvas._path_tratto(punti, spess, f.parentesi).contains(QPointF(pos)):
                    idx_t = i
                    break
        if idx_t is None:
            for i, r in enumerate(canvas.rettangoli_widget_di_frammento(f)):
                if r.contains(pos):
                    idx_r = i
                    break
        if idx_t is None and idx_r is None:
            self.elimina_frammento(f)
            return

        # Parti collegate: riquadri che si toccano oppure testo consecutivo (stessa regola
        # usata per unire le selezioni: parole consecutive o righe consecutive, anche parziali)
        try:
            parole = v.documento[f.pagina].get_text("words")
            parti = self._parti_evidenziazione_pagina(f, parole)
            partenza = next(k for k, x in enumerate(parti)
                            if x["f"] is f and x["t"] == ("t" if idx_t is not None else "r")
                            and x["i"] == (idx_t if idx_t is not None else idx_r))
        except Exception:
            traceback.print_exc()
            parti, partenza = [], None
        if partenza is None:
            self._rimuovi_parti_voce(f, v, {idx_t} if idx_t is not None else set(),
                                     {idx_r} if idx_r is not None else set())
            self.raccolta_modificata()
            self._messaggio("🧽 Parte di evidenziazione eliminata")
            return
        tol = 1.5      # punti PDF: righe a contatto o separate da un filo

        def toccano(i, j):
            a, b = parti[i]["box"], parti[j]["box"]
            if (a.x0 - tol <= b.x1 and b.x0 - tol <= a.x1
                    and a.y0 - tol <= b.y1 and b.y0 - tol <= a.y1):
                return True
            return _righe_contigue(parole, parti[i]["w"], parti[j]["w"])

        via = self._componente_contigua(len(parti), partenza, toccano)
        per_voce = {}
        for k in via:
            x = parti[k]
            dest = per_voce.setdefault(id(x["f"]), (x["f"], set(), set()))
            (dest[1] if x["t"] == "t" else dest[2]).add(x["i"])
        for g, via_t, via_r in per_voce.values():
            self._rimuovi_parti_voce(g, v, via_t, via_r)
        self.raccolta_modificata()
        self._messaggio("🧽 Evidenziazione contigua eliminata")

    def _vai_a_frammento_da_item(self, item: QListWidgetItem):
        if item.data(RUOLO_NATIVO):
            self._vai_a_voce_indice(item)
            return
        indice = item.data(Qt.UserRole)
        if indice is None or not (0 <= indice < len(self.frammenti_raccolta)):
            return
        self.vai_a_frammento(self.frammenti_raccolta[indice])

    def vai_a_frammento(self, f: Frammento):
        """Porta in vista la porzione raccolta: passa al tab del suo PDF, o lo
        apre in un nuovo tab se non e' aperto."""
        destinazione = f.percorso_documento
        v = self._visualizzatore_di(destinazione) if destinazione else self.visualizzatore_corrente()
        ritardo = 0
        if v is None:
            if not destinazione:
                return
            if not Path(destinazione).exists():
                QMessageBox.warning(
                    self, "File non trovato",
                    f"Il PDF di origine di questa porzione non esiste più:\n\n{destinazione}"
                )
                return
            self.apri_pdf(destinazione)
            v = self._visualizzatore_di(destinazione)
            if v is None:
                return  # apertura fallita (messaggio già mostrato)
            ritardo = 150  # il layout del nuovo tab si assesta dopo la visualizzazione
        else:
            self._attiva_visualizzatore(v)

        if not v.documento or f.pagina >= len(v.canvas.pagine):
            return
        QTimer.singleShot(ritardo, lambda: self._scorri_a_frammento(v, f))

    def _scorri_a_frammento(self, v: 'VisualizzatorePDF', f: Frammento):
        if not v.documento or f.pagina >= len(v.canvas.pagine):
            return
        scala = v.canvas.scala
        pagina = v.canvas.pagine[f.pagina]
        y = v.canvas.offset_y_pagina(f.pagina) + int(f.rect_pdf.y0 * scala)
        x = v.canvas.offset_x_pagina(pagina) + int(f.rect_pdf.x0 * scala)
        v.scroll.verticalScrollBar().setValue(max(0, y - 50))
        v.scroll.ensureVisible(x, y, 30, 50)
        v._assicura_pagine_visibili()
        v.canvas.mostra_freccia(f)

    def _menu_lista_raccolta(self, pos):
        item = self.lista_raccolta.itemAt(pos)
        if item is None:
            return
        self.lista_raccolta.setCurrentItem(item)
        chiave_g = item.data(RUOLO_GRUPPO)
        if chiave_g is not None:
            menu = QMenu(self)
            azione_g = menu.addAction("🗑️ Elimina le voci di questo file")
            if menu.exec_(self.lista_raccolta.viewport().mapToGlobal(pos)) == azione_g:
                self._elimina_gruppo(chiave_g)
            return
        menu = QMenu(self)
        azione_vai = menu.addAction("📍 Vai alla pagina")
        azione_elimina = menu.addAction("🗑️ Elimina voce")
        scelta = menu.exec_(self.lista_raccolta.viewport().mapToGlobal(pos))
        if scelta == azione_vai:
            self._vai_a_frammento_da_item(item)
        elif scelta == azione_elimina:
            self.elimina_voce_selezionata()

    # ------------------------------------------------------------------
    # Ricerca testuale in tutti i PDF aperti
    # ------------------------------------------------------------------
    def _crea_pannello_ricerca(self):
        self.pannello_ricerca = QWidget()
        lay = QVBoxLayout(self.pannello_ricerca)
        lay.setContentsMargins(2, 0, 4, 0)
        lay.setSpacing(6)

        self.ricerca_gerarchica = str(
            self.settings.value("ricerca_gerarchica", "true")).lower() in ("true", "1")
        riga_titolo = QHBoxLayout()
        self.label_ricerca = QLabel("🔍 Risultati")
        # stesso verde dei cerchietti che numerano i risultati, col loro testo scuro
        verde = info_colore(Config.COLORE_ELENCO_RICERCA)["voce"]
        self.label_ricerca.setStyleSheet(
            f"font-weight:normal; font-size:11px; padding:3px 9px; color:rgba(0,0,0,215);"
            f" background-color:{verde.name()}; border-radius:9px;")
        self.label_ricerca.setWordWrap(True)
        riga_titolo.addWidget(self.label_ricerca, 1)
        self.btn_ricerca_per_file = QPushButton("🗂 Per file")
        self.btn_ricerca_per_file.setCheckable(True)
        self.btn_ricerca_per_file.setChecked(self.ricerca_gerarchica)
        self.btn_ricerca_per_file.setCursor(Qt.PointingHandCursor)
        self.btn_ricerca_per_file.setToolTip(
            "Attivo: i risultati sono raggruppati per file di provenienza, con il nome del file "
            "e il numero di risultati.\nDisattivo: elenco unico, ordinato per pertinenza.")
        self.btn_ricerca_per_file.setStyleSheet(
            "QPushButton { padding:3px 9px; border:1px solid palette(mid); border-radius:10px;"
            " background:palette(button); font-size:11px; }"
            "QPushButton:checked { background:palette(highlight); color:palette(highlighted-text);"
            " border-color:palette(highlight); }")
        self.btn_ricerca_per_file.toggled.connect(self._imposta_ricerca_gerarchica)
        riga_titolo.addWidget(self.btn_ricerca_per_file, 0, Qt.AlignVCenter)
        riga_titolo.setContentsMargins(0, 4, 0, 0)
        lay.addLayout(riga_titolo)

        self.lista_ricerca = QListWidget()
        self.lista_ricerca.setWordWrap(True)
        self.lista_ricerca.setSpacing(Config.SPAZIO_TRA_VOCI_ELENCO)
        self.lista_ricerca.setStyleSheet(DelegatoVoceRaccolta.STILE_ELENCO)
        self.lista_ricerca.setVerticalScrollMode(QAbstractItemView.ScrollPerPixel)
        self.lista_ricerca.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.lista_ricerca.setMouseTracking(True)
        self.lista_ricerca.setResizeMode(QListView.Adjust)
        self.lista_ricerca.setItemDelegate(DelegatoVoceRaccolta(self.lista_ricerca))
        self.lista_ricerca.setSelectionMode(QAbstractItemView.SingleSelection)
        self.lista_ricerca.itemClicked.connect(self._vai_a_risultato)
        self.lista_ricerca.itemActivated.connect(self._vai_a_risultato)
        lay.addWidget(self.lista_ricerca)

        self.btn_chiudi_ricerca = QPushButton("✖ Chiudi risultati")
        self.btn_chiudi_ricerca.setCursor(Qt.PointingHandCursor)
        self.btn_chiudi_ricerca.setStyleSheet(
            "QPushButton { padding:7px 12px; border:1px solid palette(mid); border-radius:8px;"
            " background:palette(button); }"
            "QPushButton:hover { background:palette(midlight); }")
        self.btn_chiudi_ricerca.clicked.connect(lambda: self.azzera_ricerca(svuota_campo=True))
        lay.addWidget(self.btn_chiudi_ricerca)

        self.pannello_ricerca._pannello_laterale = True
        self.pannello_ricerca._larghezza_default = Config.LARGHEZZA_PANNELLO_RICERCA
        self.pannello_ricerca.setMinimumWidth(60)
        self.pannello_ricerca.hide()
        self._pannello_ricerca_inserito = False

    def _imposta_dimensioni_splitter(self):
        """Larghezze dei pannelli laterali fisse, il resto ai tab"""
        larghezze = {self.pannello_raccolta: Config.LARGHEZZA_PANNELLO_RACCOLTA,
                     self.pannello_ricerca: Config.LARGHEZZA_PANNELLO_RICERCA}
        widgets = [self.splitter.widget(i) for i in range(self.splitter.count())]
        fisse = [larghezze.get(w) for w in widgets]
        totale = max(self.splitter.width(), self.width(), 600)
        resto = max(300, totale - sum(x for x in fisse if x))
        self.splitter.setSizes([x if x else resto for x in fisse])
        for i, w in enumerate(widgets):
            self.splitter.setStretchFactor(i, 0 if w in larghezze else 1)

    def _mostra_pannello_ricerca(self, mostra: bool):
        if self._schermo_intero:
            mostra = False          # a schermo intero i risultati restano in memoria, nascosti
        if mostra and not self._pannello_ricerca_inserito:
            self.splitter.addWidget(self.pannello_ricerca)
            self.pannello_ricerca.show()
            self._pannello_ricerca_inserito = True
            self._imposta_dimensioni_splitter()
        elif mostra and self._pannello_ricerca_inserito:
            # una nuova ricerca riapre il pannello se era stato compresso
            i = self.splitter.indexOf(self.pannello_ricerca)
            if i >= 0 and self.splitter.sizes()[i] == 0:
                self.splitter.commuta(self.pannello_ricerca)
        elif not mostra and self._pannello_ricerca_inserito:
            self.pannello_ricerca.hide()
            self.pannello_ricerca.setParent(None)
            self._pannello_ricerca_inserito = False

    def _focus_ricerca(self):
        if self._schermo_intero:
            self.imposta_schermo_intero(False)    # il campo di ricerca e' nella barra nascosta
        self.campo_ricerca.setFocus()
        self.campo_ricerca.selectAll()

    def _ridisegna_tab(self):
        for v in self._visualizzatori():
            v.canvas.update()

    def azzera_ricerca(self, svuota_campo: bool = False):
        """Toglie i risultati e le evidenziazioni della ricerca"""
        self.risultati_ricerca = []
        self.ricerca_per_pdf = {}
        self.risultato_attivo = None
        self.lista_ricerca.clear()
        self._mostra_pannello_ricerca(False)
        if svuota_campo:
            self.campo_ricerca.blockSignals(True)
            self.campo_ricerca.clear()
            self.campo_ricerca.blockSignals(False)
        self._ridisegna_tab()

    def cerca_nei_pdf(self):
        """Cerca il testo (fino a 4 parole consecutive) in tutti i PDF aperti"""
        testo = self.campo_ricerca.text().strip()
        if not testo:
            self.azzera_ricerca()
            return
        if fitz is None:
            return
        # Le frasi tra virgolette si cercano esatte (parole consecutive); il resto come prima
        elementi = _analizza_query(testo)
        if not elementi:
            self._messaggio("Nessuna parola valida da cercare")
            return
        troncata, tagliati, totale_parole = False, [], 0
        for tipo, parole in elementi:
            posto = Config.RICERCA_MAX_PAROLE - totale_parole
            if posto <= 0:
                troncata = True
                break
            if len(parole) > posto:
                parole, troncata = parole[:posto], True
            tagliati.append((tipo, parole))
            totale_parole += len(parole)
        elementi = tagliati
        con_frasi = any(t == "F" for t, _p in elementi)
        query = [p for _t, ps in elementi for p in ps]
        # i termini devono stare entro un gruppo di parole consecutive (con qualche
        # parola intermedia ammessa, es. "del" in "eccezione del difensore")
        ampiezza = Config.RICERCA_FINESTRA_PAROLE

        aperti = [v for v in self._visualizzatori() if v.documento is not None and v.percorso_corrente]
        if not aperti:
            QMessageBox.information(self, "Ricerca", "Apri almeno un PDF per poter cercare.")
            return

        totale_pagine = sum(v.documento.page_count for v in aperti)
        progresso = QProgressDialog("Ricerca in corso…", "Annulla", 0, totale_pagine, self)
        progresso.setWindowTitle(Config.APP_NAME)
        progresso.setWindowModality(Qt.WindowModal)
        progresso.setMinimumDuration(300)

        colore_css = info_colore(Config.COLORE_ELENCO_RICERCA)["voce"].name()
        risultati: List[dict] = []
        limite = False
        fatte = 0
        for v in aperti:
            chiave = self._chiave_percorso(v.percorso_corrente)
            cache = self._cache_ricerca.setdefault(chiave, {})
            nome = Path(v.percorso_corrente).name
            for ip in range(v.documento.page_count):
                progresso.setValue(fatte)
                fatte += 1
                if progresso.wasCanceled():
                    self._messaggio("Ricerca annullata")
                    return
                dati = cache.get(ip)
                if dati is None:
                    try:
                        dati = _parole_pagina_per_ricerca(v.documento[ip])
                    except Exception:
                        dati = ([], [], [], [])
                    cache[ip] = dati
                trovati = (_trova_con_frasi(dati, elementi, ampiezza) if con_frasi
                           else _trova_nella_pagina(dati, query, ampiezza))
                for i, usate, rects in trovati:
                    risultati.append({
                        'chiave': chiave, 'percorso': v.percorso_corrente, 'nome': nome,
                        'pagina': ip, 'rects': rects,
                        'punteggio': _punteggio_ricerca(dati[0], elementi, usate),
                        'testo': " ".join(dati[1][usate[0]:usate[-1] + 1]),
                        'html': _snippet_ricerca_html(
                            dati[1], usate, colore_css, Config.RICERCA_PAROLE_CONTESTO),
                    })
                    # si raccoglie piu' del limite: poi si ordina per pertinenza e si taglia
                    if len(risultati) >= Config.RICERCA_MAX_RISULTATI * 5:
                        limite = True
                        break
                if limite:
                    break
            if limite:
                break
        progresso.setValue(totale_pagine)

        # Piu' pertinenti per primi: frase esatta, termini nell'ordine scritto, piu' vicini.
        # A parita' resta l'ordine di file e pagina (l'ordinamento e' stabile)
        risultati.sort(key=lambda r: r['punteggio'])
        if len(risultati) > Config.RICERCA_MAX_RISULTATI:
            risultati = risultati[:Config.RICERCA_MAX_RISULTATI]
            limite = True

        self.risultati_ricerca = risultati
        self.risultato_attivo = None
        per_pdf: Dict[str, Dict[int, list]] = {}
        for r in risultati:
            per_pdf.setdefault(r['chiave'], {}).setdefault(r['pagina'], []).append(r)
        self.ricerca_per_pdf = per_pdf
        self._ricostruisci_lista_ricerca()

        frase = " ".join(('"' + " ".join(p) + '"') if t == "F" else p[0] for t, p in elementi)
        if risultati:
            n_pdf = len({r['chiave'] for r in risultati})
            piu = "+" if limite else ""
            self.label_ricerca.setText(
                f"🔍 {len(risultati)}{piu} risultati per «{frase}» in {n_pdf} PDF")
        else:
            self.label_ricerca.setText(f"🔍 Nessun risultato per «{frase}»")
        self._mostra_pannello_ricerca(True)
        self._ridisegna_tab()

        note = []
        if troncata:
            note.append(f"cercate solo le prime {Config.RICERCA_MAX_PAROLE} parole")
        if limite:
            note.append(f"fermata a {Config.RICERCA_MAX_RISULTATI} risultati")
        if note:
            self._messaggio("ℹ️ Ricerca: " + "; ".join(note), 5000)

    def _imposta_ricerca_gerarchica(self, attivo: bool):
        """Interruttore «Per file» dei risultati: raggruppati per file o elenco unico"""
        self.ricerca_gerarchica = bool(attivo)
        self.settings.setValue("ricerca_gerarchica", "true" if attivo else "false")
        self._ricostruisci_lista_ricerca()

    def _ricostruisci_lista_ricerca(self):
        """Ricostruisce l'elenco dei risultati: con «Per file» un'intestazione per ogni file
        (nell'ordine del suo risultato piu' pertinente) e sotto le sue voci, sempre in
        ordine di pertinenza; altrimenti un elenco unico con il nome del file in ogni voce"""
        risultati = self.risultati_ricerca
        selezionato = self.risultato_attivo
        if self.ricerca_gerarchica:
            gruppi: Dict[str, list] = {}
            for idx, r in enumerate(risultati):
                gruppi.setdefault(r['chiave'], []).append(idx)
            sequenza = list(gruppi.values())
        else:
            sequenza = [list(range(len(risultati)))] if risultati else []

        self.lista_ricerca.blockSignals(True)
        self.lista_ricerca.clear()
        numero = 0
        item_attivo = None
        for indici in sequenza:
            if self.ricerca_gerarchica:
                r0 = risultati[indici[0]]
                intestazione = QListWidgetItem("📄 " + r0['nome'])
                intestazione.setData(RUOLO_GRUPPO, r0['chiave'])
                intestazione.setData(RUOLO_TESTATA, r0['nome'])
                intestazione.setData(RUOLO_CONTEGGIO, len(indici))
                intestazione.setToolTip(r0['percorso'])
                intestazione.setFlags(Qt.ItemIsEnabled)      # solo titolo: non si seleziona
                self.lista_ricerca.addItem(intestazione)
            for idx in indici:
                r = risultati[idx]
                numero += 1
                testata = f"{numero}. Pag. {r['pagina'] + 1}"
                if not self.ricerca_gerarchica:
                    testata += f" — {r['nome']}"
                item = QListWidgetItem(f"{testata}\n{r['testo']}")
                item.setData(Qt.UserRole, idx)
                if self.ricerca_gerarchica:
                    item.setData(RUOLO_LIVELLO, 1)
                item.setData(RUOLO_TESTATA, testata)
                item.setData(RUOLO_ANTEPRIMA, r['testo'])
                item.setData(RUOLO_HTML, r['html'])
                item.setData(RUOLO_COLORE, Config.COLORE_ELENCO_RICERCA)
                item.setToolTip(r['percorso'])
                self.lista_ricerca.addItem(item)
                if selezionato is r:
                    item_attivo = item
        if item_attivo is not None:
            self.lista_ricerca.setCurrentItem(item_attivo)
        self.lista_ricerca.blockSignals(False)

    def _vai_a_risultato(self, item: QListWidgetItem):
        idx = item.data(Qt.UserRole)
        if idx is None or not (0 <= idx < len(self.risultati_ricerca)):
            return
        r = self.risultati_ricerca[idx]
        percorso = r['percorso']
        v = self._visualizzatore_di(percorso)
        ritardo = 0
        if v is None:
            if not Path(percorso).exists():
                QMessageBox.warning(self, "File non trovato",
                                    f"Il PDF di questo risultato non esiste più:\n\n{percorso}")
                return
            self.apri_pdf(percorso)
            v = self._visualizzatore_di(percorso)
            if v is None:
                return
            ritardo = 150  # il layout del nuovo tab si assesta dopo la visualizzazione
        else:
            self._attiva_visualizzatore(v)
        self.risultato_attivo = r
        self._ridisegna_tab()
        QTimer.singleShot(ritardo, lambda: self._scorri_a_risultato(v, r))

    def _scorri_a_risultato(self, v: 'VisualizzatorePDF', r: dict):
        if not v.documento or r['pagina'] >= len(v.canvas.pagine) or not r['rects']:
            return
        rc = r['rects'][0]
        scala = v.canvas.scala
        pagina = v.canvas.pagine[r['pagina']]
        y = v.canvas.offset_y_pagina(r['pagina']) + int(rc.y0 * scala)
        x = v.canvas.offset_x_pagina(pagina) + int(rc.x0 * scala)
        v.scroll.verticalScrollBar().setValue(max(0, y - 80))
        v.scroll.ensureVisible(x, y, 30, 50)
        v._assicura_pagine_visibili()
        v.canvas.update()

    def closeEvent(self, event):
        self._conferma_editor_testo()
        if Config.SALVATAGGIO_AUTOMATICO:
            self._salva_porzioni_modificate()
        else:
            in_sospeso = [p for p in self._percorsi_da_salvare.values() if os.path.exists(p)]
            if in_sospeso:
                elenco = "\n".join(f"• {Path(p).name}" for p in in_sospeso)
                box = QMessageBox(self)
                box.setIcon(QMessageBox.Question)
                box.setWindowTitle("Modifiche non salvate")
                box.setText("Le evidenziazioni di questi PDF sono state modificate e non "
                            f"sono ancora salvate:\n\n{elenco}\n\nSalvarle prima di uscire?")
                box.setStandardButtons(QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
                box.setDefaultButton(QMessageBox.Save)
                risposta = box.exec_()
                if risposta == QMessageBox.Cancel:
                    event.ignore()
                    return
                if risposta == QMessageBox.Save and not self._salva_porzioni_modificate():
                    r = QMessageBox.question(
                        self, "Salvataggio non riuscito",
                        "Alcune modifiche non sono state salvate nel PDF.\n"
                        "Se esci ora andranno perse. Uscire comunque?",
                        QMessageBox.Yes | QMessageBox.No, QMessageBox.No
                    )
                    if r != QMessageBox.Yes:
                        event.ignore()
                        return
        self._salva_blocco_sessione()
        if getattr(self, "lettura_vocale", None) is not None:
            self.lettura_vocale.chiudi()
        for v in self._visualizzatori():
            v.chiudi()
        event.accept()


# ============================================================================
# ANTEPRIMA DELL'ESPORTAZIONE (finestra separata, prima del salvataggio)
# ============================================================================
class LettoreAnteprima(LettorePDF):
    """Lettore usato nell'anteprima: il PDF e' appena stato generato (nessuna
    firma da proteggere), quindi non chiede conferma per riscriverlo."""

    consente_testo = True
    registra_recenti = False     # il PDF temporaneo dell'anteprima non va tra i recenti
    salva_blocco = False         # ne' nel blocco dell'ultima sessione

    def _chiedi_riscrittura(self, percorso: str):
        return


class AnteprimaEsportazione(QWidget):
    """Mostra il PDF appena generato (ancora in un file temporaneo): si puo'
    controllare, evidenziare, e poi salvarlo con nome (con le evidenziazioni
    fatte) oppure chiuderlo senza salvare nulla."""

    def __init__(self, principale: 'LettorePDF', percorso_temporaneo: str):
        super().__init__()
        self.principale = principale
        self.temporaneo = percorso_temporaneo
        self.setAttribute(Qt.WA_DeleteOnClose, True)
        self.setWindowTitle("Anteprima raccolta (non ancora salvata)")
        self.resize(900, 1000)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(4, 4, 4, 6)
        lay.setSpacing(6)
        self.lettore = LettoreAnteprima()
        # Qui si lavora solo sul PDF generato: niente apertura di altri file e
        # niente salvataggio nel temporaneo (si salva col pulsante in basso)
        self.lettore.btn_apri.hide()
        self.lettore.btn_recenti.hide()
        self.lettore.btn_salva.hide()
        self.lettore.btn_organizza.hide()
        self.lettore.btn_leggi.hide()
        lay.addWidget(self.lettore, 1)

        etichetta = QLabel("Puoi evidenziare e aggiungere testo (pulsante «T Testo»): il PDF "
                           "verra' creato, con le modifiche, solo se lo salvi.")
        etichetta.setStyleSheet("color:#7f8c8d;")
        etichetta.setWordWrap(True)
        lay.addWidget(etichetta)

        # Salva e Chiudi stanno nella barra in alto, accanto a "Scarta modifiche"
        self.btn_salva = QPushButton("💾 Salva con nome…")
        self.btn_salva.setDefault(True)
        self.btn_salva.clicked.connect(self.salva)
        self.btn_chiudi = QPushButton("✖ Chiudi senza salvare")
        self.btn_chiudi.clicked.connect(self.close)
        barra_alto = self.lettore.barra_superiore
        posizione = barra_alto.indexOf(self.lettore.btn_scarta) + 1
        barra_alto.insertWidget(posizione, self.btn_salva)
        barra_alto.insertWidget(posizione + 1, self.btn_chiudi)

        self.lettore.apri_pdf(percorso_temporaneo)

    def _modificato(self) -> bool:
        return bool(self.lettore._percorsi_da_salvare)

    def _salva_testo_aggiunto(self) -> bool:
        """Scrive nel PDF temporaneo il testo aggiunto a mano, se non e' gia' stato
        scritto insieme alle evidenziazioni"""
        v = self.lettore._visualizzatore_di(self.temporaneo)
        if v is None or v.documento is None:
            return True
        if not (self.lettore.testo_modificato and v.documento.is_dirty):
            return True
        try:
            doc = v.documento
            if doc.can_save_incrementally():
                nuovo, riuscito = self.lettore._salva_incrementale_sicuro(self.temporaneo, doc)
                v.documento = nuovo
                if not riuscito:
                    raise RuntimeError("scrittura del testo nel PDF non riuscita")
            else:
                v.documento = self.lettore._salva_intero(self.temporaneo, doc)
            self.lettore.testo_modificato = False
            return True
        except SalvataggioNonConsentito:
            return False        # gia' segnalato
        except Exception as e:
            QMessageBox.critical(self, "Errore esportazione",
                                 f"Impossibile scrivere il testo aggiunto:\n\n{e}")
            return False

    def salva(self):
        self.lettore._conferma_editor_testo()
        percorso, _ = QFileDialog.getSaveFileName(
            self, "Salva raccolta in PDF", "raccolta.pdf", "File PDF (*.pdf)")
        if not percorso:
            return
        if not percorso.lower().endswith('.pdf'):
            percorso += '.pdf'
        # Prima le evidenziazioni fatte nell'anteprima vengono scritte nel PDF
        # temporaneo, poi questo viene copiato nella destinazione scelta
        if self._modificato() and not self.lettore._salva_porzioni_modificate():
            return      # errore gia' segnalato: niente viene salvato a meta'
        if not self._salva_testo_aggiunto():
            return
        try:
            shutil.copyfile(self.temporaneo, percorso)
        except Exception as e:
            QMessageBox.critical(self, "Errore esportazione", f"Impossibile salvare il PDF:\n\n{e}")
            return
        self.principale._messaggio(f"✓ Raccolta esportata in {Path(percorso).name}", 4000)
        self.close()

    def closeEvent(self, event):
        self.lettore._conferma_editor_testo()
        if self._modificato():
            risposta = QMessageBox.question(
                self, "Chiudere l'anteprima?",
                "Le evidenziazioni e il testo aggiunto non sono stati salvati in nessun PDF.\n"
                "Chiudere senza salvare?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if risposta != QMessageBox.Yes:
                event.ignore()
                return
            self.lettore._percorsi_da_salvare.clear()   # scartate: chiusura senza altre domande
        # Chiude il documento (e gli eventuali tab) prima di eliminare il temporaneo
        if not self.lettore.close():
            event.ignore()
            return
        LettorePDF._elimina_file_temporaneo(self.temporaneo)
        event.accept()


# ============================================================================
# ISTANZA UNICA: i file aperti da fuori finiscono tutti nella stessa finestra
# ============================================================================
class IstanzaUnica(QObject):
    """Raccoglie nella stessa istanza i file aperti da fuori insieme (selezione
    multipla); un file aperto da solo apre invece una nuova istanza"""
    arrivati = pyqtSignal(list, int)   # percorsi, pagina (-1 = nessuna)

    def __init__(self):
        super().__init__()
        utente = os.environ.get("USERNAME") or os.environ.get("USER") or "utente"
        self.nome = "PDFstudydesk-" + re.sub(r"\W", "_", utente)
        self.server = None

    def invia(self, percorsi, pagina) -> bool:
        """Passa i file all'istanza gia' aperta. False se non ce n'e' nessuna."""
        s = QLocalSocket()
        s.connectToServer(self.nome)
        if not s.waitForConnected(500):
            return False
        dati = json.dumps({"percorsi": [os.path.abspath(p) for p in percorsi],
                           "pagina": -1 if pagina is None else pagina})
        s.write(dati.encode("utf-8"))
        s.flush()
        s.waitForBytesWritten(2000)
        s.disconnectFromServer()
        return True

    def diventa_server(self, rimuovi_obsoleto: bool = False) -> bool:
        srv = QLocalServer(self)
        if not srv.listen(self.nome):
            if not rimuovi_obsoleto:
                return False
            QLocalServer.removeServer(self.nome)      # resto di un crash precedente
            if not srv.listen(self.nome):
                return False
        srv.newConnection.connect(self._nuova_connessione)
        self.server = srv
        return True

    def chiudi_server(self):
        """Smette di accettare file da altri avvii: da ora ogni nuovo avvio
        del programma apre una nuova istanza"""
        if self.server is not None:
            self.server.close()
            self.server = None

    def _nuova_connessione(self):
        while self.server.hasPendingConnections():
            sock = self.server.nextPendingConnection()
            if sock.bytesAvailable() == 0:
                sock.waitForReadyRead(1000)
            try:
                dati = json.loads(bytes(sock.readAll()).decode("utf-8"))
                self.arrivati.emit(list(dati.get("percorsi", [])), int(dati.get("pagina", -1)))
            except Exception:
                pass
            sock.disconnectFromServer()
            sock.deleteLater()


# ============================================================================
# AVVIO APPLICAZIONE
# ============================================================================
def main():
    # Windows 11 con scala al 125%/150%: evita finestre sfocate/ingrandite a bitmap
    QApplication.setAttribute(Qt.AA_EnableHighDpiScaling, True)
    QApplication.setAttribute(Qt.AA_UseHighDpiPixmaps, True)
    app = QApplication(sys.argv)
    app.setApplicationName(Config.APP_NAME)
    _svuota_temp_app()

    # Argomenti: file PDF (ognuno in un tab) e, usati quando un tab viene
    # staccato in una nuova istanza, --pagina=N e --pos=x,y
    pdf_da_aprire, pagina, posizione = [], None, None
    for argomento in sys.argv[1:]:
        if argomento.lower().endswith(Config.ESTENSIONI_APRIBILI):
            pdf_da_aprire.append(argomento)
        elif argomento.startswith('--pagina='):
            try:
                pagina = int(argomento.split('=', 1)[1])
            except ValueError:
                pass
        elif argomento.startswith('--pos='):
            try:
                x, y = argomento.split('=', 1)[1].split(',')
                posizione = (int(x), int(y))
            except ValueError:
                pass

    # Un file aperto da fuori (doppio clic) = una nuova istanza.
    # Piu' file selezionati e aperti insieme = un'unica istanza: se il sistema
    # lancia un processo per ciascun file (Windows), questi partono quasi
    # insieme; la prima istanza resta quindi "in ascolto" per una breve finestra
    # di tempo e raccoglie i file degli avvii ravvicinati. Passata la finestra,
    # ogni nuovo avvio apre una nuova istanza.
    unica = IstanzaUnica()
    if posizione is None and pdf_da_aprire:
        for tentativo in range(15):
            if unica.invia(pdf_da_aprire, pagina):
                sys.exit(0)                      # avvio ravvicinato: file passati alla prima istanza
            if unica.diventa_server(rimuovi_obsoleto=tentativo >= 4):
                QTimer.singleShot(Config.FINESTRA_RACCOLTA_FILE_MS, unica.chiudi_server)
                break
            QThread.msleep(200)                  # un altro processo sta partendo: riprova

    if fitz is None:
        QMessageBox.critical(
            None, "Libreria mancante",
            "Questo programma richiede PyMuPDF, non installato.\n\n"
            "Installalo con: pip install pymupdf\n\n"
            "L'applicazione si avvierà comunque, ma non potrà aprire alcun PDF "
            "finché la libreria non sarà installata."
        )

    finestra = LettorePDF()
    finestra._istanza_unica = unica
    unica.arrivati.connect(finestra.apri_da_altra_istanza)

    if posizione is not None:
        # La finestra compare con la barra del titolo sotto il cursore
        finestra.move(max(0, posizione[0] - 200), max(0, posizione[1] - 15))
    finestra.show()

    for percorso in pdf_da_aprire:
        finestra.apri_pdf(percorso, pagina)

    sys.exit(app.exec_())


if __name__ == "__main__":
    main()
