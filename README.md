# PDF Study Desk

Programma desktop per leggere e studiare PDF, scritto in Python con PyQt5 e PyMuPDF. Le pagine sono
mostrate come immagini fedeli all'originale, quindi layout, tabelle e colonne
non si perdono.

## Funzioni principali

- Selezione di più porzioni di pagina, anche non contigue e da pagine diverse,
  da raccogliere e copiare negli appunti o esportare in un nuovo PDF.
- Il testo esportato resta selezionabile e ricercabile, con formattazione
  approssimata (dimensione, grassetto, corsivo).
- Più documenti aperti insieme, ciascuno in una scheda trascinabile.
- Apertura di EPUB e di documenti ODT, DOCX, DOC, OTT, DOTX, RTF (convertiti in PDF).
- Segnalibri, ricerca, testo aggiunto, stampa e collegamenti tra documenti.
- Lettura vocale opzionale.

## Requisiti

- Python 3.9 o successivo
- Dipendenze: `pip install -r requirements.txt`
- Opzionali:
  - LibreOffice, per aprire ODT, DOCX e DOC
  - Tesseract OCR, per il riconoscimento del testo
  - WeasyPrint, per un motore di esportazione alternativo
  - sounddevice e piper-tts, per la lettura vocale

## Avvio

```
python pdf_study_desk.pyw
```

Su Windows basta anche fare doppio clic sul file `.pyw`.

## Note

Progetto personale sviluppato con l'assistenza di strumenti di intelligenza
artificiale. Viene fornito così com'è, senza garanzie.

## Licenza

Da indicare (puoi sceglierla alla creazione del repo su GitHub; PyMuPDF e PyQt5 sono GPL/AGPL, quindi GPL-3.0 o AGPL-3.0 sono le scelte più coerenti).
