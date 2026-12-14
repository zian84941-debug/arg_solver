# ARG-Solver

An offline desktop toolkit built for solving Alternate Reality Game (ARG) ciphers and audio steganography challenges without needing to jump between multiple websites.

## Features
* **Cipher Decoder:** Decode common ARG ciphers and text encodings directly inside the app.
* **Variable-Speed Spectrogram:** Inspect audio files for hidden images or text with adjustable playback and scanning speeds.
* **All-Mode SSTV Decoder:** Decode hidden pictures from audio transmissions across Robot64 and other SSTV modes.

## How to Use (Windows)
1. Go to the **[Releases](../../releases)** section on the right side of this page.
2. Download the latest **`ARG-Solver.exe`**.
3. Double-click the file to run it—no Python installation required.

*(Note: Because this app is packaged with PyInstaller, Windows Defender may show a "Windows protected your PC" warning on first launch. Click **More info** → **Run anyway** to open it, or inspect `arg_solver.py` in this repository.)*

## Running from Source
If you prefer to run the Python script directly (Windows, macOS, or Linux):

1. Install the required libraries:
   ```bash
   pip install librosa sstv sounddevice soundfile pillow
   ```
2. Run the app:
   ```bash
   python arg_solver.py
   ```
