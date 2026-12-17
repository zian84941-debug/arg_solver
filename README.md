# ARG-Solver

A fast, all-in-one offline desktop toolkit built for Alternate Reality Game (ARG) and CTF investigation. Stop jumping between dozens of websites—analyze images, decode audio transmissions, and crack multi-layer ciphers inside a single lightweight executable that launches in ~2 seconds.

## Features

### Image Forensics & Steganography
* **Bit-Plane Finder:** Slice and inspect individual RGB/alpha bit planes to uncover hidden watermarks, QR codes, or embedded text.
* **LSB Extractor:** Extract concealed Least Significant Bit payloads from image channels without external tools.
* **Built-In Image Editor:** Adjust brightness, contrast, color channels, and inversions on the fly to reveal faint visual clues.

### Cryptography & Encodings
* **Cipher Decoder & Encoder:** Solve and generate classical ARG ciphers (Caesar, Vigenère, XOR, and more) directly offline.
* **Text & Base Decoders:** Quickly convert between Base64, Hex, Binary, ASCII, and other common encoding formats.

### Audio Steganography
* **Variable-Speed Spectrogram:** Visualize audio frequencies with adjustable playback and scanning speeds to spot hidden images or text.
* **All-Mode SSTV Decoder:** Decode Slow-Scan Television audio signals into images across Robot64 and other standard SSTV modes.

## Quick Start (Windows `.exe`)

1. Open the **Releases** page on the right side of this repository.
2. Download the latest `ARG-Solver.exe`.
3. Double-click to launch—no Python setup needed (~2-second startup time depending on hardware).

> **Windows SmartScreen Note:** Because this standalone binary is built with PyInstaller, Windows Defender may display an unrecognized app prompt on first run. Select **More info** → **Run anyway**, or inspect the full source code in `arg_solver.py`.

## Running from Source

To run the toolkit directly via Python on Windows, macOS, or Linux:

1. Install the dependencies:
   ```bash
   pip install numpy pillow librosa sounddevice soundfile sstv
   ```
2. Launch the application:
   ```bash
   python arg_solver.py
   ```

## License

Released under the [MIT License](LICENSE).
