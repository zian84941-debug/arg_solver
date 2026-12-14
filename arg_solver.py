#!/usr/bin/env python3
"""
Universal Cipher Decoder
------------------------
Run:  python decoder_gui.py   (GUI)   |   menu mode: python decoder_gui.py --cli
Tip:  at the "Enter text" prompt you can type  f:filename.txt  to load a file.

Classic ciphers : Caesar, ROT13, ROT47, Atbash, Affine, Vigenere (+auto crack),
                  Beaufort, Gronsfeld, Autokey, Playfair, Hill (2x2),
                  Keyword substitution, Simple substitution solver,
                  Rail Fence, Columnar transposition, Scytale, Reverse
Encodings       : Base64, Base32, Base58, Base85, Hex, Binary, Octal, Decimal ASCII,
                  URL, HTML entities, Morse, A1Z26, Bacon, Polybius, Tap code,
                  Phone keypad (multi-tap), NATO phonetic, Leetspeak
XOR             : single-byte brute force, repeating key
Auto-detect     : tries everything that needs no key and ranks the results.
Encode mode     : the reverse of most of the above.
Audio mode      : SSTV picture decoder (sstv package) and spectrogram with speed control (librosa)
Picture mode    : hide text in a PNG, reveal it, scan any image for hidden text (needs Pillow)
Metadata mode   : raw metadata scan of pictures, videos and any file (EXIF, GPS, XMP, MP4/MKV tags,
                  appended or hidden data, strings). Uses exiftool/ffprobe too if installed.
"""

import base64
import binascii
import datetime
import hashlib
import html
import json
import math
import os
import random
import re
import shutil
import string
import struct
import subprocess
import time
import urllib.parse
import zlib
from collections import Counter

ALPHA = string.ascii_uppercase

ENGLISH_FREQ = [
    8.167, 1.492, 2.782, 4.253, 12.702, 2.228, 2.015, 6.094, 6.966, 0.153,
    0.772, 4.025, 2.406, 6.749, 7.507, 1.929, 0.095, 5.987, 6.327, 9.056,
    2.758, 0.978, 2.360, 0.150, 1.974, 0.074,
]

COMMON_WORDS = {
    "the", "and", "that", "have", "for", "not", "with", "you", "this", "but",
    "his", "from", "they", "say", "her", "she", "will", "one", "all", "would",
    "there", "their", "what", "hello", "world", "is", "a", "to", "of", "in",
    "it", "i", "are", "was", "be", "as", "at", "on", "we", "can", "flag",
    "secret", "message", "text", "me", "my", "so", "if", "or", "an", "by",
}


# --------------------------------------------------------------------------
# Scoring (how "English-like" is a string?)
# --------------------------------------------------------------------------
def score(text):
    if not text:
        return -100
    ok = sum(c.isprintable() or c in "\n\t\r" for c in text) / len(text)
    if ok < 0.98:
        return -50 + ok * 10
    words = re.findall(r"[a-z]+", text.lower())
    hits = sum(w in COMMON_WORDS for w in words)
    letters = [c for c in text.upper() if c in ALPHA]
    lf = len(letters) / len(text)
    freq = (sum(ENGLISH_FREQ[ord(c) - 65] for c in letters) / len(letters)) if letters else 0
    spaces = text.count(" ") / len(text)
    junk = max(0.0, 1 - lf - spaces)          # digits / symbols
    return hits * 5 + freq * lf + spaces * 3 - junk * 8


# --------------------------------------------------------------------------
# English quadgram statistics (built from public-domain Gutenberg text).
# Used by the solvers that crack ciphers without a key.
# --------------------------------------------------------------------------
_QUAD_B64 = (
    "eNpNneuWrLaypV9o9RjttWp72/1PCQLkAglLItOc93+QlhTfxOdXaYDQJS4zZoQgq24+/7//8/M/P+rm6mjEuvnW+P3HJ9StNf77"
    "Y7Yr//2R1GgPceXaZ2ssdPbqU5/G5ktr/PFjsSt/9CsHjRCtEZI1/HusZ9zqT/35o9hTf/4I61atEcdcf/7wLs6j0f7q1mqNzb3t"
    "qTbebeOoc+trj7fJV24Fu5Wutd369X/7Cu/RyGP21mhPF7uV6tNnopGu0fAfV3TrY1dmOrepnN0ay2iNz5BhbwzJ//rth7O5fuuP"
    "h9Eo6XiunPQZA/72o23UGm2KNBpLToc6x9HYwmR9Pq1lnZeUR6Otp4zGbOv57cc1xNv7ZEbe/OZGI0WuzDFZnztdNs4n7DudP9b5"
    "8NH6VJNG69OshD7ZrrQ5rXPW7M38ohZvnb+HdvoVNSaNU/y+tMbPH203dTQ2E93PJp+QRiPaUz9/JNvOzyaEIZaffYrXaLT9zfZU"
    "nIPdqruNs+88dWvkml7W8PdQd+sTvrlSh6B+/nj5f6ewhX3H9NEVW3PTts3VlJw1u81VqrPHj5Q9faakx61P9s5GTld8Fm9TuBeL"
    "X7XmJoOgx61zdDy1h2rjuMJOfaTh4sTszR9sUgmz/bU+7emdBnvfvOvb+dVGHp1/de340fA24K8f0ZcyGjUcdsU1Qdstc6tfP25b"
    "4a+2U6608ZL1Was1mgztqT2lb/pwq1af6cM4u0mjLSMP8f7q+gr2VB1G++tHej9PMWkDLbvlG7Tpio3TxnNqsLD538dtg7tm//jh"
    "IP3x43nKxrnqM1e2W81jmDR7e3xuKGxXZi0++6JxTM7F0GYI87anTCm/Onha40jFxqlmvf1xZt8T+vJzsCmKuXnX19uWOptOv9pc"
    "4/GvH8c1BvxqXjlU+dUWNh7/+tEu2K1yDfz5+rE6bh2mi68Gg+ocx5rbLVN3G6cMVbZbV7HOa0qzDRhmu9LCjj3e4kYZDffSwryz"
    "W/XKkYUNfbVx1IhmJF89BHzblZn1tGFs8c2wrdFkYLfmjaeabg9bj8ZxbYfWOdbA4rMtrOm0IjGkUQ0zW59ls87Nem1fm0HcVw8K"
    "1mh/rdHcCzlP7LRcXGlejjArA+7e2ezNNEyYp8uVxUfPwvLMToN19mZs/alsT5UPG2zGizBDrFqYZ65SkCHKjVvQ7A7FmRO1zi2E"
    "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"
)
_QUAD = None
QUAD_FLOOR = -52


def _quad_table():
    global _QUAD
    if _QUAD is None:
        raw = zlib.decompress(base64.b64decode(_QUAD_B64)).decode()
        _QUAD = {k: int(v) for k, v in (p.split(":") for p in raw.split(","))}
    return _QUAD


def quad_score(s):
    get = _quad_table().get
    return sum(get(s[i:i + 4], QUAD_FLOOR) for i in range(len(s) - 3))



_WORDS_B64 = (
    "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"
)
_WORDS = None


def _wordlist():
    global _WORDS
    if _WORDS is None:
        _WORDS = zlib.decompress(base64.b64decode(_WORDS_B64)).decode().split(",")
    return _WORDS


# --------------------------------------------------------------------------
# Helpers
# --------------------------------------------------------------------------
def only_letters(text):
    return "".join(c for c in text.upper() if c in ALPHA)


def shift_text(text, shift):
    out = []
    for c in text:
        if c.isascii() and c.isupper():
            out.append(chr((ord(c) - 65 + shift) % 26 + 65))
        elif c.isascii() and c.islower():
            out.append(chr((ord(c) - 97 + shift) % 26 + 97))
        else:
            out.append(c)
    return "".join(out)


def keyed_alphabet(key):
    seen = []
    for c in key.upper() + ALPHA:
        if c in ALPHA and c not in seen:
            seen.append(c)
    return "".join(seen)


def polybius_square(key=""):
    """5x5 square with I/J merged."""
    key = key.upper().replace("J", "I")
    seen = []
    for c in key + ALPHA.replace("J", ""):
        if c in ALPHA and c not in seen:
            seen.append(c)
    return seen


def key_shifts(key):
    shifts = [ord(k) - 65 for k in key.upper() if k in ALPHA]
    if not shifts:
        raise ValueError("Key must contain letters.")
    return shifts


# --------------------------------------------------------------------------
# Substitution-style ciphers
# --------------------------------------------------------------------------
def caesar(text, shift):
    return shift_text(text, -shift)


def caesar_brute(text):
    return [(f"shift {s}", caesar(text, s)) for s in range(1, 26)]


def rot13(text):
    return shift_text(text, 13)


def rot47(text):
    return "".join(
        chr(33 + (ord(c) - 33 + 47) % 94) if 33 <= ord(c) <= 126 else c for c in text
    )


def atbash(text):
    out = []
    for c in text:
        if c.isascii() and c.isupper():
            out.append(chr(90 - (ord(c) - 65)))
        elif c.isascii() and c.islower():
            out.append(chr(122 - (ord(c) - 97)))
        else:
            out.append(c)
    return "".join(out)


def affine(text, a, b):
    if math.gcd(a, 26) != 1:
        raise ValueError("'a' must be coprime with 26 (1,3,5,7,9,11,15,17,19,21,23,25).")
    a_inv = pow(a, -1, 26)
    out = []
    for c in text:
        if c.isascii() and c.isalpha():
            base = 65 if c.isupper() else 97
            out.append(chr((a_inv * (ord(c) - base - b)) % 26 + base))
        else:
            out.append(c)
    return "".join(out)


def affine_brute(text):
    return [
        (f"a={a}, b={b}", affine(text, a, b))
        for a in range(1, 26) if math.gcd(a, 26) == 1
        for b in range(26)
    ]


def _poly(text, key, mode):
    ks = key_shifts(key)
    out, i = [], 0
    for c in text:
        if c.isascii() and c.isalpha():
            base = 65 if c.isupper() else 97
            p = ord(c) - base
            k = ks[i % len(ks)]
            if mode == "vigenere":
                p = (p - k) % 26
            elif mode == "beaufort":
                p = (k - p) % 26
            out.append(chr(p + base))
            i += 1
        else:
            out.append(c)
    return "".join(out)


def vigenere(text, key):
    return _poly(text, key, "vigenere")


def beaufort(text, key):
    return _poly(text, key, "beaufort")


def gronsfeld(text, digits):
    digits = [int(d) for d in digits if d.isdigit()]
    if not digits:
        raise ValueError("Key must be digits, e.g. 31415.")
    out, i = [], 0
    for c in text:
        if c.isascii() and c.isalpha():
            base = 65 if c.isupper() else 97
            out.append(chr((ord(c) - base - digits[i % len(digits)]) % 26 + base))
            i += 1
        else:
            out.append(c)
    return "".join(out)


def autokey(text, key):
    stream = key_shifts(key)
    out, i = [], 0
    for c in text:
        if c.isascii() and c.isalpha():
            base = 65 if c.isupper() else 97
            p = (ord(c) - base - stream[i]) % 26
            out.append(chr(p + base))
            stream.append(p)
            i += 1
        else:
            out.append(c)
    return "".join(out)


def _ic(s):
    n = len(s)
    if n < 2:
        return 0
    return sum(v * (v - 1) for v in Counter(s).values()) / (n * (n - 1))


def vigenere_crack(text):
    letters = only_letters(text)
    if len(letters) < 30:
        raise ValueError("Need at least ~30 letters to crack Vigenere automatically.")
    cands = []
    for L in range(1, min(16, len(letters) // 3) + 1):
        cols = [letters[i::L] for i in range(L)]
        cands.append((L, sum(_ic(c) for c in cols) / L))
    chosen = next((L for L, avg in cands if avg >= 0.06), None)
    if chosen is None:
        chosen = max(cands, key=lambda x: x[1])[0]
    key = ""
    for col in (letters[i::chosen] for i in range(chosen)):
        best_s, best_chi = 0, float("inf")
        for s in range(26):
            counts = Counter((ord(c) - 65 - s) % 26 for c in col)
            chi = sum(
                (counts.get(i, 0) - ENGLISH_FREQ[i] / 100 * len(col)) ** 2
                / (ENGLISH_FREQ[i] / 100 * len(col))
                for i in range(26)
            )
            if chi < best_chi:
                best_s, best_chi = s, chi
        key += chr(65 + best_s)
    return [(f"key {key}", vigenere(text, key))]


def _clean_playfair(t):
    """Undo typical Playfair padding: X between double letters, trailing X."""
    out = []
    for i, c in enumerate(t):
        if (c == "X" and 0 < i < len(t) - 1 and t[i - 1] == t[i + 1]
                and len(out) % 2 == 1):
            continue
        out.append(c)
    if out and out[-1] == "X":
        out.pop()
    return "".join(out)


def _playfair_raw(text, key):
    sq = polybius_square(key)
    t = [("I" if c == "J" else c) for c in only_letters(text)]
    if len(t) % 2:
        raise ValueError(
            "Playfair ciphertext must have an even number of letters "
            f"(you have {len(t)}). Check for a missing or extra letter.")
    out = []
    for i in range(0, len(t), 2):
        a, b = t[i], t[i + 1]
        if a == b:
            raise ValueError(
                f"Letters {i + 1}-{i + 2} are the same pair '{a}{b}', which Playfair "
                "never produces. The text may not be Playfair, or is damaged.")
        ra, ca = divmod(sq.index(a), 5)
        rb, cb = divmod(sq.index(b), 5)
        if ra == rb:
            out += [sq[ra * 5 + (ca - 1) % 5], sq[rb * 5 + (cb - 1) % 5]]
        elif ca == cb:
            out += [sq[((ra - 1) % 5) * 5 + ca], sq[((rb - 1) % 5) * 5 + cb]]
        else:
            out += [sq[ra * 5 + cb], sq[rb * 5 + ca]]
    return "".join(out)


def playfair(text, key):
    raw = _playfair_raw(text, key)
    return f"{raw}\n(padding removed: {_clean_playfair(raw)})"


_PF_ROW = [i // 5 for i in range(25)]
_PF_COL = [i % 5 for i in range(25)]


def _pf_decode(sq, pairs):
    pos = [0] * 25
    for idx, L in enumerate(sq):
        pos[L] = idx
    out = []
    for a, b in pairs:
        pa, pb = pos[a], pos[b]
        ra, ca, rb, cb = _PF_ROW[pa], _PF_COL[pa], _PF_ROW[pb], _PF_COL[pb]
        if ra == rb:
            out.append(sq[ra * 5 + (ca - 1) % 5])
            out.append(sq[rb * 5 + (cb - 1) % 5])
        elif ca == cb:
            out.append(sq[((ra - 1) % 5) * 5 + ca])
            out.append(sq[((rb - 1) % 5) * 5 + cb])
        else:
            out.append(sq[ra * 5 + cb])
            out.append(sq[rb * 5 + ca])
    return out


def _avg_quad(s):
    get = _quad_table().get
    n = len(s) - 3
    return sum(get(s[i:i + 4], QUAD_FLOOR) for i in range(n)) / n if n > 0 else QUAD_FLOOR


def _verdict(avg):
    if avg > -45:
        return "looks like English"
    if avg > -47:
        return "possible, check it"
    return "probably NOT solved"


def _playfair_anneal(letters, seconds):
    alpha25 = ALPHA.replace("J", "")
    ids = [alpha25.index("I" if c == "J" else c) for c in letters]
    pairs = [(ids[i], ids[i + 1]) for i in range(0, len(ids), 2)]
    get = _quad_table().get
    to_str = lambda v: "".join(alpha25[x] for x in v)

    def fitness(sq):
        s = to_str(_pf_decode(sq, pairs))
        return sum(get(s[i:i + 4], QUAD_FLOOR) for i in range(len(s) - 3))

    rng = random.Random()
    deadline = time.time() + seconds
    best_sq, best_fit = None, float("-inf")
    steps = 120000
    n = len(letters) - 3
    while time.time() < deadline and best_fit < -43 * n:
        sq = list(range(25))
        rng.shuffle(sq)
        cur = fitness(sq)
        for step in range(steps):
            if time.time() > deadline:
                break
            temp = 40.0 * (0.1 ** (step / steps))
            new = sq[:]
            r = rng.random()
            if r < 0.90:
                i, j = rng.sample(range(25), 2)
                new[i], new[j] = new[j], new[i]
            elif r < 0.94:
                a, b = rng.sample(range(5), 2)
                for c in range(5):
                    new[a * 5 + c], new[b * 5 + c] = new[b * 5 + c], new[a * 5 + c]
            elif r < 0.98:
                a, b = rng.sample(range(5), 2)
                for rr in range(5):
                    new[rr * 5 + a], new[rr * 5 + b] = new[rr * 5 + b], new[rr * 5 + a]
            else:
                new = new[::-1]
            f = fitness(new)
            if f > cur or rng.random() < math.exp((f - cur) / temp):
                sq, cur = new, f
                if cur > best_fit:
                    best_fit, best_sq = cur, sq[:]
    return to_str(_pf_decode(best_sq, pairs)), to_str(best_sq)


def playfair_solve(text, seconds=25):
    """Try a keyword dictionary first, then simulated annealing as a long shot."""
    letters = [("I" if c == "J" else c) for c in only_letters(text)]
    if len(letters) % 2:
        raise ValueError("Playfair needs an even number of letters.")
    if len(letters) < 60:
        raise ValueError("Too short to crack without the key (need ~60+ letters).")
    if any(letters[i] == letters[i + 1] for i in range(0, len(letters), 2)):
        raise ValueError("Text contains doubled pairs; it is probably not Playfair.")
    ct = "".join(letters)
    best = (float("-inf"), None, None)
    for word in _wordlist():
        try:
            out = _playfair_raw(ct, word)
        except ValueError:
            continue
        avg = _avg_quad(out)
        if avg > best[0]:
            best = (avg, word, out)
    results = []
    if best[0] > -46:
        results.append((f"dictionary keyword {best[1]} - {_verdict(best[0])}",
                        best[2] + f"\n(padding removed: {_clean_playfair(best[2])})"))
        return results
    plain, square = _playfair_anneal(letters, seconds)
    avg = _avg_quad(plain)
    grid = "/".join(square[i:i + 5] for i in range(0, 25, 5))
    results.append((f"annealing, square {grid} - {_verdict(avg)}",
                    plain + f"\n(padding removed: {_clean_playfair(plain)})"))
    results.append((f"best dictionary word {best[1]} - {_verdict(best[0])}", best[2]))
    return results


def keyword_attack(text, seconds=45):
    """Try ~9000 common words as the key for every keyed cipher and rank by English quadgrams."""
    letters = only_letters(text)
    if len(letters) < 30:
        raise ValueError("Need at least ~30 letters.")
    ciphers = [
        ("Vigenere", vigenere), ("Beaufort", beaufort), ("Autokey", autokey),
        ("Playfair", _playfair_raw), ("Keyword substitution", keyword_sub),
        ("Columnar transposition", columnar),
    ]
    deadline = time.time() + seconds
    found = []
    for word in _wordlist():
        if time.time() > deadline:
            break
        for name, fn in ciphers:
            try:
                out = only_letters(fn(letters, word))
            except Exception:
                continue
            if len(out) == len(letters):
                found.append((_avg_quad(out), name, word, out))
    found.sort(key=lambda r: r[0], reverse=True)
    best_per = {}
    for avg, name, word, out in found:
        best_per.setdefault(name, (avg, word, out))
    ranked = sorted(best_per.items(), key=lambda kv: kv[1][0], reverse=True)
    return [(f"{name}, key {word} - {_verdict(avg)}", out) for name, (avg, word, out) in ranked]


def hill(text, key):
    nums = [int(n) for n in re.findall(r"-?\d+", key)]
    if len(nums) != 4:
        raise ValueError("Enter the 2x2 key as four numbers, e.g. 3 3 2 5")
    a, b, c, d = nums
    det_inv = pow((a * d - b * c) % 26, -1, 26)  # ValueError if not invertible
    inv = [(det_inv * d) % 26, (-det_inv * b) % 26, (-det_inv * c) % 26, (det_inv * a) % 26]
    t = [ord(ch) - 65 for ch in only_letters(text)]
    if len(t) % 2:
        raise ValueError("Hill (2x2) needs an even number of letters.")
    out = []
    for i in range(0, len(t), 2):
        x, y = t[i], t[i + 1]
        out.append(chr((inv[0] * x + inv[1] * y) % 26 + 65))
        out.append(chr((inv[2] * x + inv[3] * y) % 26 + 65))
    return "".join(out)


def keyword_sub(text, key):
    cipher_alpha = keyed_alphabet(key)
    out = []
    for c in text:
        if c.isascii() and c.isalpha():
            p = ALPHA[cipher_alpha.index(c.upper())]
            out.append(p if c.isupper() else p.lower())
        else:
            out.append(c)
    return "".join(out)


def substitution_solve(text, seconds=20):
    """Hill-climbing solver for a random monoalphabetic substitution (quadgram scored)."""
    letters = only_letters(text)
    if len(letters) < 100:
        raise ValueError("Need ~100+ letters (200+ works much better).")
    get = _quad_table().get
    rng = random.Random()
    deadline = time.time() + seconds
    freq_order = sorted(ALPHA, key=lambda c: -letters.count(c))
    eng_order = "ETAOINSHRDLCUMWFGYPBVKJXQZ"
    target = -41 * (len(letters) - 3)

    def fit(mapping):
        s = "".join(mapping[c] for c in letters)
        return sum(get(s[i:i + 4], QUAD_FLOOR) for i in range(len(s) - 3))

    best_map, best_sc, r = None, float("-inf"), 0
    while time.time() < deadline and best_sc < target:
        plain = list(eng_order)
        for _ in range(r * 3):
            i, j = rng.randrange(26), rng.randrange(26)
            plain[i], plain[j] = plain[j], plain[i]
        r += 1
        mapping = dict(zip(freq_order, plain))
        cur = fit(mapping)
        stale = 0
        while stale < 1500 and time.time() < deadline:
            a, b = rng.sample(ALPHA, 2)
            mapping[a], mapping[b] = mapping[b], mapping[a]
            new = fit(mapping)
            if new > cur:
                cur, stale = new, 0
            else:
                mapping[a], mapping[b] = mapping[b], mapping[a]
                stale += 1
        if cur > best_sc:
            best_sc, best_map = cur, dict(mapping)
    out = []
    for c in text:
        if c.isascii() and c.isalpha():
            p = best_map[c.upper()]
            out.append(p if c.isupper() else p.lower())
        else:
            out.append(c)
    return [("best guess - may need manual tweaks", "".join(out))]


# --------------------------------------------------------------------------
# Transposition ciphers
# --------------------------------------------------------------------------
def rail_fence(text, rails):
    n = len(text)
    if rails < 2 or rails >= n:
        raise ValueError("Rails must be at least 2 and less than the text length.")
    pattern, r, d = [], 0, 1
    for _ in range(n):
        pattern.append(r)
        if r == 0:
            d = 1
        elif r == rails - 1:
            d = -1
        r += d
    order = sorted(range(n), key=lambda i: (pattern[i], i))
    out = [""] * n
    for pos, idx in enumerate(order):
        out[idx] = text[pos]
    return "".join(out)


def rail_fence_brute(text):
    res = []
    for r in range(2, min(12, len(text) - 1) + 1):
        res.append((f"{r} rails", rail_fence(text, r)))
    return res


def columnar(text, key):
    key = key.strip()
    cols = len(key)
    if cols < 2:
        raise ValueError("Key needs at least 2 characters (word or digits).")
    n = len(text)
    rows = math.ceil(n / cols)
    full = n % cols or cols
    order = sorted(range(cols), key=lambda j: (key[j].upper(), j))
    lens = [rows if j < full else rows - 1 for j in range(cols)]
    pos, columns = 0, {}
    for j in order:
        columns[j] = text[pos:pos + lens[j]]
        pos += lens[j]
    return "".join(
        columns[j][r] for r in range(rows) for j in range(cols) if r < len(columns[j])
    )


def scytale(text, rows):
    if rows < 2:
        raise ValueError("Need at least 2 rows.")
    return "".join(text[i::rows] for i in range(rows))


def scytale_brute(text):
    return [(f"{d} rows", scytale(text, d)) for d in range(2, min(16, len(text) // 2) + 1)]


def reverse(text):
    return text[::-1]


# --------------------------------------------------------------------------
# Encodings
# --------------------------------------------------------------------------
def b64(text):
    t = text.strip()
    return base64.urlsafe_b64decode(t + "=" * (-len(t) % 4)).decode("utf-8")


def b32(text):
    t = text.strip().upper()
    return base64.b32decode(t + "=" * (-len(t) % 8)).decode("utf-8")


_B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58(text):
    t = text.strip()
    n = 0
    for c in t:
        n = n * 58 + _B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    pad = len(t) - len(t.lstrip("1"))
    return (b"\0" * pad + raw).decode("utf-8")


def b85(text):
    t = text.strip().encode()
    try:
        return base64.b85decode(t).decode("utf-8")
    except Exception:
        return base64.a85decode(t).decode("utf-8")


def hexdec(text):
    clean = re.sub(r"0x|[\s,:\-]", "", text)
    return bytes.fromhex(clean).decode("utf-8")


def binary(text):
    bits = re.sub(r"\s", "", text)
    if set(bits) - {"0", "1"} or len(bits) % 8:
        raise ValueError("Binary must be 0/1 in groups of 8.")
    return bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)).decode("utf-8")


def octal(text):
    return "".join(chr(int(x, 8)) for x in text.split())


def decimal(text):
    nums = re.findall(r"\d+", text)
    if not nums:
        raise ValueError("No numbers found.")
    return "".join(chr(int(n)) for n in nums)


def urldec(text):
    return urllib.parse.unquote_plus(text)


def htmldec(text):
    return html.unescape(text)


MORSE = {
    ".-": "A", "-...": "B", "-.-.": "C", "-..": "D", ".": "E", "..-.": "F",
    "--.": "G", "....": "H", "..": "I", ".---": "J", "-.-": "K", ".-..": "L",
    "--": "M", "-.": "N", "---": "O", ".--.": "P", "--.-": "Q", ".-.": "R",
    "...": "S", "-": "T", "..-": "U", "...-": "V", ".--": "W", "-..-": "X",
    "-.--": "Y", "--..": "Z", "-----": "0", ".----": "1", "..---": "2",
    "...--": "3", "....-": "4", ".....": "5", "-....": "6", "--...": "7",
    "---..": "8", "----.": "9", ".-.-.-": ".", "--..--": ",", "..--..": "?",
    "-.-.--": "!", "-..-.": "/", ".----.": "'", "-....-": "-", "---...": ":",
}


def morse(text):
    t = text.replace("·", ".").replace("•", ".").replace("_", "-")
    t = re.sub(r"[–−—]", "-", t)
    if not set(t) <= set(".- /|\n\t"):
        raise ValueError("Not Morse code.")
    t = re.sub(r"[ \t]{3,}|\n", " / ", t.strip())
    out = []
    for tok in t.split():
        out.append(" " if tok in ("/", "|") else MORSE.get(tok, "?"))
    return re.sub(r" +", " ", "".join(out)).strip()


def a1z26(text):
    nums = re.findall(r"\d+", text)
    if not nums:
        raise ValueError("No numbers found.")
    return "".join(chr(64 + int(n)) if 1 <= int(n) <= 26 else "?" for n in nums)


def bacon(text):
    bits = "".join("0" if c in "aA0" else "1" for c in text if c in "abAB01")
    if len(bits) < 5 or len(bits) % 5:
        raise ValueError("Bacon needs groups of 5 A/B (or 0/1) symbols.")
    out = []
    for i in range(0, len(bits), 5):
        v = int(bits[i:i + 5], 2)
        out.append(chr(65 + v) if v < 26 else "?")
    return "".join(out)


def polybius(text, key=""):
    sq = polybius_square(key)
    d = [int(c) for c in text if c in "12345"]
    if len(d) < 2 or len(d) % 2:
        raise ValueError("Polybius needs pairs of digits 1-5.")
    return "".join(sq[(d[i] - 1) * 5 + d[i + 1] - 1] for i in range(0, len(d), 2))


def tapcode(text):
    groups = [len(g) for g in re.findall(r"\.+", text)]
    if len(groups) < 2 or len(groups) % 2 or max(groups) > 5:
        raise ValueError("Tap code needs pairs of dot groups (1-5 dots each).")
    sq = "ABCDEFGHIJLMNOPQRSTUVWXYZ"  # K shares C's spot
    return "".join(sq[(groups[i] - 1) * 5 + groups[i + 1] - 1] for i in range(0, len(groups), 2))


_KEYPAD = {"2": "ABC", "3": "DEF", "4": "GHI", "5": "JKL", "6": "MNO",
           "7": "PQRS", "8": "TUV", "9": "WXYZ", "0": " "}


def keypad(text):
    out = []
    for tok in text.split():
        if tok[0] not in _KEYPAD or len(set(tok)) != 1:
            raise ValueError("Phone keypad groups must repeat one digit, e.g. 44 33 555.")
        letters = _KEYPAD[tok[0]]
        out.append(letters[(len(tok) - 1) % len(letters)])
    return "".join(out)


_NATO = ("alfa alpha bravo charlie delta echo foxtrot golf hotel india juliett juliet kilo lima mike "
         "november oscar papa quebec romeo sierra tango uniform victor whiskey xray x-ray yankee zulu").split()


def nato(text):
    words = re.findall(r"[A-Za-z\-]+", text.lower())
    if not words or not all(w in _NATO for w in words):
        raise ValueError("Not NATO phonetic words.")
    return "".join(w[0] for w in words).upper()


def leet(text):
    table = str.maketrans({"4": "a", "3": "e", "1": "i", "0": "o", "5": "s",
                           "7": "t", "@": "a", "$": "s", "8": "b", "!": "i"})
    return text.translate(table)


# --------------------------------------------------------------------------
# XOR
# --------------------------------------------------------------------------
def _hex_bytes(text):
    clean = re.sub(r"0x|[^0-9a-fA-F]", "", text)
    return bytes.fromhex(clean)


def xor_single_brute(text):
    data = _hex_bytes(text)
    res = []
    for k in range(256):
        out = bytes(b ^ k for b in data)
        try:
            res.append((f"key 0x{k:02x}", out.decode("utf-8")))
        except UnicodeDecodeError:
            continue
    return res


def xor_repeat(text, key):
    data, k = _hex_bytes(text), key.encode()
    if not k:
        raise ValueError("Key cannot be empty.")
    return bytes(b ^ k[i % len(k)] for i, b in enumerate(data)).decode("utf-8", "replace")



# --------------------------------------------------------------------------
# ENCODERS (the reverse of the decoders above)
# --------------------------------------------------------------------------
def _letter_op(text, fn):
    """Apply fn(index_0_25, position_among_letters) to every letter, keep the rest."""
    out, i = [], 0
    for c in text:
        if c.isascii() and c.isalpha():
            base = 65 if c.isupper() else 97
            out.append(chr(fn(ord(c) - base, i) % 26 + base))
            i += 1
        else:
            out.append(c)
    return "".join(out)


def enc_caesar(text, shift):
    return shift_text(text, shift)


def enc_affine(text, a, b):
    if math.gcd(a, 26) != 1:
        raise ValueError("'a' must be coprime with 26 (1,3,5,7,9,11,15,17,19,21,23,25).")
    return _letter_op(text, lambda p, i: a * p + b)


def enc_vigenere(text, key):
    ks = key_shifts(key)
    return _letter_op(text, lambda p, i: p + ks[i % len(ks)])


def enc_beaufort(text, key):
    ks = key_shifts(key)
    return _letter_op(text, lambda p, i: ks[i % len(ks)] - p)


def enc_gronsfeld(text, digits):
    ds = [int(d) for d in digits if d.isdigit()]
    if not ds:
        raise ValueError("Key must be digits, e.g. 31415.")
    return _letter_op(text, lambda p, i: p + ds[i % len(ds)])


def enc_autokey(text, key):
    stream = key_shifts(key)
    plain = [ord(c.upper()) - 65 for c in text if c.isascii() and c.isalpha()]
    return _letter_op(text, lambda p, i: p + (stream + plain)[i])


def enc_keyword_sub(text, key):
    cipher_alpha = keyed_alphabet(key)
    out = []
    for c in text:
        if c.isascii() and c.isalpha():
            e = cipher_alpha[ord(c.upper()) - 65]
            out.append(e if c.isupper() else e.lower())
        else:
            out.append(c)
    return "".join(out)


def enc_playfair(text, key):
    sq = polybius_square(key)
    t = [("I" if c == "J" else c) for c in only_letters(text)]
    if not t:
        raise ValueError("Enter some letters.")
    pairs, i = [], 0
    while i < len(t):
        a = t[i]
        b = t[i + 1] if i + 1 < len(t) else None
        if b is None or a == b:
            b = "X" if a != "X" else "Q"
            i += 1
        else:
            i += 2
        pairs.append((a, b))
    out = []
    for a, b in pairs:
        ra, ca = divmod(sq.index(a), 5)
        rb, cb = divmod(sq.index(b), 5)
        if ra == rb:
            out += [sq[ra * 5 + (ca + 1) % 5], sq[rb * 5 + (cb + 1) % 5]]
        elif ca == cb:
            out += [sq[((ra + 1) % 5) * 5 + ca], sq[((rb + 1) % 5) * 5 + cb]]
        else:
            out += [sq[ra * 5 + cb], sq[rb * 5 + ca]]
    return "".join(out)


def enc_hill(text, key):
    nums = [int(n) for n in re.findall(r"-?\d+", key)]
    if len(nums) != 4:
        raise ValueError("Enter the 2x2 key as four numbers, e.g. 3 3 2 5")
    a, b, c, d = nums
    if math.gcd((a * d - b * c) % 26, 26) != 1:
        raise ValueError("That key matrix isn't invertible mod 26 - it couldn't be decoded.")
    t = [ord(ch) - 65 for ch in only_letters(text)]
    if len(t) % 2:
        t.append(23)  # pad with X
    out = []
    for i in range(0, len(t), 2):
        x, y = t[i], t[i + 1]
        out.append(chr((a * x + b * y) % 26 + 65))
        out.append(chr((c * x + d * y) % 26 + 65))
    return "".join(out)


def enc_rail_fence(text, rails):
    n = len(text)
    if rails < 2 or rails >= n:
        raise ValueError("Rails must be at least 2 and less than the text length.")
    pattern, r, d = [], 0, 1
    for _ in range(n):
        pattern.append(r)
        if r == 0:
            d = 1
        elif r == rails - 1:
            d = -1
        r += d
    return "".join(text[i] for i in sorted(range(n), key=lambda i: (pattern[i], i)))


def enc_columnar(text, key):
    key = key.strip()
    cols = len(key)
    if cols < 2:
        raise ValueError("Key needs at least 2 characters (word or digits).")
    order = sorted(range(cols), key=lambda j: (key[j].upper(), j))
    return "".join(text[j::cols] for j in order)


def enc_scytale(text, rows):
    n = len(text)
    if rows < 2 or rows >= n:
        raise ValueError("Rows must be at least 2 and less than the text length.")
    ct, pos = [""] * n, 0
    for i in range(rows):
        for k in range(len(range(i, n, rows))):
            ct[i + k * rows] = text[pos]
            pos += 1
    return "".join(ct)


def enc_rot_none(text):
    return text


def enc_b64(text):
    return base64.b64encode(text.encode("utf-8")).decode()


def enc_b32(text):
    return base64.b32encode(text.encode("utf-8")).decode()


def enc_b58(text):
    raw = text.encode("utf-8")
    pad = len(raw) - len(raw.lstrip(b"\0"))
    n, out = int.from_bytes(raw, "big"), ""
    while n:
        n, r = divmod(n, 58)
        out = _B58[r] + out
    return "1" * pad + out


def enc_b85(text):
    return base64.b85encode(text.encode("utf-8")).decode()


def enc_hex(text):
    return text.encode("utf-8").hex()


def enc_binary(text):
    return " ".join(f"{b:08b}" for b in text.encode("utf-8"))


def enc_octal(text):
    return " ".join(f"{b:o}" for b in text.encode("utf-8"))


def enc_decimal(text):
    return " ".join(str(b) for b in text.encode("utf-8"))


def enc_url(text):
    return urllib.parse.quote(text, safe="")


def enc_html(text):
    return "".join(c if ord(c) < 128 else f"&#{ord(c)};" for c in html.escape(text))


_REV_MORSE = {v: k for k, v in MORSE.items()}


def enc_morse(text):
    words = text.upper().split()
    return " / ".join(" ".join(_REV_MORSE[c] for c in w if c in _REV_MORSE) for w in words)


def enc_a1z26(text):
    words = text.upper().split()
    return "  ".join("-".join(str(ord(c) - 64) for c in w if c in ALPHA) for w in words)


def enc_bacon(text):
    return " ".join(f"{ord(c) - 65:05b}".replace("0", "A").replace("1", "B")
                    for c in only_letters(text))


def enc_polybius(text, key=""):
    sq = polybius_square(key)
    out = []
    for c in only_letters(text):
        i = sq.index("I" if c == "J" else c)
        out.append(f"{i // 5 + 1}{i % 5 + 1}")
    return " ".join(out)


def enc_tapcode(text):
    sq = "ABCDEFGHIJLMNOPQRSTUVWXYZ"
    out = []
    for c in only_letters(text):
        i = sq.index("C" if c == "K" else c)
        out.append("." * (i // 5 + 1) + " " + "." * (i % 5 + 1))
    return "   ".join(out)


def enc_keypad(text):
    rev = {ch: d * (k + 1) for d, letters in _KEYPAD.items() for k, ch in enumerate(letters)}
    return " ".join(rev[c] for c in text.upper() if c in rev)


def enc_nato(text):
    names = ("Alfa Bravo Charlie Delta Echo Foxtrot Golf Hotel India Juliett Kilo Lima Mike "
             "November Oscar Papa Quebec Romeo Sierra Tango Uniform Victor Whiskey Xray "
             "Yankee Zulu").split()
    return " ".join(names[ord(c) - 65] for c in only_letters(text))


def enc_leet(text):
    table = str.maketrans("aAeEiIoOsStT", "443311005577")
    return text.translate(table)


def enc_xor_repeat(text, key):
    k = key.encode()
    if not k:
        raise ValueError("Key cannot be empty.")
    return bytes(b ^ k[i % len(k)] for i, b in enumerate(text.encode("utf-8"))).hex()


def enc_xor_byte(text, key):
    if not 0 <= key <= 255:
        raise ValueError("Key must be 0-255.")
    return bytes(b ^ key for b in text.encode("utf-8")).hex()


ENCODERS = [
    ("Caesar", enc_caesar, [("Shift (1-25)", int)], False),
    ("ROT13", rot13, [], False),
    ("ROT47", rot47, [], False),
    ("Atbash", atbash, [], False),
    ("Affine", enc_affine, [("a", int), ("b", int)], False),
    ("Vigenere", enc_vigenere, [("Key", str)], False),
    ("Beaufort", enc_beaufort, [("Key", str)], False),
    ("Gronsfeld (numeric key)", enc_gronsfeld, [("Digits key", str)], False),
    ("Autokey", enc_autokey, [("Key", str)], False),
    ("Playfair", enc_playfair, [("Keyword", str)], False),
    ("Hill 2x2", enc_hill, [("Key as 4 numbers (e.g. 3 3 2 5)", str)], False),
    ("Keyword substitution", enc_keyword_sub, [("Keyword", str)], False),
    ("Rail Fence", enc_rail_fence, [("Rails", int)], False),
    ("Columnar transposition", enc_columnar, [("Key word/digits", str)], False),
    ("Scytale", enc_scytale, [("Rows", int)], False),
    ("Reverse", reverse, [], False),
    ("Base64", enc_b64, [], False),
    ("Base32", enc_b32, [], False),
    ("Base58", enc_b58, [], False),
    ("Base85", enc_b85, [], False),
    ("Hex", enc_hex, [], False),
    ("Binary", enc_binary, [], False),
    ("Octal", enc_octal, [], False),
    ("Decimal ASCII", enc_decimal, [], False),
    ("URL encoding", enc_url, [], False),
    ("HTML entities", enc_html, [], False),
    ("Morse code", enc_morse, [], False),
    ("A1Z26 (1=A, 2=B...)", enc_a1z26, [], False),
    ("Bacon cipher", enc_bacon, [], False),
    ("Polybius square", enc_polybius, [("Keyword (blank for none)", str)], False),
    ("Tap code", enc_tapcode, [], False),
    ("Phone keypad (multi-tap)", enc_keypad, [], False),
    ("NATO phonetic", enc_nato, [], False),
    ("Leetspeak", enc_leet, [], False),
    ("XOR repeating key (hex output)", enc_xor_repeat, [("Key", str)], False),
    ("XOR single byte (hex output)", enc_xor_byte, [("Byte 0-255", int)], False),
]



# --------------------------------------------------------------------------
# PICTURE TOOLS  (steganography: hide / find text inside images; needs Pillow)
# --------------------------------------------------------------------------
_STG_MAGIC = b"STG1"


def _pil():
    try:
        from PIL import Image
        return Image
    except ImportError:
        raise ValueError("Picture tools need Pillow. Install it with:  pip install pillow")


def _open_image(path):
    Image = _pil()
    path = path.strip().strip('"').strip("'")
    if not path:
        raise ValueError("Choose an image file first.")
    try:
        return Image.open(path)
    except Exception as e:
        raise ValueError(f"Can't open that image: {e}")


def _xor_stream(data, password):
    if not password:
        return data
    import hashlib
    key = password.encode("utf-8")
    stream, counter = bytearray(), 0
    while len(stream) < len(data):
        stream += hashlib.sha256(key + counter.to_bytes(4, "big")).digest()
        counter += 1
    return bytes(b ^ k for b, k in zip(data, stream))


def _bits_of(data):
    return [(byte >> (7 - i)) & 1 for byte in data for i in range(8)]


def _bytes_of(bits):
    out = bytearray()
    for i in range(0, len(bits) - 7, 8):
        v = 0
        for b in bits[i:i + 8]:
            v = (v << 1) | b
        out.append(v)
    return bytes(out)


def hide_in_picture(text, image_path, out_path, password=""):
    """Hide text in the lowest bit of each RGB value. Saves a PNG."""
    Image = _pil()
    if not text:
        raise ValueError("Type the message to hide in the Input box first.")
    img = _open_image(image_path).convert("RGB")
    out_path = out_path.strip().strip('"') or "hidden.png"
    if not out_path.lower().endswith(".png"):
        out_path += ".png"
    payload = _xor_stream(text.encode("utf-8"), password)
    header = _STG_MAGIC + bytes([1 if password else 0]) + len(payload).to_bytes(4, "big")
    bits = _bits_of(header + payload)
    data = bytearray(img.tobytes())
    if len(bits) > len(data):
        raise ValueError(
            f"Message too long for this picture. It can hold about {len(data) // 8 - 9} bytes; "
            f"yours is {len(payload)}. Use a bigger picture or a shorter message.")
    for i, b in enumerate(bits):
        data[i] = (data[i] & 0xFE) | b
    Image.frombytes("RGB", img.size, bytes(data)).save(out_path, "PNG")
    return (f"Saved: {out_path}\n"
            f"Hidden {len(payload)} bytes using {100 * len(bits) / len(data):.2f}% of the picture's capacity"
            f"{' (password protected)' if password else ''}.\n"
            "Keep it as PNG - sending it through apps that convert to JPEG destroys the message.")


def reveal_from_picture(text, image_path, password=""):
    """Read a message hidden with hide_in_picture."""
    data = _open_image(image_path).convert("RGB").tobytes()
    head = _bytes_of([b & 1 for b in data[:72]])
    if head[:4] != _STG_MAGIC:
        raise ValueError("No message from this tool found in that picture. "
                         "If it was hidden by another program, try 'Analyze picture'.")
    flag, n = head[4], int.from_bytes(head[5:9], "big")
    if 72 + n * 8 > len(data):
        raise ValueError("The hidden data is damaged (picture was probably edited or compressed).")
    payload = _bytes_of([b & 1 for b in data[72:72 + n * 8]])
    if flag and not password:
        raise ValueError("This message is password protected - enter the password.")
    out = _xor_stream(payload, password if flag else "")
    try:
        return out.decode("utf-8")
    except UnicodeDecodeError:
        raise ValueError("Wrong password, or the data is corrupted.")


def _metadata_lines(img):
    lines = [f"Format {img.format}, mode {img.mode}, size {img.size[0]}x{img.size[1]}"]
    for k, v in img.info.items():
        if isinstance(v, (str, int, float)) and str(v).strip():
            lines.append(f"{k}: {str(v)[:300]}")
    try:
        from PIL import ExifTags
        for tag, v in img.getexif().items():
            lines.append(f"EXIF {ExifTags.TAGS.get(tag, tag)}: {str(v)[:200]}")
    except Exception:
        pass
    return lines


def picture_info(text, image_path):
    return "\n".join(_metadata_lines(_open_image(image_path)))


def analyze_picture(text, image_path):
    """Look for hidden text in common LSB layouts (for pictures from other tools / CTFs)."""
    img = _open_image(image_path)
    meta = _metadata_lines(img)
    rgba = img.convert("RGBA")
    w, h = rgba.size
    bands = dict(zip("RGBA", (b.tobytes() for b in rgba.split())))
    has_alpha = img.mode in ("RGBA", "LA", "PA") or "transparency" in img.info
    npx = min(w * h, 16000)
    combos = ["RGB", "R", "G", "B", "BGR"] + (["A", "RGBA"] if has_alpha else [])
    results = []
    # Our own format first
    try:
        msg = reveal_from_picture("", image_path, "")
        results.append(("hidden by this tool", msg))
    except ValueError as e:
        if "password" in str(e):
            results.append(("hidden by this tool", "Password protected - use 'Reveal text' with the password."))
    for combo in combos:
        seq = bytearray()
        for p in range(npx):
            for c in combo:
                seq.append(bands[c][p])
        for bit in (0, 1, 2):
            plane = [(v >> bit) & 1 for v in seq]
            for order in ("msb", "lsb"):
                raw = bytearray()
                for i in range(0, min(len(plane), 8000 * 8) - 7, 8):
                    chunk = plane[i:i + 8]
                    if order == "lsb":
                        chunk = chunk[::-1]
                    v = 0
                    for b in chunk:
                        v = (v << 1) | b
                    raw.append(v)
                run = bytearray()
                for byte in raw[:2000]:
                    if 32 <= byte < 127 or byte in (9, 10, 13):
                        run.append(byte)
                    else:
                        break
                text_out = run.decode("latin-1")
                words = re.findall(r"[A-Za-z]{3,}", text_out)
                if len(run) >= 8 and len(words) >= 2:
                    results.append((f"channels {combo}, bit {bit}, {order}", text_out[:400]))
    results.sort(key=lambda r: score(r[1]), reverse=True)
    results = results[:6]
    if not results:
        results.append(("no readable LSB text found",
                        "Nothing obvious in the common LSB layouts.\nIt may use a different method "
                        "(password, DCT/JPEG, appended data) or only contain metadata."))
    results.append(("picture info", "\n".join(meta)))
    return results


PICTURE = [
    ("Hide text in a picture (LSB, saves PNG)", hide_in_picture,
     [("Image file (cover picture)", str), ("Save as (PNG)", str), ("Password (optional)", str)], False),
    ("Reveal text from a picture", reveal_from_picture,
     [("Image file", str), ("Password (if any)", str)], False),
    ("Analyze picture for hidden text (no key)", analyze_picture, [("Image file", str)], False),
    ("Picture info / metadata", picture_info, [("Image file", str)], False),
]


# --------------------------------------------------------------------------
# RAW METADATA SCANNER  (pictures, videos, or any file; no extra libraries)
# --------------------------------------------------------------------------
_TIFF_SIZES = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 6: 1, 7: 1, 8: 2, 9: 4, 10: 8, 11: 4, 12: 8, 13: 4, 16: 8}

_EXIF_TAGS = {
    0x0100: "ImageWidth", 0x0101: "ImageLength", 0x010e: "ImageDescription", 0x010f: "Make",
    0x0110: "Model", 0x0112: "Orientation", 0x011a: "XResolution", 0x011b: "YResolution",
    0x0128: "ResolutionUnit", 0x0131: "Software", 0x0132: "DateTime", 0x013b: "Artist",
    0x013c: "HostComputer", 0x0201: "ThumbnailOffset", 0x0202: "ThumbnailLength", 0x8298: "Copyright",
    0x829a: "ExposureTime", 0x829d: "FNumber", 0x8769: "ExifIFD", 0x8822: "ExposureProgram",
    0x8825: "GPSInfo", 0x8827: "ISO", 0x9000: "ExifVersion", 0x9003: "DateTimeOriginal",
    0x9004: "DateTimeDigitized", 0x9010: "OffsetTime", 0x9011: "OffsetTimeOriginal",
    0x9201: "ShutterSpeedValue", 0x9202: "ApertureValue", 0x9204: "ExposureBias",
    0x9207: "MeteringMode", 0x9209: "Flash", 0x920a: "FocalLength", 0x927c: "MakerNote",
    0x9286: "UserComment", 0xa001: "ColorSpace", 0xa002: "PixelXDimension", 0xa003: "PixelYDimension",
    0xa005: "InteropIFD", 0xa401: "CustomRendered", 0xa402: "ExposureMode", 0xa403: "WhiteBalance",
    0xa405: "FocalLengthIn35mm", 0xa420: "ImageUniqueID", 0xa430: "CameraOwnerName",
    0xa431: "BodySerialNumber", 0xa432: "LensSpecification", 0xa433: "LensMake",
    0xa434: "LensModel", 0xa435: "LensSerialNumber", 0xc4a5: "PrintIM", 0x02bc: "XMP",
}
_GPS_TAGS = {
    0: "GPSVersionID", 1: "GPSLatitudeRef", 2: "GPSLatitude", 3: "GPSLongitudeRef", 4: "GPSLongitude",
    5: "GPSAltitudeRef", 6: "GPSAltitude", 7: "GPSTimeStamp", 8: "GPSSatellites", 12: "GPSSpeedRef",
    13: "GPSSpeed", 16: "GPSImgDirectionRef", 17: "GPSImgDirection", 18: "GPSMapDatum",
    29: "GPSDateStamp", 31: "GPSHorizontalError",
}
_IPTC_NAMES = {5: "ObjectName", 25: "Keywords", 55: "DateCreated", 80: "By-line", 85: "By-lineTitle",
               90: "City", 92: "Sub-location", 95: "Province/State", 101: "Country", 105: "Headline",
               110: "Credit", 115: "Source", 116: "CopyrightNotice", 120: "Caption/Abstract",
               122: "Writer/Editor"}
_FACT_ORDER = ["Type", "Dimensions", "Created", "Modified", "Duration", "Device", "Lens", "Software / encoder",
               "GPS", "Owner / author / copyright", "Serial numbers / IDs", "Codecs", "Comments / titles",
               "Hidden or appended data", "Embedded files"]


class _Report:
    def __init__(self, limit=1200):
        self.lines, self.facts, self.limit = [], {}, limit

    def add(self, text="", indent=0):
        if len(self.lines) < self.limit:
            self.lines.append("  " * indent + text)
        elif len(self.lines) == self.limit:
            self.lines.append("... (output truncated)")

    def head(self, title):
        self.add()
        self.add(f"=== {title} ===")

    def fact(self, key, value):
        value = str(value).strip()
        if value and value not in self.facts.setdefault(key, []):
            self.facts[key].append(value)


def _show(value, n=240):
    s = value.decode("utf-8", "replace") if isinstance(value, (bytes, bytearray)) else str(value)
    s = "".join(ch if ch.isprintable() or ch in "\n\t" else "." for ch in s)
    return s if len(s) <= n else s[:n] + f"... (+{len(s) - n} chars)"


def _hex_preview(b, n=24):
    return " ".join(f"{x:02x}" for x in b[:n]) + (" ..." if len(b) > n else "")


def _fmt_size(n):
    for unit in ("bytes", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n} bytes" if unit == "bytes" else f"{n:.1f} {unit}"
        n /= 1024


def _entropy(data):
    if not data:
        return 0.0
    counts = Counter(data)
    n = len(data)
    return -sum(c / n * math.log2(c / n) for c in counts.values())


def _mac_time(secs):
    if not secs:
        return "not set"
    try:
        return (datetime.datetime(1904, 1, 1) + datetime.timedelta(seconds=secs)).strftime("%Y-%m-%d %H:%M:%S UTC")
    except (OverflowError, ValueError):
        return f"invalid ({secs})"


def _detect_type(head):
    if head[:3] == b"\xff\xd8\xff":
        return "JPEG"
    if head[:8] == b"\x89PNG\r\n\x1a\n":
        return "PNG"
    if head[:6] in (b"GIF87a", b"GIF89a"):
        return "GIF"
    if head[:4] == b"RIFF" and head[8:12] == b"WEBP":
        return "WEBP"
    if head[:4] == b"RIFF":
        return "RIFF:" + head[8:12].decode("latin-1").strip()
    if head[:4] in (b"II*\x00", b"MM\x00*"):
        return "TIFF"
    if head[4:8] == b"ftyp":
        return "ISOBMFF"
    if head[:4] == b"\x1a\x45\xdf\xa3":
        return "MATROSKA"
    if head[:2] == b"BM":
        return "BMP"
    if head[:4] == b"OggS":
        return "OGG"
    if head[:3] == b"FLV":
        return "FLV"
    if head[:5] == b"%PDF-":
        return "PDF"
    if head[:4] == b"PK\x03\x04":
        return "ZIP"
    if head[:3] == b"ID3":
        return "MP3"
    return "UNKNOWN"


# ---- EXIF / TIFF ---------------------------------------------------------
def _tiff_value(e, typ, cnt, raw):
    try:
        if typ == 2:
            return raw.split(b"\0")[0].decode("utf-8", "replace")
        if typ in (1, 6):
            vals = list(raw) if typ == 1 else list(struct.unpack(f"{len(raw)}b", raw))
        elif typ == 3:
            vals = list(struct.unpack(e + f"{cnt}H", raw[:cnt * 2]))
        elif typ == 4:
            vals = list(struct.unpack(e + f"{cnt}I", raw[:cnt * 4]))
        elif typ in (5, 10):
            u = struct.unpack(e + f"{cnt * 2}{'I' if typ == 5 else 'i'}", raw[:cnt * 8])
            vals = [round(u[i] / u[i + 1], 5) if u[i + 1] else 0 for i in range(0, len(u), 2)]
        elif typ == 8:
            vals = list(struct.unpack(e + f"{cnt}h", raw[:cnt * 2]))
        elif typ == 9:
            vals = list(struct.unpack(e + f"{cnt}i", raw[:cnt * 4]))
        elif typ == 11:
            vals = [round(x, 5) for x in struct.unpack(e + f"{cnt}f", raw[:cnt * 4])]
        elif typ == 12:
            vals = [round(x, 5) for x in struct.unpack(e + f"{cnt}d", raw[:cnt * 8])]
        else:
            return bytes(raw)
        return vals[0] if len(vals) == 1 else vals
    except struct.error:
        return bytes(raw)


def _dms(v):
    if isinstance(v, list) and len(v) == 3:
        return v[0] + v[1] / 60 + v[2] / 3600
    return None


def _parse_tiff(rep, data, indent=1):
    if len(data) < 8:
        return
    e = "<" if data[:2] == b"II" else ">" if data[:2] == b"MM" else None
    if e is None:
        rep.add("(not a valid TIFF/EXIF header)", indent)
        return
    seen, gps, tags = set(), {}, {}

    def read_ifd(off, names, title):
        if off in seen or off < 8 or off + 2 > len(data):
            return
        seen.add(off)
        n = struct.unpack(e + "H", data[off:off + 2])[0]
        rep.add(f"[{title}]  ({n} entries)", indent)
        for i in range(min(n, 400)):
            p = off + 2 + i * 12
            if p + 12 > len(data):
                break
            tag, typ, cnt = struct.unpack(e + "HHI", data[p:p + 8])
            size = _TIFF_SIZES.get(typ, 1) * cnt
            if size <= 4:
                raw = data[p + 8:p + 8 + size]
            else:
                ptr = struct.unpack(e + "I", data[p + 8:p + 12])[0]
                raw = data[ptr:ptr + size]
                if len(raw) < size:
                    rep.add(f"{names.get(tag, hex(tag))}: (data points outside the block)", indent + 1)
                    continue
            name = names.get(tag, f"0x{tag:04x}")
            val = _tiff_value(e, typ, cnt, raw)
            if tag in (0x8769, 0x8825, 0xa005) and names is _EXIF_TAGS or (tag == 0x8825 and names is _EXIF_TAGS):
                sub = val if isinstance(val, int) else 0
                read_ifd(sub, _GPS_TAGS if tag == 0x8825 else _EXIF_TAGS,
                         {0x8769: "Exif sub-IFD", 0x8825: "GPS IFD", 0xa005: "Interoperability IFD"}[tag])
                continue
            if tag == 0x927c:
                rep.add(f"MakerNote: {len(raw)} bytes  start: {_show(raw[:20], 30)!r}  hex: {_hex_preview(raw, 16)}", indent + 1)
                rep.fact("Embedded files", "MakerNote block (manufacturer-specific data)")
                continue
            if tag == 0x9286 and isinstance(val, list) and all(isinstance(x, int) for x in val):
                val = bytes(x & 255 for x in val)
            if tag == 0x9286 and isinstance(val, bytes):
                val = val[8:].decode("utf-8", "replace").strip("\0 ") or val
            if isinstance(val, list) and len(val) > 12:
                val = val[:12] + [f"... {len(val)} values"]
            if isinstance(val, bytes):
                val = f"<{len(val)} bytes> {_hex_preview(val, 16)}"
            rep.add(f"{name}: {_show(val)}", indent + 1)
            if names is _GPS_TAGS:
                gps[tag] = val
            else:
                tags[tag] = val
        nxt = struct.unpack(e + "I", data[off + 2 + n * 12:off + 6 + n * 12])[0] if off + 6 + n * 12 <= len(data) else 0
        return nxt

    nxt = read_ifd(struct.unpack(e + "I", data[4:8])[0], _EXIF_TAGS, "IFD0 (main image)")
    if nxt:
        read_ifd(nxt, _EXIF_TAGS, "IFD1 (thumbnail)")
        rep.fact("Embedded files", "EXIF thumbnail image")
    for tag, key in ((0x010f, "Make"), (0x0110, "Model")):
        if tag in tags:
            rep.fact("Device", tags[tag]) if False else rep.facts.setdefault("_" + key, []).append(str(tags[tag]))
    for tag, key in ((0x0131, "Software / encoder"), (0x013c, "Software / encoder"), (0x0132, "Modified"),
                     (0x9003, "Created"), (0x013b, "Owner / author / copyright"), (0x8298, "Owner / author / copyright"),
                     (0xa430, "Owner / author / copyright"), (0xa431, "Serial numbers / IDs"),
                     (0xa435, "Serial numbers / IDs"), (0xa420, "Serial numbers / IDs"),
                     (0xa434, "Lens"), (0x010e, "Comments / titles"), (0x9286, "Comments / titles")):
        if tag in tags and tags[tag] not in ("", None):
            rep.fact(key, _show(tags[tag], 120))
    if 0xa002 in tags and 0xa003 in tags:
        rep.fact("Dimensions", f"{tags[0xa002]} x {tags[0xa003]}")
    lat, lon = _dms(gps.get(2)), _dms(gps.get(4))
    if lat is not None and lon is not None:
        lat *= -1 if str(gps.get(1, "N")).upper().startswith("S") else 1
        lon *= -1 if str(gps.get(3, "E")).upper().startswith("W") else 1
        extra = f", altitude {gps[6]} m" if isinstance(gps.get(6), (int, float)) else ""
        rep.fact("GPS", f"{lat:.6f}, {lon:.6f}{extra}  ->  https://maps.google.com/?q={lat:.6f},{lon:.6f}")


# ---- XMP / IPTC ----------------------------------------------------------
def _scan_xmp(rep, blob, indent=1):
    m = re.search(rb"<x:xmpmeta.*?</x:xmpmeta>", blob, re.S) or re.search(rb"<\?xpacket.*", blob, re.S)
    text = (m.group() if m else blob).decode("utf-8", "replace")
    rep.add(f"XMP packet, {len(text)} characters:", indent)
    for line in _show(re.sub(r"\s*\n\s*", "\n", text), 3500).split("\n")[:60]:
        rep.add(line, indent + 1)
    for pat, key in ((r'CreatorTool="([^"]+)"', "Software / encoder"), (r"<xmp:CreatorTool>([^<]+)<", "Software / encoder"),
                     (r'DocumentID="([^"]+)"', "Serial numbers / IDs"), (r'InstanceID="([^"]+)"', "Serial numbers / IDs"),
                     (r'CreateDate="([^"]+)"', "Created"), (r'ModifyDate="([^"]+)"', "Modified")):
        mm = re.search(pat, text)
        if mm:
            rep.fact(key, mm.group(1))


def _scan_iptc(rep, seg, indent=1):
    i = 0
    while i + 12 < len(seg):
        if seg[i:i + 4] != b"8BIM":
            break
        rid = struct.unpack(">H", seg[i + 4:i + 6])[0]
        nlen = seg[i + 6]
        p = i + 7 + nlen + ((nlen + 1) % 2)
        size = struct.unpack(">I", seg[p:p + 4])[0]
        block = seg[p + 4:p + 4 + size]
        if rid == 0x0404:
            rep.add("IPTC/IIM records:", indent)
            q = 0
            while q + 5 <= len(block) and block[q] == 0x1C:
                rec, ds, ln = block[q + 1], block[q + 2], struct.unpack(">H", block[q + 3:q + 5])[0]
                val = block[q + 5:q + 5 + ln].decode("utf-8", "replace")
                if rec == 2:
                    rep.add(f"{_IPTC_NAMES.get(ds, f'dataset {ds}')}: {_show(val)}", indent + 1)
                    if ds in (80, 116):
                        rep.fact("Owner / author / copyright", val)
                    if ds in (5, 105, 120):
                        rep.fact("Comments / titles", val)
                q += 5 + ln
        else:
            rep.add(f"Photoshop resource 0x{rid:04x}: {size} bytes", indent)
        i = p + 4 + size + (size % 2)


def _trailing(rep, data_len, end, label, peek=None):
    if end < data_len:
        n = data_len - end
        rep.add(f"!! {n} bytes of data AFTER the {label} (offset {end}) - not part of the picture/video itself", 1)
        if peek:
            rep.add(f"starts with: {_hex_preview(peek, 24)}   text: {_show(peek[:60], 60)!r}", 2)
        rep.fact("Hidden or appended data", f"{n} bytes after {label} at offset {end}")


# ---- JPEG ----------------------------------------------------------------
def _scan_jpeg(path, rep):
    with open(path, "rb") as f:
        data = f.read(200 * 1024 * 1024)
    n, i, eoi = len(data), 2, None
    names = {0xC0: "SOF0 baseline", 0xC1: "SOF1 extended", 0xC2: "SOF2 progressive", 0xC4: "DHT huffman tables",
             0xDB: "DQT quantization", 0xDD: "DRI", 0xDA: "SOS image data", 0xFE: "COM comment"}
    rep.head("JPEG STRUCTURE")
    rep.add("SOI (start of image) at 0")
    while i < n - 1:
        if data[i] != 0xFF:
            i += 1
            continue
        while i < n and data[i] == 0xFF:
            i += 1
        if i >= n:
            break
        m = data[i]
        i += 1
        if m == 0xD9:
            eoi = i
            rep.add(f"EOI (end of image) at {i - 2}")
            break
        if m == 0x00 or m == 0x01 or 0xD0 <= m <= 0xD8:
            continue
        if i + 2 > n:
            break
        L = struct.unpack(">H", data[i:i + 2])[0]
        seg, start = data[i + 2:i + L], i - 2
        label = names.get(m, f"APP{m - 0xE0}" if 0xE0 <= m <= 0xEF else f"0x{m:02X}")
        rep.add(f"{label}  offset {start}, {L + 2} bytes")
        if m in (0xC0, 0xC1, 0xC2) and len(seg) >= 6:
            h, w = struct.unpack(">HH", seg[1:5])
            rep.add(f"{w} x {h} pixels, {seg[0]}-bit, {seg[5]} components", 1)
            rep.fact("Dimensions", f"{w} x {h}")
        elif m == 0xE0 and seg[:5] == b"JFIF\0":
            rep.add(f"JFIF v{seg[5]}.{seg[6]:02d}, density {struct.unpack('>HH', seg[8:12])} units={seg[7]}", 1)
        elif m == 0xE1 and seg[:6] == b"Exif\0\0":
            _parse_tiff(rep, seg[6:], 1)
        elif m == 0xE1 and seg[:29].startswith(b"http://ns.adobe.com/xap/1.0/"):
            _scan_xmp(rep, seg[29:], 1)
        elif m == 0xE1:
            rep.add(f"unknown APP1: {_show(seg[:40], 40)!r}", 1)
        elif m == 0xE2 and seg[:12] == b"ICC_PROFILE\0":
            mm = re.search(rb"[ -~]{8,}", seg[130:])
            rep.add(f"ICC colour profile, colour space {seg[30:34].decode('latin-1')!r}" +
                    (f", name {mm.group().decode()!r}" if mm else ""), 1)
        elif m == 0xE2 and seg[:4] == b"MPF\0":
            rep.add("Multi-Picture Format (extra images may follow the main picture)", 1)
        elif m == 0xED and seg[:13] == b"Photoshop 3.0":
            _scan_iptc(rep, seg[14:], 1)
        elif m == 0xEE and seg[:5] == b"Adobe":
            rep.add("Adobe colour-transform marker", 1)
            rep.fact("Software / encoder", "Adobe-processed")
        elif m == 0xFE:
            txt = _show(seg, 400)
            rep.add(f"comment: {txt!r}", 1)
            rep.fact("Comments / titles", txt)
        elif 0xE0 <= m <= 0xEF:
            rep.add(f"data: {_show(seg[:40], 40)!r}", 1)
        if m == 0xDA:
            i += L
            while i < n - 1:
                if data[i] == 0xFF and data[i + 1] != 0x00 and not (0xD0 <= data[i + 1] <= 0xD7):
                    break
                i += 1
            continue
        i += L
    if eoi is not None:
        _trailing(rep, n, eoi, "JPEG end marker", data[eoi:eoi + 64])
    else:
        rep.add("!! No EOI marker found - file may be truncated or damaged", 1)


# ---- PNG -----------------------------------------------------------------
def _scan_png(path, size, rep):
    rep.head("PNG CHUNKS")
    colors = {0: "grayscale", 2: "RGB", 3: "palette", 4: "gray+alpha", 6: "RGBA"}
    std = {b"IHDR", b"PLTE", b"IDAT", b"IEND", b"tRNS", b"gAMA", b"cHRM", b"sRGB", b"iCCP", b"sBIT", b"bKGD",
           b"hIST", b"pHYs", b"sPLT", b"tIME", b"tEXt", b"zTXt", b"iTXt", b"eXIf", b"acTL", b"fcTL", b"fdAT"}
    with open(path, "rb") as f:
        f.seek(8)
        end, idat, count = 8, 0, 0
        while True:
            hdr = f.read(8)
            if len(hdr) < 8:
                break
            ln, typ = struct.unpack(">I4s", hdr)
            pos = f.tell() - 8
            if ln > size:
                rep.add(f"!! chunk {typ!r} at {pos} claims {ln} bytes - corrupt", 1)
                break
            body = f.read(ln) if (ln < 8_000_000 and typ != b"IDAT") else (f.seek(ln, 1) and b"")
            f.read(4)
            end = f.tell()
            name = typ.decode("latin-1")
            if typ == b"IDAT":
                idat += ln
            else:
                if idat:
                    rep.add(f"IDAT (pixel data) {_fmt_size(idat)} total", 1)
                    idat = 0
                rep.add(f"{name}  offset {pos}, {ln} bytes" + ("   <-- NON-STANDARD private chunk" if typ not in std else ""), 1)
            count += 1
            if typ == b"IHDR":
                w, h, bd, ct, _, _, il = struct.unpack(">IIBBBBB", body[:13])
                rep.add(f"{w} x {h}, {bd}-bit {colors.get(ct, ct)}{', interlaced' if il else ''}", 2)
                rep.fact("Dimensions", f"{w} x {h}")
            elif typ == b"tEXt":
                k, _, v = body.partition(b"\0")
                rep.add(f"{k.decode('latin-1')}: {_show(v)}", 2)
                rep.fact("Comments / titles", f"{k.decode('latin-1')}: {_show(v, 100)}")
            elif typ == b"zTXt":
                k, _, v = body.partition(b"\0")
                try:
                    ztxt = _show(zlib.decompress(v[1:]))
                    rep.add(f"{k.decode('latin-1')}: {ztxt}", 2)
                    rep.fact("Comments / titles", f"{k.decode('latin-1')}: {_show(ztxt, 100)}")
                except zlib.error:
                    rep.add(f"{k.decode('latin-1')}: (could not decompress)", 2)
            elif typ == b"iTXt":
                k, _, rest = body.partition(b"\0")
                comp, rest = rest[0:1], rest[2:]
                _lang, _, rest = rest.partition(b"\0")
                _tr, _, v = rest.partition(b"\0")
                if comp == b"\x01":
                    try:
                        v = zlib.decompress(v)
                    except zlib.error:
                        pass
                if k == b"XML:com.adobe.xmp":
                    _scan_xmp(rep, v, 2)
                else:
                    rep.add(f"{k.decode('latin-1')}: {_show(v)}", 2)
                    rep.fact("Comments / titles", f"{k.decode('latin-1')}: {_show(v, 100)}")
            elif typ == b"eXIf":
                _parse_tiff(rep, body, 2)
            elif typ == b"tIME" and len(body) == 7:
                y, mo, d, hh, mi, ss = struct.unpack(">HBBBBB", body)
                rep.add(f"last modified {y:04d}-{mo:02d}-{d:02d} {hh:02d}:{mi:02d}:{ss:02d}", 2)
                rep.fact("Modified", f"{y:04d}-{mo:02d}-{d:02d} {hh:02d}:{mi:02d}:{ss:02d}")
            elif typ == b"pHYs" and len(body) == 9:
                x, y, u = struct.unpack(">IIB", body)
                rep.add(f"{x} x {y} pixels per {'metre' if u else 'unit'}", 2)
            elif typ == b"iCCP":
                icc_name = body.split(b"\0")[0].decode("latin-1")
                rep.add(f"ICC profile {icc_name!r}", 2)
            elif typ not in std:
                rep.add(f"data: {_hex_preview(body, 20)}   text: {_show(body[:40], 40)!r}", 2)
                rep.fact("Hidden or appended data", f"private chunk '{name}' ({ln} bytes)")
            if typ == b"IEND":
                break
            if count > 2000:
                rep.add("... more chunks", 1)
                break
        if idat:
            rep.add(f"IDAT (pixel data) {_fmt_size(idat)} total", 1)
        f.seek(end)
        tail = f.read(64)
    _trailing(rep, size, end, "IEND chunk", tail)


# ---- GIF -----------------------------------------------------------------
def _scan_gif(path, size, rep):
    rep.head("GIF STRUCTURE")
    with open(path, "rb") as f:
        data = f.read(100 * 1024 * 1024)
    w, h, flags = struct.unpack("<HHB", data[6:11])
    rep.add(f"{data[:6].decode()}  {w} x {h}, global palette: {'yes' if flags & 0x80 else 'no'}")
    rep.fact("Dimensions", f"{w} x {h}")
    i = 13 + (3 * (2 << (flags & 7)) if flags & 0x80 else 0)
    frames = 0
    end = i
    while i < len(data):
        b = data[i]
        if b == 0x3B:
            end = i + 1
            rep.add(f"Trailer at {i}; {frames} frame(s)")
            break
        if b == 0x21:
            label = data[i + 1]
            i += 2
            blocks = []
            while i < len(data) and data[i] != 0:
                blocks.append(data[i + 1:i + 1 + data[i]])
                i += 1 + data[i]
            i += 1
            kind = {0xF9: "Graphic Control", 0xFE: "Comment", 0xFF: "Application", 0x01: "Plain Text"}.get(label, f"0x{label:02x}")
            if label == 0xFE:
                txt = _show(b"".join(blocks))
                rep.add(f"Comment extension: {txt!r}", 1)
                rep.fact("Comments / titles", txt)
            elif label == 0xFF and blocks:
                app = blocks[0]
                rep.add(f"Application extension: {_show(app)!r}", 1)
                if app.startswith(b"XMP"):
                    _scan_xmp(rep, b"".join(blocks[1:]), 2)
            elif label == 0x01:
                rep.add(f"Plain text extension: {_show(b''.join(blocks[1:]))!r}", 1)
            elif label != 0xF9:
                rep.add(f"{kind} extension", 1)
        elif b == 0x2C:
            frames += 1
            f2 = data[i + 9]
            i += 10 + (3 * (2 << (f2 & 7)) if f2 & 0x80 else 0) + 1
            while i < len(data) and data[i] != 0:
                i += 1 + data[i]
            i += 1
        else:
            rep.add(f"!! unexpected byte 0x{b:02x} at {i}")
            break
    else:
        end = len(data)
    _trailing(rep, len(data), end, "GIF trailer", data[end:end + 64])


# ---- RIFF (WebP / AVI / WAV) ---------------------------------------------
def _riff_handle(rep, cid, body, indent):
    if cid == b"EXIF":
        _parse_tiff(rep, body[6:] if body[:6] == b"Exif\0\0" else body, indent)
    elif cid == b"XMP ":
        _scan_xmp(rep, body, indent)
    elif cid == b"LIST":
        ltype = body[:4].decode("latin-1")
        rep.add(f"list type {ltype!r}", indent)
        p = 4
        while p + 8 <= len(body):
            sid, sl = struct.unpack("<4sI", body[p:p + 8])
            sub = body[p + 8:p + 8 + sl]
            if ltype == "INFO":
                val = _show(sub.split(b"\0")[0])
                rep.add(f"{sid.decode('latin-1')}: {val}", indent + 1)
                rep.fact("Comments / titles", f"{sid.decode('latin-1')}: {val}")
            else:
                rep.add(f"{sid.decode('latin-1')}  {sl} bytes", indent + 1)
                _riff_handle(rep, sid, sub, indent + 2)
            p += 8 + sl + (sl % 2)
    elif cid == b"avih" and len(body) >= 40:
        us, _, _, _, frames, _, streams, _, w, h = struct.unpack("<10I", body[:40])
        rep.add(f"{w} x {h}, {frames} frames, {streams} streams, {us} microseconds/frame", indent)
        rep.fact("Dimensions", f"{w} x {h}")
        if us:
            rep.fact("Duration", f"{frames * us / 1e6:.2f} s")
    elif cid == b"strh" and len(body) >= 8:
        stype, handler = body[:4].decode("latin-1"), body[4:8].decode("latin-1").strip("\0")
        rep.add(f"stream type {stype!r}, handler {handler!r}", indent)
        rep.fact("Codecs", f"{stype}: {handler}")
    elif cid == b"strf" and len(body) >= 20 and body[:4] == b"(\0\0\0":
        w, h = struct.unpack("<ii", body[4:12])
        rep.add(f"video format {w} x {abs(h)}, compression {body[16:20].decode('latin-1')!r}", indent)
    elif cid == b"VP8X" and len(body) >= 10:
        w = int.from_bytes(body[4:7], "little") + 1
        h = int.from_bytes(body[7:10], "little") + 1
        rep.add(f"canvas {w} x {h}, flags 0x{body[0]:02x}", indent)
        rep.fact("Dimensions", f"{w} x {h}")


def _scan_riff(path, size, rep):
    rep.head("RIFF CHUNKS")
    with open(path, "rb") as f:
        head = f.read(12)
        rep.add(f"RIFF form type {head[8:12].decode('latin-1')!r}, declared size {struct.unpack('<I', head[4:8])[0]}")
        pos, end = 12, 12
        while pos + 8 <= size:
            f.seek(pos)
            cid, ln = struct.unpack("<4sI", f.read(8))
            name = cid.decode("latin-1")
            rep.add(f"{name}  offset {pos}, {ln} bytes", 1)
            body = f.read(min(ln, 4_000_000))
            _riff_handle(rep, cid, body, 2)
            pos += 8 + ln + (ln % 2)
            end = min(pos, size)
            if pos > size + 16:
                break
    _trailing(rep, size, end, "last RIFF chunk")


# ---- MP4 / MOV / HEIC (ISO base media) -----------------------------------
_TOP_ATOMS = {"ftyp", "moov", "mdat", "free", "skip", "wide", "moof", "mfra", "uuid", "pnot", "meta",
              "styp", "sidx", "junk", "udta", "pdin", "emsg", "prft", "ssix", "ipmd"}
_BOX_CONTAINERS = {"moov", "trak", "mdia", "minf", "stbl", "udta", "edts", "dinf", "mvex", "moof", "traf",
                   "ilst", "meta", "iprp", "ipco", "sinf", "schi"}


def _scan_bmff(path, size, rep):
    rep.head("MP4 / MOV ATOM TREE")
    state = {"boxes": 0, "handler": ""}
    with open(path, "rb") as f:
        end = _walk_boxes(f, 0, size, 0, rep, state, size)
        tail = b""
        if end < size:
            f.seek(end)
            tail = f.read(64)
    _trailing(rep, size, end, "last top-level atom", tail)


def _walk_boxes(f, start, end, depth, rep, st, total):
    pos = start
    while pos + 8 <= end:
        f.seek(pos)
        raw = f.read(8)
        size, typ = struct.unpack(">I4s", raw)
        hl = 8
        if size == 1:
            size, hl = struct.unpack(">Q", f.read(8))[0], 16
        elif size == 0:
            size = end - pos
        name = typ.decode("latin-1")
        valid_name = all(32 <= c < 127 or c == 0xA9 for c in typ)
        if size < hl or not valid_name or (depth == 0 and name not in _TOP_ATOMS):
            rep.add(f"!! data at offset {pos} is not a valid atom (type {typ!r}, size {size}) - "
                    "treating the rest of the file as trailing data", depth + 1)
            return pos
        if pos + size > end:
            rep.add(f"!! atom '{name}' claims {size} bytes but only {end - pos} remain (file truncated?)", depth + 1)
            size = end - pos
        st["boxes"] += 1
        if st["boxes"] > 1500:
            rep.add("... more atoms", depth + 1)
            return end
        rep.add(f"{name}  offset {pos}, {size} bytes", depth + 1)
        body_start, body_end = pos + hl, pos + size
        body = lambda n=4096: (f.seek(body_start), f.read(min(n, body_end - body_start)))[1]
        ind = depth + 2
        if name == "ftyp":
            b = body()
            brands = [b[i:i + 4].decode("latin-1") for i in range(8, len(b), 4)]
            rep.add(f"major brand {b[:4].decode('latin-1')!r}, compatible: {', '.join(brands)}", ind)
            rep.fact("Type", f"MP4/MOV family, brand {b[:4].decode('latin-1').strip()}")
        elif name == "mvhd":
            b = body(120)
            v = b[0]
            if v == 1:
                cr, mo, ts, du = struct.unpack(">QQIQ", b[4:32])
            else:
                cr, mo, ts, du = struct.unpack(">IIII", b[4:20])
            rep.add(f"created {_mac_time(cr)}, modified {_mac_time(mo)}", ind)
            rep.add(f"timescale {ts}, duration {du / ts:.2f} s" if ts else "no timescale", ind)
            if cr:
                rep.fact("Created", _mac_time(cr))
            if mo:
                rep.fact("Modified", _mac_time(mo))
            if ts:
                rep.fact("Duration", f"{du / ts:.2f} s")
        elif name == "tkhd":
            b = body(100)
            if len(b) >= 84:
                w, h = struct.unpack(">II", b[-8:])
                if w >> 16 and h >> 16:
                    rep.add(f"track size {w >> 16} x {h >> 16}", ind)
                    rep.fact("Dimensions", f"{w >> 16} x {h >> 16}")
        elif name == "mdhd":
            b = body(40)
            ts = struct.unpack(">I", b[12:16])[0] if b[0] == 0 else struct.unpack(">I", b[20:24])[0]
            lang = struct.unpack(">H", b[-4:-2])[0]
            code = "".join(chr(((lang >> s) & 31) + 0x60) for s in (10, 5, 0))
            rep.add(f"track timescale {ts}, language {code!r}", ind)
        elif name == "hdlr":
            b = body(200)
            st["handler"] = b[8:12].decode("latin-1")
            rep.add(f"handler {st['handler']!r}, name {_show(b[24:].split(chr(0).encode())[0])!r}", ind)
        elif name == "stsd":
            b = body(200)
            if len(b) >= 16:
                fmt = b[12:16].decode("latin-1")
                extra = ""
                if st["handler"] == "vide" and len(b) >= 48:
                    w, h = struct.unpack(">HH", b[40:44])
                    extra = f", {w} x {h}"
                rep.add(f"codec {fmt!r}{extra}", ind)
                rep.fact("Codecs", f"{st['handler'] or 'track'}: {fmt}")
        elif name == "uuid":
            b = body(64)
            u = b[:16].hex()
            fm = f"{u[:8]}-{u[8:12]}-{u[12:16]}-{u[16:20]}-{u[20:]}"
            rep.add(f"uuid {fm}", ind)
            if u == "be7acfcb97a942e89c719994 91e3afac".replace(" ", ""):
                f.seek(body_start + 16)
                _scan_xmp(rep, f.read(min(body_end - body_start - 16, 200000)), ind)
        elif name in ("free", "skip", "wide") and size > 8:
            b = body(64)
            if any(b):
                rep.add(f"non-empty padding: {_show(b[:60], 60)!r}", ind)
        elif name.startswith("\xa9") or name in ("name", "titl", "auth", "perf", "cprt", "dscp", "yrrc"):
            b = body(600)
            if b[4:8] == b"data":
                txt = _show(b[16:])
            else:
                txt = _show(b[4:] if name.startswith("\xa9") else b[6:])
            rep.add(f"{name.replace(chr(169), '(c)')}: {txt!r}", ind)
            key = {"\xa9xyz": "GPS", "\xa9mak": "Device", "\xa9mod": "Device", "\xa9swr": "Software / encoder",
                   "\xa9too": "Software / encoder", "\xa9day": "Created", "\xa9nam": "Comments / titles",
                   "\xa9cmt": "Comments / titles", "\xa9ART": "Owner / author / copyright",
                   "\xa9aut": "Owner / author / copyright", "cprt": "Owner / author / copyright"}.get(name)
            if key == "GPS":
                m = re.match(r"([+-]\d+\.\d+)([+-]\d+\.\d+)", txt)
                if m:
                    rep.fact("GPS", f"{m.group(1)}, {m.group(2)}  ->  https://maps.google.com/?q={m.group(1)},{m.group(2)}")
                else:
                    rep.fact("GPS", txt)
            elif key:
                rep.fact(key, txt)
        elif name == "data" and depth >= 2:
            b = body(600)
            if len(b) > 8:
                rep.add(f"value: {_show(b[8:])!r}", ind)
        elif name == "loci":
            b = body(300)
            try:
                nul = b.index(b"\0", 6)
                lon, lat, alt = (v / 65536.0 for v in struct.unpack(">iii", b[nul + 2:nul + 14]))
                rep.add(f"3GPP location atom: latitude {lat:.5f}, longitude {lon:.5f}, altitude {alt:.1f} m", ind)
                rep.fact("GPS", f"{lat:.5f}, {lon:.5f}  ->  https://maps.google.com/?q={lat:.5f},{lon:.5f}")
            except (ValueError, struct.error):
                rep.add("3GPP location atom (could not decode)", ind)
        elif name == "Xtra":
            rep.add(f"Windows Media 'Xtra' block: {_show(body(300), 200)!r}", ind)
        if name in _BOX_CONTAINERS:
            inner = body_start + (4 if name == "meta" else 0)
            if name == "meta":
                f.seek(body_start)
                if f.read(4) != b"\0\0\0\0":
                    inner = body_start
            _walk_boxes(f, inner, body_end, depth + 1, rep, st, total)
        pos += size
    return pos


# ---- Matroska / WebM -----------------------------------------------------
_EBML_MASTER = {0x1A45DFA3: "EBML header", 0x18538067: "Segment", 0x1549A966: "Info", 0x1654AE6B: "Tracks",
                0xAE: "TrackEntry", 0xE0: "Video", 0xE1: "Audio", 0x1254C367: "Tags", 0x7373: "Tag",
                0x67C8: "SimpleTag", 0x1941A469: "Attachments", 0x61A7: "AttachedFile", 0x1043A770: "Chapters",
                0x45B9: "EditionEntry", 0xB6: "ChapterAtom", 0x80: "ChapterDisplay"}
_MKV_SKIP_TAGS = {"DURATION", "NUMBER_OF_FRAMES", "NUMBER_OF_BYTES", "BPS", "_STATISTICS_WRITING_APP",
                  "_STATISTICS_WRITING_DATE_UTC", "_STATISTICS_TAGS", "ENCODER_OPTIONS"}
_EBML_LEAF = {0x4282: ("DocType", "s"), 0x2AD7B1: ("TimecodeScale", "u"), 0x4489: ("Duration", "f"),
              0x7BA9: ("Title", "s"), 0x4D80: ("MuxingApp", "s"), 0x5741: ("WritingApp", "s"),
              0x4461: ("DateUTC", "d"), 0x83: ("TrackType", "u"), 0x86: ("CodecID", "s"),
              0x536E: ("TrackName", "s"), 0x22B59C: ("Language", "s"), 0xB0: ("PixelWidth", "u"),
              0xBA: ("PixelHeight", "u"), 0x9F: ("Channels", "u"), 0xB5: ("SamplingFrequency", "f"),
              0x45A3: ("TagName", "s"), 0x4487: ("TagString", "s"), 0x466E: ("AttachedFileName", "s"),
              0x4660: ("MimeType", "s"), 0x5654: ("ChapterString", "s")}


def _ebml_vint(f, is_id):
    b = f.read(1)
    if not b:
        return None
    first, length, mask = b[0], 1, 0x80
    while length <= 8 and not first & mask:
        mask >>= 1
        length += 1
    if length > 8:
        return None
    val = first if is_id else first & (mask - 1)
    rest = f.read(length - 1)
    if len(rest) < length - 1:
        return None
    for x in rest:
        val = (val << 8) | x
    return val, (not is_id and val == (1 << (7 * length)) - 1)


def _scan_mkv(path, size, rep):
    rep.head("MATROSKA / WEBM ELEMENTS")
    state = {"n": 0, "dims": {}}
    with open(path, "rb") as f:
        _walk_ebml(f, size, 0, rep, state)
    rep.fact("Type", "Matroska / WebM")


def _walk_ebml(f, end, depth, rep, st):
    while f.tell() < end and st["n"] < 800:
        eid, sz = _ebml_vint(f, True), _ebml_vint(f, False)
        if not eid or not sz:
            return
        eid, (size, unknown) = eid[0], sz
        start = f.tell()
        if unknown:
            size = end - start
        st["n"] += 1
        if eid in _EBML_MASTER:
            rep.add(_EBML_MASTER[eid], depth + 1)
            _walk_ebml(f, min(start + size, end), depth + 1, rep, st)
        elif eid in _EBML_LEAF and size <= 8192:
            name, kind = _EBML_LEAF[eid]
            raw = f.read(size)
            if kind == "s":
                val = _show(raw.split(b"\0")[0])
            elif kind == "u":
                val = int.from_bytes(raw, "big")
            elif kind == "f":
                val = struct.unpack(">d" if size == 8 else ">f", raw)[0] if size in (4, 8) else "?"
            else:
                ns = int.from_bytes(raw, "big", signed=True)
                val = (datetime.datetime(2001, 1, 1) + datetime.timedelta(microseconds=ns / 1000)).strftime("%Y-%m-%d %H:%M:%S UTC")
            rep.add(f"{name}: {val}", depth + 2)
            if name == "DateUTC":
                rep.fact("Created", val)
            elif name in ("MuxingApp", "WritingApp"):
                rep.fact("Software / encoder", val)
            elif name == "TagName":
                st["tag"] = str(val)
            elif name == "TagString":
                tg = st.get("tag", "").upper()
                if tg == "ENCODER":
                    rep.fact("Software / encoder", val)
                elif tg not in _MKV_SKIP_TAGS:
                    rep.fact("Comments / titles", f"{st.get('tag')}: {val}" if tg else val)
            elif name == "TimecodeScale":
                st["ts"] = val
            elif name in ("Title", "ChapterString"):
                rep.fact("Comments / titles", val)
            elif name == "CodecID":
                rep.fact("Codecs", val)
            elif name == "AttachedFileName":
                rep.fact("Embedded files", f"attachment {val}")
            elif name in ("PixelWidth", "PixelHeight"):
                st["dims"][name] = val
                if len(st["dims"]) == 2:
                    rep.fact("Dimensions", f"{st['dims']['PixelWidth']} x {st['dims']['PixelHeight']}")
            elif name == "Duration":
                if isinstance(val, float):
                    rep.fact("Duration", f"{val * st.get('ts', 1000000) / 1e9:.2f} s")
        f.seek(start + size)


# ---- signatures, strings, external tools ---------------------------------
_SIGS = [(b"\x89PNG\r\n\x1a\n", "PNG image"), (b"\xff\xd8\xff\xe0", "JPEG image"), (b"\xff\xd8\xff\xe1", "JPEG image (Exif)"),
         (b"\xff\xd8\xff\xdb", "JPEG image"), (b"GIF89a", "GIF image"), (b"GIF87a", "GIF image"),
         (b"PK\x03\x04", "ZIP archive (also docx/apk/jar)"), (b"Rar!\x1a\x07", "RAR archive"),
         (b"7z\xbc\xaf\x27\x1c", "7-Zip archive"), (b"%PDF-", "PDF document"), (b"\x7fELF", "ELF executable"),
         (b"SQLite format 3\x00", "SQLite database"), (b"OggS", "Ogg container"), (b"-----BEGIN ", "PEM / PGP block"),
         (b"<x:xmpmeta", "XMP metadata packet"), (b"flag{", "text 'flag{'"), (b"ftypisom", "MP4 header"),
         (b"ftypM4A", "M4A audio"), (b"ftypqt", "QuickTime header"), (b"MZ\x90\x00", "Windows executable")]

_NOTABLE = [
    (r"https?://[^\s\"'<>]{6,}", "URL"), (r"[\w.+-]+@[\w-]+\.[\w.-]+", "email"),
    (r"flag\{[^}]*\}|CTF\{[^}]*\}", "flag"), (r"[A-Za-z]:\\[^\s\"]{4,}|/(?:home|Users)/[^\s\"]{3,}", "file path"),
    (r"[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}", "UUID"),
    (r"[A-Za-z0-9+/]{32,}={0,2}", "long base64-looking text"),
    (r"(?i)photoshop|lightroom|gimp|adobe|lavf|ffmpeg|handbrake|premiere|final cut|davinci|iphone|android|samsung|"
     r"pixel|canon|nikon|sony|gopro|dji|whatsapp|screenshot", "software / device name"),
]


def _carve(path, size, own_type, rep):
    cap = min(size, 64 * 1024 * 1024)
    found = []
    with open(path, "rb") as f:
        off, prev = 0, b""
        while off < cap:
            chunk = f.read(4 * 1024 * 1024)
            if not chunk:
                break
            buf = prev + chunk
            base = off - len(prev)
            for sig, label in _SIGS:
                i = buf.find(sig)
                while i != -1 and len(found) < 40:
                    at = base + i
                    if at > 4 and (at, label) not in found:
                        found.append((at, label))
                    i = buf.find(sig, i + 1)
            prev = chunk[-16:]
            off += len(chunk)
    found.sort()
    rep.head("EMBEDDED FILE SIGNATURES (beyond offset 0)")
    if not found:
        rep.add("none found")
        return
    note = " (first 64 MB only)" if size > cap else ""
    rep.add(f"{len(found)} possible embedded item(s){note}. Many are normal (e.g. thumbnails, mp4 'ftyp'), "
            "but check any that are surprising:")
    for at, label in found[:30]:
        rep.add(f"offset {at}: {label}", 1)
    if any(lbl in ("ZIP archive (also docx/apk/jar)", "RAR archive", "7-Zip archive", "PDF document", "ELF executable",
                   "Windows executable", "SQLite database") for _, lbl in found):
        rep.fact("Embedded files", "possible hidden archive/document/executable (see EMBEDDED FILE SIGNATURES)")
    elif found:
        rep.fact("Embedded files", f"{len(found)} embedded signature(s)")


def _strings_section(path, size, rep):
    with open(path, "rb") as f:
        head = f.read(1_000_000)
        tail = b""
        if size > 1_300_000:
            f.seek(-256_000, 2)
            tail = f.read()
    seen, out = set(), []
    for blob in (head, tail):
        for m in re.finditer(rb"[\x20-\x7e]{6,}", blob):
            s = m.group().decode("ascii")
            if s not in seen:
                seen.add(s)
                out.append(s)
    rep.head("NOTABLE STRINGS")
    notable = []
    for s in out:
        for pat, label in _NOTABLE:
            for mm in re.finditer(pat, s):
                notable.append((label, mm.group()[:150]))
    uniq = []
    for item in notable:
        if item not in uniq:
            uniq.append(item)
    if uniq:
        for label, s in uniq[:40]:
            rep.add(f"[{label}] {s}", 1)
    else:
        rep.add("nothing notable")
    readable = [x for x in out if sum(c.isalpha() or c in " ._-:/@" for c in x) >= 0.75 * len(x)
                and sum(c.isalpha() for c in x) >= 4]
    rep.head(f"READABLE STRINGS (first MB + last 250 KB; {len(readable)} readable of {len(out)}, showing 60)")
    for x in readable[:60]:
        rep.add(_show(x, 140), 1)


def _run_tool(cmd, timeout=90):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, errors="replace")
        return r.stdout
    except Exception:
        return None


def _external_tools(path, rep):
    exiftool, ffprobe = shutil.which("exiftool"), shutil.which("ffprobe")
    rep.head("EXTERNAL TOOLS")
    if exiftool:
        out = _run_tool([exiftool, "-a", "-u", "-G1", "-s", path])
        rep.add("exiftool (all tags, including unknown):")
        for line in (out or "(no output)").splitlines()[:250]:
            rep.add(_show(line, 220), 1)
    if ffprobe:
        out = _run_tool([ffprobe, "-v", "quiet", "-print_format", "json", "-show_format", "-show_streams",
                         "-show_chapters", path])
        rep.add("ffprobe:")
        try:
            info = json.loads(out)
            fmt = info.get("format", {})
            rep.add(f"format: {fmt.get('format_long_name')}, duration {fmt.get('duration')} s, "
                    f"bit rate {fmt.get('bit_rate')}", 1)
            for k, v in (fmt.get("tags") or {}).items():
                rep.add(f"tag {k}: {_show(v)}", 2)
            for s in info.get("streams", []):
                desc = f"stream #{s.get('index')} {s.get('codec_type')}: {s.get('codec_long_name') or s.get('codec_name')}"
                if s.get("width"):
                    desc += f", {s['width']}x{s['height']}, {s.get('r_frame_rate')} fps"
                if s.get("sample_rate"):
                    desc += f", {s['sample_rate']} Hz, {s.get('channels')} ch"
                rep.add(desc, 1)
                for k, v in (s.get("tags") or {}).items():
                    rep.add(f"tag {k}: {_show(v)}", 2)
        except (ValueError, TypeError):
            rep.add("(ffprobe could not read this file)", 1)
    if not exiftool and not ffprobe:
        rep.add("exiftool / ffprobe not found. Install them for even deeper results; everything above works without them.")


# ---- public entry points -------------------------------------------------
def _scan(path):
    path = path.strip().strip('"').strip("'")
    if not path:
        raise ValueError("Choose a file first.")
    if not os.path.isfile(path):
        raise ValueError(f"File not found: {path}")
    size = os.path.getsize(path)
    with open(path, "rb") as f:
        head = f.read(4096)
    ftype = _detect_type(head)
    over = []
    over.append(f"File:    {path}")
    over.append(f"Size:    {_fmt_size(size)}")
    over.append(f"Format:  {ftype}  (from the file's first bytes, not its extension)")
    ext = os.path.splitext(path)[1].lower().lstrip(".")
    guess = {"JPEG": "jpg jpeg jpe", "PNG": "png", "GIF": "gif", "WEBP": "webp", "TIFF": "tif tiff",
             "ISOBMFF": "mp4 m4v mov heic heif avif 3gp m4a", "MATROSKA": "mkv webm", "BMP": "bmp"}.get(ftype)
    if guess and ext and ext not in guess.split():
        over.append(f"!! The extension .{ext} does not match the real format ({ftype})")
    h = {n: hashlib.new(n) for n in ("md5", "sha1", "sha256")}
    ent_sample = b""
    with open(path, "rb") as f:
        done = 0
        while done < 2 * 1024 ** 3:
            chunk = f.read(4 * 1024 * 1024)
            if not chunk:
                break
            if not ent_sample:
                ent_sample = chunk[:1_000_000]
            for x in h.values():
                x.update(chunk)
            done += len(chunk)
    for n, x in h.items():
        over.append(f"{n.upper():7}  {x.hexdigest()}")
    over.append(f"Entropy of first MB: {_entropy(ent_sample):.2f} / 8.00 (above ~7.5 means compressed or encrypted)")

    body = _Report()
    body.fact("Type", ftype)
    if ftype == "JPEG":
        _scan_jpeg(path, body)
    elif ftype == "PNG":
        _scan_png(path, size, body)
    elif ftype == "GIF":
        _scan_gif(path, size, body)
    elif ftype in ("WEBP",) or ftype.startswith("RIFF"):
        _scan_riff(path, size, body)
    elif ftype == "TIFF":
        body.head("TIFF / EXIF")
        with open(path, "rb") as f:
            _parse_tiff(body, f.read(100 * 1024 * 1024), 1)
    elif ftype == "ISOBMFF":
        _scan_bmff(path, size, body)
    elif ftype == "MATROSKA":
        _scan_mkv(path, size, body)
    else:
        body.head("STRUCTURE")
        body.add("No structure parser for this type - showing signatures and strings below.")
    # a blob of XMP anywhere else
    _carve(path, size, ftype, body)
    _strings_section(path, size, body)
    _external_tools(path, body)
    if "_Make" in body.facts or "_Model" in body.facts:
        mk = " ".join(body.facts.pop("_Make", [])[:1] + body.facts.pop("_Model", [])[:1])
        body.fact("Device", mk)
    return over, body


def _key_facts(body):
    lines = ["", "=== KEY FACTS (privacy / forensics summary) ==="]
    shown = False
    for key in _FACT_ORDER:
        vals = body.facts.get(key)
        if vals:
            shown = True
            lines.append(f"{key}: " + "  |  ".join(vals[:6]))
    if not shown:
        lines.append("No identifying metadata found.")
    return lines


def scan_file(text, path):
    """Full raw metadata scan of a picture, video or any file."""
    over, body = _scan(path)
    return "\n".join(over + _key_facts(body) + body.lines)


def metadata_summary(text, path):
    """Short summary: who/what/when/where from the metadata."""
    over, body = _scan(path)
    return "\n".join(over[:3] + _key_facts(body))


def hex_dump(text, path, start=0, count=512):
    path = path.strip().strip('"').strip("'")
    if not os.path.isfile(path):
        raise ValueError(f"File not found: {path}")
    count = count if count and count > 0 else 512
    with open(path, "rb") as f:
        f.seek(max(start, 0))
        data = f.read(min(count, 65536))
    rows = []
    for i in range(0, len(data), 16):
        chunk = data[i:i + 16]
        hexs = " ".join(f"{b:02x}" for b in chunk).ljust(47)
        asc = "".join(chr(b) if 32 <= b < 127 else "." for b in chunk)
        rows.append(f"{start + i:08x}  {hexs}  |{asc}|")
    return "\n".join(rows)


def _int0(s):
    return int(s) if str(s).strip() else 0


METADATA = [
    ("Full raw metadata scan (pictures, videos, any file)", scan_file,
     [("File (picture / video / any)", str)], False),
    ("Quick summary: who / what / when / where", metadata_summary,
     [("File (picture / video / any)", str)], False),
    ("Hex dump of raw bytes", hex_dump,
     [("File (picture / video / any)", str), ("Start offset (blank = 0)", _int0),
      ("How many bytes (blank = 512)", _int0)], False),
]


# --------------------------------------------------------------------------
# AUDIO MODE: SSTV pictures (sstv package) + spectrogram (librosa)
#   pip install sstv librosa pillow numpy      (the sstv package needs Python 3.10+)
# --------------------------------------------------------------------------
def _audio_libs(*names):
    mods = []
    for name in names:
        try:
            mods.append(__import__(name))
        except ImportError:
            hint = {"sstv": "pip install sstv   (needs Python 3.10 or newer)",
                    "librosa": "pip install librosa", "numpy": "pip install numpy", "sounddevice": "pip install sounddevice",
                    "PIL": "pip install pillow"}.get(name, f"pip install {name}")
            raise ValueError(f"The '{name}' package is missing. Install it with:  {hint}")
    return mods


def _a_num(value, default, name):
    value = str(value).strip()
    if not value:
        return default
    try:
        return float(value)
    except ValueError:
        raise ValueError(f"'{name}' must be a number (you typed {value!r}).")


def _a_png(out_path, fallback):
    out = (out_path or "").strip().strip('"').strip("'") or fallback
    return out if out.lower().endswith(".png") else out + ".png"


def _a_lut(name):
    import numpy as np
    x = np.linspace(0, 1, 256)
    name = (name or "gray").strip().lower()
    if name in ("hot", "heat"):
        return (np.stack([np.clip(3 * x, 0, 1), np.clip(3 * x - 1, 0, 1), np.clip(3 * x - 2, 0, 1)], 1) * 255).astype(np.uint8)
    stops = {"viridis": [(0, (68, 1, 84)), (.25, (59, 82, 139)), (.5, (33, 145, 140)), (.75, (94, 201, 98)), (1, (253, 231, 37))],
             "inferno": [(0, (0, 0, 4)), (.25, (87, 16, 110)), (.5, (188, 55, 84)), (.75, (249, 142, 9)), (1, (252, 255, 164))]}
    if name in stops:
        pts = stops[name]
        return np.stack([np.interp(x, [p[0] for p in pts], [p[1][c] for p in pts]) for c in range(3)], 1).astype(np.uint8)
    v = (x * 255).astype(np.uint8)
    return np.stack([v, v, v], 1)


def _a_load(path, offset=0.0, duration=None):
    (librosa,) = _audio_libs("librosa")
    path = path.strip().strip('"').strip("'")
    if not path or not os.path.isfile(path):
        raise ValueError(f"Audio file not found: {path or '(none chosen)'}")
    try:
        y, sr = librosa.load(path, sr=None, mono=True, offset=offset, duration=duration)
    except Exception as e:
        raise ValueError(f"librosa couldn't read that file ({type(e).__name__}). For mp3/m4a/video files install "
                         f"ffmpeg, or convert to WAV. Details: {str(e)[:120]}")
    if len(y) < 256:
        raise ValueError("The audio file (or the chosen time range) is empty or too short.")
    return y, int(sr)


def audio_spectrogram(text, audio_path, out_path, speed="1", keep_pitch="no", scale="linear", max_hz="",
                      detail="normal", colors="gray", span=""):
    """Spectrogram picture made with librosa. Speed can be below or above 1."""
    librosa, np, PIL = _audio_libs("librosa", "numpy", "PIL")
    from PIL import Image
    speed = _a_num(speed, 1.0, "Speed")
    if speed <= 0:
        raise ValueError("Speed must be above 0.")
    offset, duration = 0.0, None
    if span.strip():
        parts = [p for p in re.split(r"[,\-; ]+", span.strip()) if p]
        offset = float(parts[0])
        duration = (float(parts[1]) - offset) if len(parts) > 1 else None
        if duration is not None and duration <= 0:
            raise ValueError("The end time must be after the start time (example: 5-20).")
    y, sr = _a_load(audio_path, offset, duration)
    pitch_note = ""
    if keep_pitch.strip().lower() in ("yes", "y", "true", "1"):
        y = librosa.effects.time_stretch(y, rate=speed)            # faster/slower, pitch unchanged
        pitch_note = "pitch kept (time-stretched)"
    else:
        sr = sr * speed                                            # like a tape played faster/slower
        pitch_note = "pitch changes with speed"
    n_fft = {"low": 512, "normal": 2048, "high": 4096, "max": 8192}.get(detail.strip().lower() or "normal", 2048)
    while n_fft > len(y) // 2 and n_fft > 64:
        n_fft //= 2
    hop = max(n_fft // 4, len(y) // 6000, 1)
    nyq = sr / 2
    top = min(_a_num(max_hz, nyq, "Max frequency"), nyq)
    if scale.strip().lower() == "mel":
        S = librosa.feature.melspectrogram(y=y, sr=sr, n_fft=n_fft, hop_length=hop, n_mels=256, fmax=top)
        db = librosa.power_to_db(S, ref=np.max, top_db=80)
        axis = f"mel scale up to {top:g} Hz"
    else:
        D = np.abs(librosa.stft(y, n_fft=n_fft, hop_length=hop))
        keep = max(8, int(D.shape[0] * top / nyq))
        db = librosa.amplitude_to_db(D[:keep], ref=np.max, top_db=80)
        axis = f"linear 0 - {top:g} Hz"
    norm = np.clip((db + 80.0) / 80.0, 0, 1)
    if norm.shape[0] > 1100:
        f = int(np.ceil(norm.shape[0] / 1100))
        cut = norm.shape[0] // f * f
        norm = norm[:cut].reshape(-1, f, norm.shape[1]).mean(axis=1)
    img = _a_lut(colors)[(norm[::-1] * 255).astype(np.uint8)]
    kx, ky = min(6, max(1, -(-800 // img.shape[1]))), min(6, max(1, -(-400 // img.shape[0])))
    if kx > 1 or ky > 1:
        img = np.repeat(np.repeat(img, ky, axis=0), kx, axis=1)
    out = _a_png(out_path, "spectrogram.png")
    Image.fromarray(np.ascontiguousarray(img)).save(out)
    secs = len(y) / sr
    return (f"Saved: {out}\nSpeed x{speed:g} ({pitch_note}); {axis}; window {n_fft}.\n"
            f"Picture {img.shape[1]} x {img.shape[0]} px, {int(secs // 60)}:{secs % 60:05.2f} of audio. Low pitch is at the bottom.\n"
            "Tips: hidden pictures often need Detail high/max and a different speed; 'low' detail sharpens time.")


def _a_mode_lookup(sstv, name):
    key = re.sub(r"[^A-Z0-9]", "", name.upper())
    for member in dir(sstv.Mode):
        if member.isupper() and re.sub(r"[^A-Z0-9]", "", member) == key:
            return getattr(sstv.Mode, member), member
    names = ", ".join(m.replace("_", " ").title() for m in dir(sstv.Mode) if m.isupper() and not m.startswith("IMAGE"))
    raise ValueError(f"Unknown SSTV mode '{name}'. Use 'auto' or one of: {names}")


def _a_auto_speed(y, sr):
    """Estimate the playback-speed error from the steady 1900 Hz leader tone."""
    import numpy as np
    win = int(0.25 * sr)
    best = (0.0, None)
    for s in range(0, min(len(y) - win, int(25 * sr)), max(1, win // 2)):
        seg = y[s:s + win] * np.hanning(win)
        sp = np.abs(np.fft.rfft(seg)) ** 2
        fr = np.fft.rfftfreq(win, 1 / sr)
        lo, hi = np.searchsorted(fr, 300), np.searchsorted(fr, 8000)
        k = lo + int(np.argmax(sp[lo:hi]))
        conc = sp[max(0, k - 3):k + 4].sum() / (sp[lo:hi].sum() + 1e-12)
        if conc > best[0]:
            best = (conc, float(fr[k]))
    if best[1] and best[0] > 0.6 and 0.3 < 1900.0 / best[1] < 4:
        return 1900.0 / best[1]
    return 1.0


def sstv_decode(text, audio_path, out_path, mode="auto", speed="1", header="yes"):
    """Decode SSTV pictures with the 'sstv' package (supports every mode it knows)."""
    sstv, np = _audio_libs("sstv", "numpy")
    y, sr = _a_load(audio_path)
    notes = []
    if speed.strip().lower() == "auto":
        spd = _a_auto_speed(y, sr)
        notes.append(f"Auto speed: x{spd:.3f}")
    else:
        spd = _a_num(speed, 1.0, "Speed")
    if spd <= 0:
        raise ValueError("Speed must be above 0.")
    wanted = None
    if mode.strip() and mode.strip().lower() != "auto":
        wanted, mname = _a_mode_lookup(sstv, mode)
    use_header = header.strip().lower() not in ("no", "n", "false", "0")
    images = sstv.decode(y.astype(np.float32), int(round(sr * spd)), mode=wanted, header=use_header)
    if not images:
        raise ValueError("No SSTV picture found. Things to try: Speed 'auto' (or 2 / 0.5 if the audio was slowed or "
                         "sped up), Header = no with the mode chosen by hand (for recordings that start mid-signal), "
                         "or check the audio really contains SSTV (look at it in the Spectrogram).")
    base = _a_png(out_path, "sstv_image.png")
    stem = base[:-4]
    saved = []
    for i, im in enumerate(images, 1):
        info = im.info
        path = base if len(images) == 1 else f"{stem}_{i}.png"
        im.save(path)
        m = info.get("sstv_mode")
        name = str(m).split(".")[-1].replace("_", " ").title() if m is not None else "?"
        done = "complete" if info.get("sstv_complete", True) else "INCOMPLETE (signal ended early; missing rows are black)"
        saved.append((path, f"{name}, {im.size[0]} x {im.size[1]} px, {done}"))
    lines = ["Saved: " + saved[0][0]]
    lines += [f"Image {i}: {desc}   -> {p}" for i, (p, desc) in enumerate(saved, 1)]
    return "\n".join(lines + notes)


def live_audio(text):
    raise ValueError("Live mic mode needs the GUI (run without --cli).")


AUDIO = [
    ("LIVE mic: spectrogram + SSTV (choose your microphone)", live_audio, [], False),
    ("SSTV picture decoder (Robot 36/72, Martin, Scottie, PD, ...)", sstv_decode,
     [("Audio file", str), ("Save as (PNG)", str), ("Mode (auto or e.g. Robot 36)", str),
      ("Speed to apply (1; 2 if audio is too slow, 0.5 if too fast, auto)", str),
      ("Has VIS header? (yes / no)", str)], False),
    ("Spectrogram picture (librosa: speed, scale, colours)", audio_spectrogram,
     [("Audio file", str), ("Save as (PNG)", str), ("Speed (1 = normal, 2 = double, 0.5 = half)", str),
      ("Keep pitch when changing speed? (yes / no)", str), ("Scale (linear / mel)", str),
      ("Max frequency Hz (blank = all)", str), ("Detail (low / normal / high / max)", str),
      ("Colours (gray / hot / viridis / inferno)", str), ("Time range seconds, e.g. 5-20 (blank = all)", str)], False),
]


# --------------------------------------------------------------------------
# Registry:  (label, function, [(prompt, cast)], include_in_auto)
# A function that returns a list of (label, text) is treated as "brute force".
# --------------------------------------------------------------------------
INT, STR = int, str

REGISTRY = [
    ("Caesar (known shift)", caesar, [("Shift (1-25)", INT)], False),
    ("Caesar brute force", caesar_brute, [], True),
    ("ROT13", rot13, [], True),
    ("ROT47", rot47, [], True),
    ("Atbash", atbash, [], True),
    ("Affine (known a, b)", affine, [("a", INT), ("b", INT)], False),
    ("Affine brute force", affine_brute, [], True),
    ("Vigenere (known key)", vigenere, [("Key", STR)], False),
    ("Vigenere auto-crack (no key)", vigenere_crack, [], True),
    ("Beaufort", beaufort, [("Key", STR)], False),
    ("Gronsfeld (numeric key)", gronsfeld, [("Digits key", STR)], False),
    ("Autokey", autokey, [("Key", STR)], False),
    ("Playfair (known keyword)", playfair, [("Keyword", STR)], False),
    ("Playfair solver (no key)", playfair_solve, [], False),
    ("Keyword dictionary attack (all keyed ciphers)", keyword_attack, [], False),
    ("Hill 2x2", hill, [("Key as 4 numbers (e.g. 3 3 2 5)", STR)], False),
    ("Keyword substitution", keyword_sub, [("Keyword", STR)], False),
    ("Substitution solver (no key, needs long text)", substitution_solve, [], False),
    ("Rail Fence (known rails)", rail_fence, [("Rails", INT)], False),
    ("Rail Fence brute force", rail_fence_brute, [], True),
    ("Columnar transposition", columnar, [("Key word/digits", STR)], False),
    ("Scytale (known rows)", scytale, [("Rows", INT)], False),
    ("Scytale brute force", scytale_brute, [], True),
    ("Reverse", reverse, [], True),
    ("Base64", b64, [], True),
    ("Base32", b32, [], True),
    ("Base58", b58, [], True),
    ("Base85 / Ascii85", b85, [], True),
    ("Hex", hexdec, [], True),
    ("Binary", binary, [], True),
    ("Octal", octal, [], True),
    ("Decimal ASCII", decimal, [], True),
    ("URL encoding", urldec, [], True),
    ("HTML entities", htmldec, [], True),
    ("Morse code", morse, [], True),
    ("A1Z26 (1=A, 2=B...)", a1z26, [], True),
    ("Bacon cipher", bacon, [], True),
    ("Polybius square", polybius, [("Keyword (blank for none)", STR)], False),
    ("Tap code", tapcode, [], True),
    ("Phone keypad (multi-tap)", keypad, [], True),
    ("NATO phonetic", nato, [], True),
    ("Leetspeak", leet, [], True),
    ("XOR single-byte brute force (hex input)", xor_single_brute, [], True),
    ("XOR repeating key (hex input)", xor_repeat, [("Key", STR)], False),
]


# --------------------------------------------------------------------------
# Output helpers
# --------------------------------------------------------------------------
def show_brute(results, top=10):
    if not results:
        print("\n  No valid results.")
        return
    ranked = sorted(results, key=lambda r: score(r[1]), reverse=True)
    best = ranked[0][0]
    if len(results) <= 26:
        print()
        for label, out in results:
            mark = "   <-- best guess" if label == best and len(results) > 1 else ""
            print(f"  [{label}] {out}{mark}")
    else:
        print(f"\n  Top {top} of {len(results)} results (ranked):")
        for label, out in ranked[:top]:
            print(f"  [{label}] {out}")


def auto(text):
    cands = []
    for label, fn, params, in_auto in REGISTRY:
        if params or not in_auto:
            continue
        try:
            res = fn(text)
        except Exception:
            continue
        if isinstance(res, list):
            for l, o in res:
                cands.append((score(o), f"{label} / {l}", o))
        elif res and res != text:
            cands.append((score(res), label, res))
    cands.sort(key=lambda c: c[0], reverse=True)
    return cands[:8]


def read_input():
    text = input("Enter text (or f:filename): ")
    if text.startswith("f:"):
        with open(text[2:].strip(), "r", encoding="utf-8", errors="replace") as fh:
            return fh.read()
    return text


def print_menu(registry, mode):
    print(f"\n=== Universal Cipher Tool  [{mode.upper()} mode] ===")
    for i, (label, *_rest) in enumerate(registry, 1):
        print(f"{i:3}) {label}")
    if mode == "decode":
        print("  A) AUTO-DETECT (tries everything that needs no key)")
    for key, name in (("d", "DECODE"), ("e", "ENCODE"), ("u", "AUDIO"), ("p", "PICTURE"), ("m", "METADATA")):
        if name.lower() != mode:
            print(f"  {key.upper()}) switch to {name} mode")
    print("  0) Quit")


def main():
    modes = {"decode": REGISTRY, "encode": ENCODERS, "audio": AUDIO, "picture": PICTURE, "metadata": METADATA}
    mode, registry = "decode", REGISTRY
    while True:
        print_menu(registry, mode)
        choice = input("\nChoose: ").strip().lower()
        if choice == "0":
            break
        if choice in ("d", "e", "u", "p", "m"):
            mode = {"d": "decode", "e": "encode", "u": "audio", "p": "picture", "m": "metadata"}[choice]
            registry = modes[mode]
            continue
        try:
            if choice == "a" and mode == "decode":
                text = read_input()
                results = auto(text)
                if not results:
                    print("\n  Nothing decoded. Try a keyed cipher from the menu.")
                for sc, name, out in results:
                    print(f"\n  [{name}]  (score {sc:.1f})\n  {out}")
                continue
            if not choice.isdigit() or not 1 <= int(choice) <= len(registry):
                print("Invalid choice.")
                continue
            label, fn, params, _ = registry[int(choice) - 1]
            text = read_input() if mode in ("decode", "encode") or label.startswith("Hide") else ""
            args = [cast(input(f"{prompt}: ")) for prompt, cast in params]
            res = fn(text, *args)
            if isinstance(res, list):
                for lab, out in res:
                    print(f"\n  [{lab}]\n  {out}")
            else:
                print(f"\n>> {res}")
        except (ValueError, binascii.Error, UnicodeDecodeError, OSError, IndexError) as e:
            print(f"\nCouldn't process that: {e}")
        except KeyboardInterrupt:
            print()
            break


# ==========================================================================
# GUI
# ==========================================================================
import contextlib
import io
import queue
import sys
import threading
try:
    import tkinter as tk
    from tkinter import filedialog, ttk
    HAVE_TK = True
except ImportError:  # menu mode still works without tkinter
    HAVE_TK = False
    tk = None

BG, PANEL, FG = "#1e1e2e", "#313244", "#cdd6f4"
ACCENT, GOOD, BAD, MUTED = "#89b4fa", "#a6e3a1", "#f38ba8", "#7f849c"


class App(tk.Tk if HAVE_TK else object):
    def __init__(self):
        super().__init__()
        self.title("Universal Cipher Decoder")
        self.geometry("1100x800")
        self.minsize(860, 560)
        self.configure(bg=BG)
        self.mode = "decode"
        self.registry = REGISTRY
        self.visible = list(range(len(REGISTRY)))
        self.param_entries = []
        self.busy = False
        self._q = queue.Queue()
        self._style()
        self._build()
        self.listbox.selection_set(0)
        self.on_select()

    # ---- styling ---------------------------------------------------------
    def _style(self):
        st = ttk.Style(self)
        st.theme_use("clam")
        st.configure(".", background=BG, foreground=FG, fieldbackground=PANEL, font=("Segoe UI", 10))
        st.configure("TFrame", background=BG)
        st.configure("TLabel", background=BG, foreground=FG)
        st.configure("Muted.TLabel", foreground=MUTED)
        st.configure("Head.TLabel", font=("Segoe UI", 11, "bold"), foreground=ACCENT)
        st.configure("TEntry", fieldbackground=PANEL, foreground=FG, insertcolor=FG)
        st.configure("TButton", background=PANEL, foreground=FG, padding=(10, 6), borderwidth=0)
        st.map("TButton", background=[("active", "#45475a")])
        st.configure("Toolbutton", background=PANEL, foreground=FG, padding=(10, 6), anchor="center")
        st.map("Toolbutton", background=[("selected", ACCENT), ("active", "#45475a")],
               foreground=[("selected", "#11111b")])
        st.configure("Accent.TButton", background=ACCENT, foreground="#11111b", font=("Segoe UI", 10, "bold"))
        st.map("Accent.TButton", background=[("active", "#b4befe")])

    def _textbox(self, parent, height, readonly=False):
        frame = ttk.Frame(parent)
        t = tk.Text(frame, height=height, wrap="word", bg=PANEL, fg=FG, insertbackground=FG,
                    relief="flat", padx=10, pady=8, font=("Consolas", 11),
                    selectbackground="#585b70", undo=True)
        sb = ttk.Scrollbar(frame, command=t.yview)
        t.configure(yscrollcommand=sb.set)
        t.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        return frame, t

    # ---- layout ----------------------------------------------------------
    def _build(self):
        left = ttk.Frame(self, padding=(12, 12, 6, 12))
        left.pack(side="left", fill="y")
        mode_row = ttk.Frame(left)
        mode_row.pack(fill="x", pady=(0, 10))
        self.mode_var = tk.StringVar(value="decode")
        for n, (txt, val) in enumerate((("Decode", "decode"), ("Encode", "encode"), ("Audio", "audio"),
                                        ("Picture", "picture"), ("Metadata", "metadata"))):
            ttk.Radiobutton(mode_row, text=txt, value=val, variable=self.mode_var, style="Toolbutton",
                            command=self.set_mode).grid(row=n // 2, column=n % 2, sticky="ew", padx=1, pady=1)
        mode_row.columnconfigure(0, weight=1)
        mode_row.columnconfigure(1, weight=1)
        ttk.Label(left, text="Cipher / Encoding", style="Head.TLabel").pack(anchor="w")
        self.search_var = tk.StringVar()
        self.search_var.trace_add("write", lambda *_: self.filter())
        ttk.Entry(left, textvariable=self.search_var).pack(fill="x", pady=(6, 6))
        self.auto_btn = ttk.Button(left, text="Auto-detect (no key)", style="Accent.TButton",
                                   command=self.run_auto)
        self.auto_btn.pack(fill="x", pady=(0, 8))
        lf = ttk.Frame(left)
        lf.pack(fill="both", expand=True)
        self.listbox = tk.Listbox(lf, width=34, bg=PANEL, fg=FG, relief="flat", activestyle="none",
                                  selectbackground=ACCENT, selectforeground="#11111b",
                                  exportselection=False, font=("Segoe UI", 10), highlightthickness=0)
        sb = ttk.Scrollbar(lf, command=self.listbox.yview)
        self.listbox.configure(yscrollcommand=sb.set)
        self.listbox.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.listbox.bind("<<ListboxSelect>>", lambda e: self.on_select())
        self.fill_list()

        right = ttk.Frame(self, padding=(6, 12, 12, 12))
        right.pack(side="right", fill="both", expand=True)

        row = ttk.Frame(right)
        row.pack(fill="x")
        ttk.Label(row, text="Input", style="Head.TLabel").pack(side="left")
        ttk.Button(row, text="Load file", command=self.load_file).pack(side="right")
        ttk.Button(row, text="Clear", command=lambda: self.inp.delete("1.0", "end")).pack(side="right", padx=6)
        f, self.inp = self._textbox(right, 8)
        f.pack(fill="x", pady=(4, 8))

        self.params_frame = ttk.Frame(right)
        self.params_frame.pack(fill="x", pady=(0, 8))
        self.preview = tk.Label(right, bg=BG, fg=MUTED, text="", font=("Segoe UI", 9))
        self._photo = None

        btns = ttk.Frame(right)
        btns.pack(fill="x", pady=(0, 8))
        self.go_btn = ttk.Button(btns, text="Decode  (Ctrl+Enter)", style="Accent.TButton",
                                 command=self.run_decode)
        self.go_btn.pack(side="left")
        ttk.Button(btns, text="Copy output", command=self.copy_out).pack(side="left", padx=6)
        ttk.Button(btns, text="Save output...", command=self.save_out).pack(side="left", padx=(0, 6))
        ttk.Button(btns, text="Output → Input (chain)", command=self.chain).pack(side="left")

        ttk.Label(right, text="Output", style="Head.TLabel").pack(anchor="w")
        f, self.out = self._textbox(right, 14)
        f.pack(fill="both", expand=True, pady=(4, 6))
        self.out.tag_configure("best", foreground=GOOD)
        self.out.tag_configure("err", foreground=BAD)
        self.out.tag_configure("label", foreground=ACCENT, font=("Consolas", 11, "bold"))
        self.out.tag_configure("muted", foreground=MUTED)

        self.status = tk.StringVar(value="Ready")
        ttk.Label(right, textvariable=self.status, style="Muted.TLabel").pack(anchor="w")

        self.bind("<Control-Return>", lambda e: self.run_decode())

    # ---- list handling ---------------------------------------------------
    def fill_list(self):
        self.listbox.delete(0, "end")
        for i in self.visible:
            self.listbox.insert("end", self.registry[i][0])

    def filter(self):
        q = self.search_var.get().lower().strip()
        self.visible = [i for i, r in enumerate(self.registry) if q in r[0].lower()]
        self.fill_list()
        if self.visible:
            self.listbox.selection_set(0)
            self.on_select()

    def set_mode(self):
        self.mode = self.mode_var.get()
        self.registry = {"decode": REGISTRY, "encode": ENCODERS, "audio": AUDIO, "picture": PICTURE,
                         "metadata": METADATA}[self.mode]
        self.search_var.set("")
        self.visible = list(range(len(self.registry)))
        self.fill_list()
        self.listbox.selection_set(0)
        self.on_select()
        verb = {"decode": "Decode", "encode": "Encode", "audio": "Run", "picture": "Run", "metadata": "Scan"}[self.mode]
        self.go_btn.configure(text=f"{verb}  (Ctrl+Enter)")
        if self.mode in ("picture", "metadata", "audio"):
            self.preview.pack(anchor="w", pady=(0, 8), before=self.go_btn.master)
        else:
            self.preview.pack_forget()
        self.auto_btn.configure(state="normal" if self.mode == "decode" else "disabled")
        self.out.delete("1.0", "end")
        self.status.set(f"{self.mode.capitalize()} mode.")

    def current(self):
        sel = self.listbox.curselection()
        if not sel:
            return None
        return self.registry[self.visible[sel[0]]]

    def on_select(self):
        for w in self.params_frame.winfo_children():
            w.destroy()
        self.param_entries = []
        entry = self.current()
        if not entry:
            return
        for row, (prompt, cast) in enumerate(entry[2]):
            is_path = prompt.startswith(("Image file", "Save as", "File", "Audio file"))
            ttk.Label(self.params_frame, text=prompt + ":").grid(row=row, column=0, sticky="w", padx=(0, 6), pady=2)
            e = ttk.Entry(self.params_frame, width=44 if is_path else 24)
            e.grid(row=row, column=1, sticky="w", pady=2)
            e.bind("<Return>", lambda ev: self.run_decode())
            if is_path:
                ttk.Button(self.params_frame, text="Browse...",
                           command=lambda en=e, p=prompt: self.browse(en, p)).grid(row=row, column=2, padx=6)
            self.param_entries.append((e, cast))
        if not entry[2]:
            ttk.Label(self.params_frame, text="No key needed.", style="Muted.TLabel").grid(row=0, column=0, sticky="w")
        elif self.param_entries:
            self.param_entries[0][0].focus_set()

    def browse(self, entry, prompt):
        if prompt.startswith("Save as"):
            path = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG image", "*.png")])
        elif prompt.startswith("Audio file"):
            path = filedialog.askopenfilename(
                filetypes=[("Audio / video", "*.wav *.mp3 *.ogg *.flac *.m4a *.aac *.opus *.mp4 *.mkv *.webm *.mov"),
                           ("All files", "*.*")])
        else:
            path = filedialog.askopenfilename(
                filetypes=[("All files", "*.*"),
                           ("Images", "*.png *.jpg *.jpeg *.bmp *.gif *.webp *.tif *.tiff *.heic"),
                           ("Videos", "*.mp4 *.mov *.mkv *.webm *.avi *.m4v *.3gp *.flv")])
        if path:
            entry.delete(0, "end")
            entry.insert(0, path)
            if prompt.startswith(("Image file", "File")):
                self.update_preview(path)

    def update_preview(self, path):
        try:
            from PIL import Image, ImageTk
            img = Image.open(path.strip().strip('"'))
            img.thumbnail((340, 240))
            self._photo = ImageTk.PhotoImage(img)
            self.preview.configure(image=self._photo, text="")
        except Exception:
            self._photo = None
            self.preview.configure(image="", text="(no picture preview for this file type)")

    # ---- actions ---------------------------------------------------------
    def get_input(self):
        return self.inp.get("1.0", "end-1c")

    def load_file(self):
        path = filedialog.askopenfilename()
        if path:
            with open(path, "r", encoding="utf-8", errors="replace") as fh:
                self.inp.delete("1.0", "end")
                self.inp.insert("1.0", fh.read())

    def copy_out(self):
        self.clipboard_clear()
        self.clipboard_append(self.out.get("1.0", "end-1c"))
        self.status.set("Output copied to clipboard.")

    def save_out(self):
        text = self.out.get("1.0", "end-1c")
        if not text.strip():
            self.status.set("Nothing to save yet.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".txt", filetypes=[("Text file", "*.txt")])
        if path:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
            self.status.set(f"Saved to {path}")

    def chain(self):
        text = self.out.get("1.0", "end-1c")
        if text.strip():
            self.inp.delete("1.0", "end")
            self.inp.insert("1.0", text)
            self.out.delete("1.0", "end")
            self.status.set("Output moved to input - pick the next decoder.")

    def _work(self, fn, done):
        if self.busy:
            return
        self.busy = True
        self.status.set("Working... (the solvers can take up to ~30 s)")

        def target():
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    res = fn()
                err = None
            except Exception as e:  # shown in the output pane
                res, err = None, e
            self._q.put((done, res, err))

        threading.Thread(target=target, daemon=True).start()
        self.after(100, self._poll)

    def _poll(self):
        try:
            done, res, err = self._q.get_nowait()
        except queue.Empty:
            self.after(100, self._poll)
            return
        self._finish(done, res, err)

    def _finish(self, done, res, err):
        self.busy = False
        self.out.delete("1.0", "end")
        if err is not None:
            self.out.insert("end", f"Couldn't decode that: {err}", "err")
            self.status.set("Failed.")
        else:
            done(res)
            self.status.set("Done.")
            m = re.search(r"Saved: (.+)", self.out.get("1.0", "end-1c"))
            if m and m.group(1).strip().lower().endswith((".png", ".jpg", ".jpeg", ".gif", ".bmp", ".webp")):
                self.update_preview(m.group(1).strip())

    def run_decode(self):
        entry = self.current()
        if not entry:
            return
        label, fn, params, _ = entry
        if fn is live_audio:
            try:
                LiveWindow(self)
            except Exception as e:
                self.out.delete("1.0", "end")
                self.out.insert("end", str(e), "err")
            return
        text = self.get_input()
        needs_text = self.mode not in ("picture", "metadata", "audio") or label.startswith("Hide")
        if needs_text and not text.strip():
            self.status.set("Enter some text first.")
            return
        try:
            args = [cast(e.get()) for e, cast in self.param_entries]
            if self.mode in ("picture", "metadata") and args:
                self.update_preview(args[0])
        except ValueError:
            self.out.delete("1.0", "end")
            self.out.insert("end", "Check the key fields (a number is expected).", "err")
            return
        self._work(lambda: fn(text, *args), self.show_result)

    def run_auto(self):
        text = self.get_input()
        if not text.strip():
            self.status.set("Enter some text first.")
            return
        self._work(lambda: auto(text), self.show_auto)

    # ---- result display --------------------------------------------------
    def show_result(self, res):
        if not isinstance(res, list):
            self.out.insert("end", str(res))
            return
        if not res:
            self.out.insert("end", "No valid results.", "err")
            return
        ranked = sorted(res, key=lambda r: score(r[1]), reverse=True)
        best = ranked[0][0]
        if len(res) <= 26:
            for lab, o in res:
                is_best = lab == best and len(res) > 1
                self.out.insert("end", f"[{lab}]  ", "label")
                self.out.insert("end", o + ("   <-- best guess" if is_best else "") + "\n",
                                "best" if is_best else "")
        else:
            self.out.insert("end", f"Top 15 of {len(res)} results, best first:\n\n", "muted")
            for i, (lab, o) in enumerate(ranked[:15]):
                self.out.insert("end", f"[{lab}]  ", "label")
                self.out.insert("end", o + "\n", "best" if i == 0 else "")

    def show_auto(self, results):
        if not results:
            self.out.insert("end", "Nothing decoded. Pick a keyed cipher from the list.", "err")
            return
        for i, (sc, name, o) in enumerate(results):
            self.out.insert("end", f"[{name}]  ", "label")
            self.out.insert("end", f"score {sc:.1f}\n", "muted")
            self.out.insert("end", o + "\n\n", "best" if i == 0 else "")


class LiveWindow(tk.Toplevel if HAVE_TK else object):
    """Pick a mic, see a scrolling live spectrogram, and live-decode SSTV from the same audio."""
    W, H, N = 480, 200, 1024

    def __init__(self, master):
        sd, np = _audio_libs("sounddevice", "numpy")
        from PIL import Image, ImageTk
        self.sd, self.np, self.Image, self.ImageTk = sd, np, Image, ImageTk
        super().__init__(master)
        self.title("Live audio: spectrogram + SSTV")
        self.attributes("-topmost", True)
        self.configure(bg=BG)
        self.q, self.stream, self.rec, self.pend = queue.Queue(), None, [], np.zeros(0, np.float32)
        self.idx = np.zeros((self.H, self.W), np.uint8)
        self.lut, self.peak, self.sr = _a_lut("inferno"), -20.0, 44100
        self.sstv_busy, self.sstv_res, self.last_sstv, self._ph1, self._ph2 = False, None, 0.0, None, None
        self.sstv_img = None
        self.WP, self.SH = 320, 240
        self.wf = np.zeros((self.SH, self.WP), np.uint8)
        self.n0, self.ztail, self.fprev, self.fq = 0, np.zeros(0, np.complex64), 0j, np.zeros(0, np.float32)

        top = ttk.Frame(self, padding=6)
        top.pack(fill="x")
        ttk.Label(top, text="Microphone:").pack(side="left")
        self.dev_var = tk.StringVar()
        self.dd = False
        self.combo = ttk.Combobox(top, textvariable=self.dev_var, width=38, state="readonly", postcommand=self.dd_open)
        self.combo.bind("<<ComboboxSelected>>", lambda e: self.dd_close())
        self.combo.pack(side="left", padx=4)
        ttk.Button(top, text="Refresh", command=self.load_devices).pack(side="left")
        self.btn = ttk.Button(top, text="Start", command=self.toggle)
        self.btn.pack(side="left", padx=6)
        ttk.Label(top, text="Max Hz:").pack(side="left")
        self.maxhz = ttk.Entry(top, width=6)
        self.maxhz.insert(0, "4000")
        self.maxhz.pack(side="left")
        ttk.Label(top, text="Scroll x:").pack(side="left", padx=(6, 0))
        self.scroll = ttk.Entry(top, width=4)
        self.scroll.insert(0, "1")
        self.scroll.pack(side="left")

        self.spec = tk.Label(self, bg="black")
        self.spec.pack(padx=6, pady=4)

        row = ttk.Frame(self, padding=6)
        row.pack(fill="x")
        ttk.Label(row, text="SSTV mode:").pack(side="left")
        self.mode_e = ttk.Entry(row, width=12)
        self.mode_e.insert(0, "auto")
        self.mode_e.pack(side="left", padx=4)
        ttk.Label(row, text="Speed:").pack(side="left")
        self.speed_e = ttk.Entry(row, width=6)
        self.speed_e.insert(0, "1")
        self.speed_e.pack(side="left", padx=4)
        self.hdr = tk.BooleanVar(value=True)
        ttk.Checkbutton(row, text="VIS header", variable=self.hdr).pack(side="left", padx=4)
        ttk.Button(row, text="Clear SSTV buffer", command=self.clear_buf).pack(side="left", padx=4)
        ttk.Button(row, text="Full decode (colour)", command=self.start_sstv).pack(side="left", padx=4)
        ttk.Button(row, text="Save image", command=self.save_img).pack(side="left")
        self.info = tk.StringVar(value="Pick a mic and press Start.")
        ttk.Label(self, textvariable=self.info).pack(anchor="w", padx=8)
        self.pic = tk.Label(self, bg="black", text="(SSTV picture appears here)", fg=MUTED)
        self.pic.pack(padx=6, pady=4)

        self.geometry("+40+20")
        self.top = 4000.0
        self._ph1 = self.ImageTk.PhotoImage(self.spec_img())
        self.spec.configure(image=self._ph1)
        self.show_wf()
        self.load_devices()
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.after(40, self.tick)

    def dd_open(self):
        self.dd = True
        self.attributes("-topmost", False)
        self.after(6000, self.dd_close)

    def dd_close(self):
        self.dd = False
        self.attributes("-topmost", True)

    def load_devices(self):
        sd = self.sd
        apis = sd.query_hostapis()
        self.devs = [(i, f"{i}: {d['name']} [{apis[d['hostapi']]['name']}]")
                     for i, d in enumerate(sd.query_devices()) if d["max_input_channels"] > 0]
        self.combo["values"] = [n for _, n in self.devs]
        try:
            dflt = sd.default.device[0]
        except Exception:
            dflt = None
        pick = next((n for i, n in self.devs if i == dflt), self.devs[0][1] if self.devs else "")
        self.dev_var.set(pick)

    def toggle(self):
        if self.stream:
            self.stop()
            return
        sel = self.dev_var.get()
        dev = next((i for i, n in self.devs if n == sel), None)
        if dev is None:
            self.info.set("No input device found.")
            return
        try:
            self.sr = int(self.sd.query_devices(dev)["default_samplerate"])
            self.stream = self.sd.InputStream(device=dev, channels=1, samplerate=self.sr, dtype="float32",
                                              callback=lambda d, f, t, s: self.q.put(d[:, 0].copy()))
            self.stream.start()
        except Exception as e:
            self.stream = None
            self.info.set(f"Can't open that mic: {e}")
            return
        self.btn.configure(text="Stop")
        self.info.set(f"Listening at {self.sr} Hz...")

    def stop(self):
        if self.stream:
            try:
                self.stream.stop()
                self.stream.close()
            except Exception:
                pass
        self.stream = None
        self.btn.configure(text="Start")

    def close(self):
        self.stop()
        self.destroy()

    def clear_buf(self):
        self.rec, self.sstv_res, self.sstv_img = [], None, None
        self.wf[:] = 0
        self.fq = self.fq[:0]
        self.show_wf()
        self.pic.configure(image="", text="(SSTV picture appears here)")

    def save_img(self):
        if self.sstv_img is None:
            return
        p = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG image", "*.png")])
        if p:
            self.sstv_img.save(p)

    def tick(self):
        np = self.np
        try:
            chunks = []
            while True:
                chunks.append(self.q.get_nowait())
        except queue.Empty:
            pass
        if chunks:
            data = np.concatenate(chunks)
            self.rec.append(data)
            while sum(len(r) for r in self.rec) > self.sr * 400:      # keep ~6 min for SSTV
                self.rec.pop(0)
            self.pend = np.concatenate([self.pend, data])
            try:
                self.draw_spec()
            except Exception as e:
                self.info.set(f"spectrogram error: {e}")
            try:
                self.demod(data)
            except Exception as e:
                self.info.set(f"sstv error: {e}")
        try:
            self.show_sstv()
        except Exception:
            pass
        if self.winfo_exists() and not self.dd and int(time.time()) % 2 == 0:
            self.attributes("-topmost", True)
            self.lift()
        if self.winfo_exists():
            self.after(40, self.tick)

    def spec_img(self):
        from PIL import ImageDraw
        img = self.Image.fromarray(self.lut[self.idx])
        d, top = ImageDraw.Draw(img), self.top
        step = 500 if top <= 3000 else 1000 if top <= 10000 else 2000
        f = step
        while f < top:
            y = int(self.H - 1 - f / top * (self.H - 1))
            d.line([(0, y), (6, y)], fill=(255, 255, 255))
            d.text((9, max(0, y - 5)), f"{f / 1000:g} kHz", fill=(255, 255, 255))
            f += step
        return img

    def draw_spec(self):
        np, N = self.np, self.N
        try:
            sc = min(8.0, max(0.1, float(self.scroll.get())))
        except ValueError:
            sc = 1.0
        hop = max(64, int(self.sr / 50 / sc))
        try:
            top = max(200.0, float(self.maxhz.get()))
        except ValueError:
            top = 4000.0
        top = min(top, self.sr / 2)
        self.top = top
        fb = np.fft.rfftfreq(N, 1 / self.sr)
        tf = np.linspace(0, top, self.H)
        win = np.hanning(N).astype(np.float32)
        cols = []
        while len(self.pend) >= N and len(cols) < 120:
            db = 20 * np.log10(np.interp(tf, fb, np.abs(np.fft.rfft(self.pend[:N] * win))) + 1e-7)
            self.peak = max(float(db.max()), self.peak - 0.05)
            cols.append((np.clip((db - (self.peak - 70)) / 70, 0, 1)[::-1] * 255).astype(np.uint8))
            self.pend = self.pend[hop:]
        if len(self.pend) > N * 8:
            self.pend = self.pend[-N:]
        if not cols:
            return
        n = len(cols)
        self.idx = np.roll(self.idx, -n, axis=1)
        self.idx[:, -n:] = np.stack(cols, axis=1)
        img = self.spec_img()
        self._ph1 = self.ImageTk.PhotoImage(img)
        self.spec.configure(image=self._ph1)

    def demod(self, x):
        """Streaming SSTV: FM-demodulate, find 1200 Hz sync pulses, paint each line into a scrolling waterfall."""
        np, sr = self.np, self.sr
        try:
            speed = float(self.speed_e.get() or 1)
        except ValueError:
            speed = 1.0
        fs = sr * speed
        m, L = len(x), max(4, int(sr / 1500))
        t = (self.n0 + np.arange(m)) / sr
        self.n0 += m
        z = (x * np.exp(-2j * np.pi * 1900.0 / speed * t)).astype(np.complex64)
        zz = np.concatenate([self.ztail, z])
        T = 3 * (L - 1)
        if len(zz) <= T:
            self.ztail = zz
            return
        f = zz
        for _ in range(3):                       # 3 cascaded boxcars = low-pass
            f = np.convolve(f, np.ones(L, np.float32) / L, mode="valid")
        self.ztail = zz[-T:]
        f = np.concatenate([[self.fprev], f])
        self.fprev = f[-1]
        freq = (1900.0 + np.angle(f[1:] * np.conj(f[:-1])) * fs / (2 * np.pi)).astype(np.float32)
        self.fq = np.concatenate([self.fq, freq])
        fq, n = self.fq, len(self.fq)
        mask = np.concatenate([[0], (fq < 1350).astype(np.int8), [0]])
        d = np.diff(mask)
        st, en = np.where(d == 1)[0], np.where(d == -1)[0]
        keep = (en - st) >= int(0.0035 * fs)
        st, en = st[keep], en[keep]
        if len(st) < 1:
            if n > fs:
                self.fq = fq[-int(0.2 * fs):]
            return
        rows = []
        for i in range(len(st) - 1):
            seg = fq[en[i]:st[i + 1]]
            if len(seg) < 0.05 * fs:
                continue
            if np.mean((seg > 1450) & (seg < 2350)) < 0.6:
                continue
            lum = np.clip((seg - 1500.0) / 800.0, 0, 1)
            rows.append((np.interp(np.linspace(0, len(seg) - 1, self.WP), np.arange(len(seg)), lum) * 255).astype(np.uint8))
        self.fq = fq[st[-1]:]
        if rows:
            k = min(len(rows), self.SH)
            self.wf = np.roll(self.wf, k, axis=0)
            self.wf[:k] = np.stack(rows[-k:][::-1])
            self.show_wf()
            self.info.set(f"SSTV waterfall: {len(rows)} new line(s)")

    def show_wf(self):
        self._ph2 = self.ImageTk.PhotoImage(self.Image.fromarray(self.wf).resize((480, 360), self.Image.NEAREST))
        self.pic.configure(image=self._ph2, text="")

    def start_sstv(self):
        np = self.np
        try:
            speed = float(self.speed_e.get() or 1)
            y = np.concatenate(self.rec).astype(np.float32)
            mode = self.mode_e.get().strip()
            header = self.hdr.get()
        except Exception:
            return
        sr = int(self.sr * speed)
        self.sstv_busy = True

        def work():
            try:
                sstv = __import__("sstv")
                wanted = None if mode.lower() in ("", "auto") else _a_mode_lookup(sstv, mode)[0]
                with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                    imgs = sstv.decode(y, sr, mode=wanted, header=header)
                self.sstv_res = imgs[-1] if imgs else None
            except Exception as e:
                self.sstv_res = None
                self.info.set(f"SSTV: {str(e)[:100]}" if "package" in str(e) else self.info.get())
            self.sstv_busy = False

        threading.Thread(target=work, daemon=True).start()

    def show_sstv(self):
        im = self.sstv_res
        if im is None or im is self.sstv_img:
            return
        self.sstv_img = im
        m = im.info.get("sstv_mode")
        name = str(m).split(".")[-1].replace("_", " ").title() if m is not None else "?"
        state = "complete" if im.info.get("sstv_complete", True) else "receiving..."
        self.info.set(f"SSTV: {name}, {im.size[0]}x{im.size[1]}, {state}")
        th = im.copy()
        th.thumbnail((480, 400))
        self._ph2 = self.ImageTk.PhotoImage(th)
        self.pic.configure(image=self._ph2, text="")


if __name__ == "__main__":
    if "--cli" in sys.argv or not HAVE_TK:
        if not HAVE_TK:
            print("tkinter isn't installed, so starting menu mode instead.")
        main()
    else:
        App().mainloop()
