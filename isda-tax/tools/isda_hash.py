#!/usr/bin/env python3
"""Clause-level SHA-256 fingerprints of the ISDA documents the Lean models cite.

This script contains no ISDA text. Run it on your own licensed copy of the PDF to check that the
models in this folder were written against the same edition and wording:

    python3 tools/isda_hash.py --check ISDA-HASHES.tsv master   PATH/2002-ISDA-Master-Agreement.pdf
    python3 tools/isda_hash.py --check ISDA-HASHES.tsv protocol PATH/2002-ISDA-Master-Agreement-Protocol.pdf

Other modes:  --ids 2(a)(iii) 5(c)   print the hash of each listed clause
              --list                 print every clause id the parser found (ids only, no text)
              --show ID              print one normalized clause to stdout, for checking on your own copy

Extraction: `pdftotext -layout` (poppler). See ISDA-HASHES.md for the full rule.
"""
import argparse, hashlib, re, subprocess, sys, unicodedata

ROMAN = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii", "xiii", "xiv", "xv"]
LOWER = [chr(c) for c in range(ord("a"), ord("z") + 1)]
UPPER = [chr(c) for c in range(ord("A"), ord("Z") + 1)]
DIGIT = [str(n) for n in range(1, 30)]
# depth 1 = letter (a), 2 = roman (i), 3 = digit (1), 4 = capital (A); depth 0 = section / annex
SEQ = {1: LOWER, 2: ROMAN, 3: DIGIT, 4: UPPER}

TOP_RE = re.compile(r"^\s*(\d{1,2})\.\s{2,}\S")          # "5.      Events of Default ..."
ANNEX_RE = re.compile(r"^\s*ANNEX\s+(\d{1,2})\s*$")      # "ANNEX 5" on a line by itself
LABEL_RE = re.compile(r"^\s*\(([0-9]{1,2}|[a-z]{1,4}|[A-Z])\)\s{2,}\S")  # "(iii)    Each ..."
STOP_RE = re.compile(r"^\s*IN WITNESS WHEREOF")          # testimonium ends the last section
DROP_RE = [re.compile(r"^\s*\d{1,3}\s*$"),               # page numbers
           re.compile(r"^\s*Copyright\s+©")]              # page footer

ASCII_MAP = {"‘": "'", "’": "'", "‚": "'", "‛": "'",
             "“": '"', "”": '"', "„": '"', "‟": '"',
             "‐": "-", "‑": "-", "‒": "-", "–": "-", "—": "-",
             "―": "-", "−": "-", " ": " "}


def extract(pdf):
    out = subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", pdf, "-"],
                         check=True, capture_output=True).stdout.decode("utf-8")
    return out.replace("\f", "\n").split("\n")


def normalize(lines):
    s = "\n".join(lines)
    s = unicodedata.normalize("NFKC", s)
    s = "".join(ASCII_MAP.get(ch, ch) for ch in s)
    s = re.sub(r"(?<=[A-Za-z])-[ \t]*\n[ \t]*(?=[a-z])", "", s)   # hyphenation at a line break
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def parse(lines):
    """Return {clause id: (start line, end line)}; end is exclusive."""
    lines = [("" if any(r.match(l) for r in DROP_RE) else l) for l in lines]
    heads = []          # (line no, id, depth)
    path = []           # current labels, path[0] is the section / annex
    indent = {}         # depth -> indentation of the open label at that depth
    for n, l in enumerate(lines):
        if STOP_RE.match(l):
            heads.append((n, None, 0)); path = []; continue
        m = ANNEX_RE.match(l)
        if m:
            heads.append((n, "Annex " + m.group(1), 0)); path = ["Annex " + m.group(1)]; continue
        m = TOP_RE.match(l)
        if m:
            k = m.group(1)
            nxt = "1" if not path or path[0].startswith("Annex") else str(int(path[0]) + 1)
            if k == nxt and not (path and path[0].startswith("Annex")):
                heads.append((n, k, 0)); path = [k]; continue
        m = LABEL_RE.match(l)
        if m and path:
            lab = m.group(1)
            # candidates, preferred first: next sibling at the deepest open level, first child,
            # then next siblings at shallower levels
            def nxt(d):
                seq = SEQ[d]
                i = seq.index(path[d]) + 1 if path[d] in seq else len(seq)
                return [(d, seq[i])] if i < len(seq) else []
            deepest = len(path) - 1
            cands = nxt(deepest) if deepest >= 1 else []
            if deepest + 1 in SEQ:
                cands.append((deepest + 1, SEQ[deepest + 1][0]))
            for d in range(deepest - 1, 0, -1):
                cands += nxt(d)
            hits = [d for d, want in cands if want == lab]
            if lab == "i" and len(hits) > 1:
                # "(i)" right after "(h)": a roman first child if indented deeper than "(h)"
                ind = len(l) - len(l.lstrip())
                letter_ind = indent.get(1, 0)
                roman = [d for d in hits if SEQ[d] is ROMAN]
                if roman and ind > letter_ind:
                    hits = roman
                else:
                    hits = [d for d in hits if SEQ[d] is not ROMAN]
            hit = hits[0] if hits else None
            if hit is not None:
                path = path[:hit] + [lab]
                indent[hit] = len(l) - len(l.lstrip())
                heads.append((n, clause_id(path), hit))
    spans = {}
    for i, (n, cid, depth) in enumerate(heads):
        if cid is None:
            continue
        end = len(lines)
        for n2, _, d2 in heads[i + 1:]:
            if d2 <= depth:
                end = n2; break
        spans[cid] = (n, end)
    return lines, spans


def clause_id(path):
    return path[0] + "".join("(%s)" % p for p in path[1:])


def digest(lines, span):
    return hashlib.sha256(normalize(lines[span[0]:span[1]]).encode("utf-8")).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("doc", choices=["master", "protocol"])
    ap.add_argument("pdf")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--ids", nargs="+")
    g.add_argument("--check")
    g.add_argument("--list", action="store_true")
    g.add_argument("--show")
    a = ap.parse_args()
    lines, spans = parse(extract(a.pdf))
    if a.list:
        print("\n".join(spans)); return 0
    if a.show:
        print(normalize(lines[slice(*spans[a.show])])); return 0
    if a.ids:
        for cid in a.ids:
            print("%s\t%s" % (cid, digest(lines, spans[cid]) if cid in spans else "NOT FOUND"))
        return 0
    want = {"master": "2002 Master Agreement", "protocol": "2002 Master Agreement Protocol"}[a.doc]
    bad = total = 0
    for row in open(a.check, encoding="utf-8"):
        f = row.rstrip("\n").split("\t")
        if not row.strip() or row.startswith("#") or f[0] == "document" or f[0] != want:
            continue
        total += 1
        cid, h = f[2], f[-1]          # the hashed span (inline sub-clauses hash their parent)
        got = digest(lines, spans[cid]) if cid in spans else "NOT FOUND"
        ok = got == h
        bad += not ok
        print("%-4s %-18s %s" % ("ok" if ok else "FAIL", f[1], "" if ok else got))
    print("%d of %d clauses match" % (total - bad, total))
    return 1 if bad or not total else 0


if __name__ == "__main__":
    sys.exit(main())
