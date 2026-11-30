# ISDA clause fingerprints

The Lean in this folder models clauses of two ISDA documents:

- the **2002 ISDA Master Agreement** (with Schedule), and
- the **2002 Master Agreement Protocol** (published 2003).

`IRS.lean` also cites the **2006 ISDA Definitions** (Sections 4.12, 4.16, 5.1, 6.1, 6.4 and 8.1).
Those citations come from public descriptions of the booklet, which we have not checked against a
licensed copy, so the table has no rows for it yet.

ISDA owns that text, and none of it is in this repository: the models paraphrase and cite by section.
So that anyone holding a licensed copy can check that the models were written against the same
edition and wording, [`ISDA-HASHES.tsv`](ISDA-HASHES.tsv) gives one SHA-256 hash per modelled
clause, with the Lean file and definitions that model it.

## Check your copy

```
python3 tools/isda_hash.py --check ISDA-HASHES.tsv master   path/to/2002-ISDA-Master-Agreement.pdf
python3 tools/isda_hash.py --check ISDA-HASHES.tsv protocol path/to/2002-ISDA-Master-Agreement-Protocol.pdf
```

The script needs Python 3 and poppler's `pdftotext`. It contains no ISDA text. The hashes were made
with pdftotext 25.12.0. A different PDF printing of the same text may still fail if its layout
differs (for example, where a page break falls inside a clause or its labels are set differently). In
that case, `--show ID` prints the normalized clause from your copy so you can compare it with the
printed form.

## Columns

| column | meaning |
|---|---|
| document | `2002 Master Agreement` or `2002 Master Agreement Protocol` |
| section | the section the Lean cites, e.g. `6(b)(iv)(1)`, `Annex 5(c)` |
| hashed span | the clause that was hashed. It differs from `section` only for run-in sub-clauses that have no heading of their own (2(a)(iii)(1), 5(a)(vii)(1), 5(a)(vii)(4)(B), 6(e)(iv)(2)). These are hashed as part of the enclosing clause. |
| Lean file: definitions | where the clause is modelled (up to four definitions per file; "module doc" is the file's header comment) |
| sha256 | hex SHA-256 of the normalized span, UTF-8 encoded |

## The rule

1. **Extract.** `pdftotext -layout -enc UTF-8 FILE.pdf -`. Form feeds count as line breaks.
2. **Drop page furniture.** Blank out any line that is only a page number (1–3 digits) or that begins
   with `Copyright ©`.
3. **Find headings.** A heading is a line that starts (after indentation) with one of:
   - a section number `N.` followed by two or more spaces, accepted only if it is the next section
     number in order (1, 2, 3, …);
   - `ANNEX N` alone on its line (Protocol annexes);
   - a label `(a)`, `(i)`, `(1)` or `(A)` followed by two or more spaces, accepted only if it is the
     next sibling of an open label, or the first child of the deepest open label. Depths, from the
     top: section or annex → (a) → (i) → (1) → (A). Where `(i)` could be either the letter after
     `(h)` or the first roman sub-clause of `(h)`, it is the sub-clause if indented further than `(h)`.

   Labels that appear inside a line (run-in sub-clauses such as "… subject to (1) … (2) …") are not
   headings.
4. **Span.** A clause runs from its heading line through the line before the next heading at the
   same or a shallower depth, so it includes its sub-clauses. A line beginning `IN WITNESS WHEREOF`
   ends the last section.
5. **Normalize** the span's lines, joined with `\n`:
   1. Unicode NFKC;
   2. curly single and double quotes to `'` and `"`; hyphen, en, em and horizontal-bar dashes and the
      minus sign to `-`; no-break space to a space;
   3. remove line-break hyphenation: a `-` that follows a letter and ends a line, where the next line
      starts with a lowercase letter, is deleted along with the line break;
   4. collapse every run of whitespace to one space; trim.
6. **Hash** the result: SHA-256 of its UTF-8 bytes.

Only clause-level hashes are published. No per-sentence or per-word hashes, lengths or excerpts
are published, and the script prints clause text only when you run `--show` on your own copy.

## Self-check

Run on the PDFs the models were written from (November 2026):

```
2002 Master Agreement:          41 of 41 clauses match
2002 Master Agreement Protocol:  2 of 2 clauses match
```
