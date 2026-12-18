#!/usr/bin/env python3
"""Render the thesis ledger into Verso, or verify that the checked-in rendering agrees."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def render(entries):
    lines = ['import VersoManual', 'open Verso.Genre Manual InlineLean', '',
             '#doc (Manual) "Coverage of the original thesis" =>',
             '%%%', 'tag := "coverage"', '%%%', '',
             '*The complete formalization is not finished.*', '',
             'The ledger covers all 69 numbered results in original Chapters 2--6.',
             'Verified means that the entire original assertion has a checked declaration.',
             'Partial means that a genuine subresult or an explicitly conditional version is proved.',
             'Pending means that no complete Lean proof is claimed.', '',
             'The unnumbered examples, external classification theorems, and referenced constructions',
             'are additional obligations. Counting the numbered results does not cover every',
             'mathematical assertion in the dissertation.', '']
    for chapter in range(2, 7):
        lines += [f'# Original Chapter {chapter}', '',
                  ':::table +header (align := left)', '*', '  * Result', '  * Status', '  * Current scope']
        for entry in entries:
            if int(entry['result'].split('.')[0]) != chapter:
                continue
            lines += ['*', f"  * {entry['result']}: {entry['title']}",
                      f"  * {entry['status'].capitalize()}", f"  * {entry['note']}"]
        lines += [':::', '']
    lines += ['# What completion requires', '',
              'Each pending result needs a mathematical statement, a proof accepted by Lean,',
              'and an explicit correspondence to the original hypotheses. Most partial entries in',
              'Chapters 2 and 3 are proved for symmetric schemes, where the primitive idempotents',
              'are constructed over the reals; the complex (non-symmetric) theory is pending.',
              'Strong LP duality, the Johnson eigenmatrices, polynomial schemes, MacWilliams',
              'duality, and the perfect-code classification are substantial remaining work.', '',
              'Historical conjectures are not entered as theorems. The known numerical discrepancy',
              'on printed page 50 is treated by a separately checked rational certificate.', '',
              '# Proof policy', '',
              'The library uses ordinary Lean kernel checking and standard foundational axioms only.',
              'The audit rejects project-defined axioms, `sorryAx`, and computational proof oracles.',
              'An unproved theorem is recorded in this ledger instead of being admitted into Lean.', '']
    return '\n'.join(lines)

def main():
    entries = json.loads((ROOT / 'coverage.json').read_text())
    expected = [f'{c}.{i}' for c, last in [(2,9),(3,15),(4,7),(5,26),(6,12)] for i in range(1,last+1)]
    assert [e['result'] for e in entries] == expected, 'Missing, reordered, or duplicate thesis result'
    assert all(e['status'] in ['verified', 'partial', 'pending'] for e in entries)
    assert all(e['declarations'] for e in entries if e['status'] != 'pending')
    dest = ROOT / 'DelsarteBook/Status.lean'
    output = render(entries)
    if '--check' in sys.argv:
        assert dest.read_text() == output, 'Run python3 scripts/coverage.py to update the Verso ledger'
    else:
        dest.write_text(output)
    counts = {s: sum(e['status'] == s for e in entries) for s in ['verified','partial','pending']}
    print(f'69 original results: {counts}')

if __name__ == '__main__':
    main()
