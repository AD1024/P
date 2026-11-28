#!/usr/bin/env python3
"""Give a step its own proof.

usage: python3 wip/epaxos/unframe.py <lemma> <event> '<tactic line>' ['<tactic line>' …]

Moves <event> out of `<lemma>_frame …` in steps/<lemma>.txt and appends

    <lemma>_step <event> =>
      <tactic line>
      …
      clear_premises
      pverify_auto

An existing proof of that step is replaced. The premises of the lemma's `using` list are in
scope as `h_<premise lemma>`, e.g. `have h1 := owners.rc_owner h_owners`.
"""
import os
import re
import sys
import textwrap

D = os.path.dirname(os.path.abspath(__file__))
if len(sys.argv) < 4:
    sys.exit(__doc__)
t, ev, lines = sys.argv[1], sys.argv[2], sys.argv[3:]
p = os.path.join(D, 'steps', t + '.txt')
s = open(p).read()
parts = [b.strip('\n') for b in re.split(r'\n(?=\w+_(?:step|entry|frame) )', '\n' + s)
         if b.strip()]
out = []
for b in parts:
    m = re.match(r'(\w+)_frame ((?:\w+\s*)+)$', b)
    if m:
        evs = [e for e in m.group(2).split() if e != ev]
        out.append('\n'.join(textwrap.wrap(f'{t}_frame ' + ' '.join(evs), width=98,
                                           subsequent_indent='  ', break_long_words=False)))
    elif re.match(rf'{t}_step {ev} =>', b):
        continue
    else:
        out.append(b)
body = ''.join('  ' + l + '\n' for l in lines)
out.append(f'{t}_step {ev} =>\n{body}  clear_premises\n  pverify_auto')
open(p, 'w').write('\n\n'.join(out) + '\n')
print(t, ev, 'now has its own proof')
