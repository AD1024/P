#!/usr/bin/env python3
"""Assemble the EPaxos example from the pieces in this directory.

usage: python3 wip/epaxos/gen.py            (from anywhere)

Writes, under Src/PLean/Examples/:
  EPaxos.lean                  imports the step modules, runs `#pverify EPaxos`
  EPaxos/Model.lean            header.lean.in + head.lean.in + invs1/2.lean.in
  EPaxos/Basics.lean           proofs0 + the projections `L.inv` + the step macros
  EPaxos/Agreement.lean        proofs1..5 (the hand-proved argument)
  EPaxos/Steps/<Lemma>.lean    steps/<lemma>.txt (+ proofs8 / proofs9 / proofsS)
  EPaxos/Steps/Handlers.lean   proofs6 + proofs7

The projections and the per-lemma macros (`<T>_step`, `<T>_entry`, `<T>_frame`) are generated
from the invariants and the `using` lists of invs1/2.lean.in, so rerun this after any change
to them. Edit the pieces here, not the files under Examples/.
"""
import os, re, sys, textwrap

D = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(D))          # Src/PLean
M = 'Examples.EPaxos'

# The lemmas whose obligations are stated by hand, with what their module needs besides Basics.
STEPS = [
    ('Initial', 'initial', [], 'the initial payload and dependencies of a command'),
    ('Values', 'values', [], 'payloads other than `⊥` and `Nop`'),
    ('Voters', 'voters', [], 'what a `PreAcceptOK` says about its sender'),
    ('Witnesses', 'witnesses', ['proofs9.lean.in'], 'the message behind an entry of a record'),
    ('Ordering', 'ordering', ['proofs8.lean.in'], 'Invariant 8'),
    ('Phase1', 'phase1', [], 'the replies to a `PreAccept`'),
    ('Votes', 'votes', [], '`Accept`s and votes'),
    ('Accepted', 'accepted', [], 'accepted records and the replies that report them'),
    ('Promises', 'promises', [], 'what a `RecoverOK` says about its sender'),
    ('Recovery', 'recovery', [], 'the replies to a `Recover`'),
    ('Decisions', 'decisions', [], 'where a committed value comes from'),
    ('Evidence', 'evidence', [], 'how a recovery ended'),
    ('Waiting', 'waiting', [], '`Waiting` messages'),
    ('Entries', 'entries', [], 'the entries of a `ValidateOK`'),
    ('Fastpath', 'fastpath', [], 'the initial coordinator after the fast path'),
]
MACRO_LEMMAS = [s[1] for s in STEPS] + ['safety']


def rd(n):
    return open(os.path.join(D, n)).read()


def body(n):
    """A piece without its own `namespace EPaxos … end EPaxos`."""
    s = rd(n)
    s = re.sub(r'\A\s*namespace EPaxos\nopen PLean Std\.WP\n', '\n', s)
    s = re.sub(r'\nend EPaxos\s*\Z', '\n', s)
    return s.strip('\n') + '\n'


def invariants_and_using():
    src = rd('invs1.lean.in') + rd('invs2.lean.in')
    invs = {}
    order = []
    for m in re.finditer(r'^  (Lemma|Theorem) (\w+) \{\n(.*?)^  \}', src, re.S | re.M):
        invs[m.group(2)] = re.findall(r'^    invariant (\w+)', m.group(3), re.M)
        order.append(m.group(2))
    using = {}
    proof = src[src.index('  Proof {'):]
    for m in re.finditer(r'prove (\w+)(?: using ([\w,\s]+?))? ;', proof):
        using[m.group(1)] = [x.strip() for x in (m.group(2) or '').replace('\n', ' ').split(',')
                             if x.strip()]
    return invs, using, order


def projections_text():
    """`L.inv : L g → inv g` for every invariant of every lemma."""
    invs, _, order = invariants_and_using()
    out = ['/-! ## The invariants of each lemma',
           '',
           '`L.inv : L g → inv g`, for each invariant `inv` of a lemma `L`. -/',
           '',
           'open Lean in',
           '/-- `projections L : inv₁ … invₙ` declares `L.invᵢ`, the `i`-th conjunct of `L g`. -/',
           'local macro "projections " lem:ident " : " invs:ident* : command => do',
           '  let n := invs.size',
           '  let mut cmds : Array (TSyntax `command) := #[]',
           '  for j in [0:n] do',
           '    let mut t : TSyntax `term ← `(h)',
           '    for _ in [0:j] do',
           '      t ← `(($t).2)',
           '    if j + 1 < n then',
           '      t ← `(($t).1)',
           '    let name := mkIdent (lem.getId ++ invs[j]!.getId)',
           '    cmds := cmds.push (← `(theorem $name {g : GW} (h : $lem g) : $(invs[j]!) g := $t))',
           '  return ⟨mkNullNode cmds⟩',
           '']
    for lem in order:
        line = f'projections {lem} : ' + ' '.join(invs[lem])
        out += textwrap.wrap(line, width=98, subsequent_indent='  ', break_long_words=False)
    return '\n'.join(out) + '\n'


def macros_text():
    """macros.lean.in, then `<T>_step` / `<T>_entry` / `<T>_frame` for each lemma."""
    invs, using, _ = invariants_and_using()
    out = [body('macros.lean.in').rstrip('\n'), '']

    def wrap(prefix, words, indent):
        return textwrap.wrap(prefix + ' '.join(words), width=98, initial_indent='      ',
                             subsequent_indent=indent, break_long_words=False)
    for t in MACRO_LEMMAS:
        for kind, arg, tail in (('step', 'ev:ident " => " tac:tacticSeq', 'at $ev => $tac)'),
                                ('entry', 'mach:ident " => " tac:tacticSeq', 'at $mach => $tac)'),
                                ('frame', 'evs:ident*', 'at $evs*)')):
            out.append(f'scoped macro "{t}_{kind} " {arg} : command =>')
            first = wrap(f'lemma_{kind} {t} using ', using[t], '        ')
            first[0] = '  `(' + first[0].lstrip()
            out += first
            out += wrap('proves ', invs[t], '        ')
            out.append(f'      {tail}')
            out.append('')
    return '\n'.join(out).rstrip('\n') + '\n'


def steps(t):
    return rd(f'steps/{t}.txt').strip('\n') + '\n'


def in_namespace(parts):
    return ('\nnamespace EPaxos\nopen PLean Std.WP\n\n'
            + '\n'.join(p.strip('\n') + '\n' for p in parts) + '\nend EPaxos\n')


def model_text():
    head = rd('head.lean.in')
    assert head.startswith('import PLean\n')
    return rd('header.lean.in') + head + rd('invs1.lean.in') + rd('invs2.lean.in')


def modules():
    """{path under Examples/: text} for the whole example."""
    files = {}

    def module(path, imports, doc, parts):
        files[path] = (doc.strip('\n') + '\n' + ''.join(f'import {i}\n' for i in imports)
                       + in_namespace(parts))

    files['EPaxos/Model.lean'] = model_text()
    module('EPaxos/Basics.lean', [M + '.Model'], '''/-
EPaxos*: what the proofs share. Lemmas about sets, maps and the model's functions; the
initial worlds; a name for each invariant of a lemma; and the commands that state an
obligation.
-/''', [body('proofs0.lean.in'), projections_text(), macros_text()])
    module('EPaxos/Agreement.lean', [M + '.Basics'], '''/-
EPaxos*: the argument for Agreement, as lemmas about one world. See `Examples/EPaxos/Model.lean`
for the outline.
-/''', [body(f'proofs{k}.lean.in') for k in (1, 2, 3, 4, 5)])
    mods = []
    for name, t, extra, what in STEPS:
        module(f'EPaxos/Steps/{name}.lean', [M + '.Basics'], f'''/-
EPaxos*: the obligations of the lemma `{t}` ({what}), each with the premises it needs.
-/''', [body(e) for e in extra] + [steps(t)])
        mods.append(f'{M}.Steps.{name}')
    module('EPaxos/Steps/Safety.lean', [M + '.Agreement'], '''/-
EPaxos*: the obligations of the theorem `safety`. The steps that propose or decide take the
lemmas of `Examples/EPaxos/Agreement.lean` in place of the invariants; the other steps decide
nothing, and `safety` carries over on its own.
-/''', [body('proofsS.lean.in'), steps('safety')])
    mods.append(f'{M}.Steps.Safety')
    module('EPaxos/Steps/Handlers.lean', [M + '.Basics'], '''/-
EPaxos*: no step fails, and `Env` receives no message.
-/''', [body('proofs6.lean.in'), body('proofs7.lean.in')])
    mods.append(f'{M}.Steps.Handlers')
    files['EPaxos.lean'] = '''/-
EPaxos*: the corrected Egalitarian Paxos of Ryabinin, Gotsman and Sutra (OPODIS 2025), and a
proof of its Agreement property.

- `Examples/EPaxos/Model.lean`: the protocol, its invariants, and an outline of the proof;
- `Examples/EPaxos/Basics.lean`, `Examples/EPaxos/Agreement.lean`: the lemmas proved by hand;
- `Examples/EPaxos/Steps/`: the obligations that are stated by hand, one file per lemma.

`#pverify` proves the remaining obligations and assembles `EPaxos.safe` and
`EPaxos.safety_holds`.
-/
''' + ''.join(f'import {m}\n' for m in mods) + '\n#pverify EPaxos\n'
    return files


if __name__ == '__main__':
    out = os.path.join(ROOT, 'Examples')
    total = 0
    for path, text in modules().items():
        p = os.path.join(out, path)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w').write(text)
        total += len(text.splitlines())
    print(len(modules()), 'modules,', total, 'lines, under', out)
