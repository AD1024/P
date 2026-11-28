#!/usr/bin/env python3
"""Check the hand-stated obligations of a lemma one step at a time, each in its own file.

usage: python3 wip/epaxos/check_steps.py <lemma> [-P n] [-T seconds] [--only ev1,ev2,…]

  <lemma>   a file of steps/ without `.txt` (voters, phase1, …, safety), or `handlers`
  -P n      how many steps at once (default 4; a step uses up to two cores)
  -T s      wall-clock cap per step (default 300): a step that passes takes 15–160 s, and one
            that runs longer is stalled, not slow
  --only    only these steps (event names, `Replica`, `Env`)

A `<T>_frame ev…` command is checked as one step per event, plus the two entries. Each step
is compiled as `.lake/epaxos-steps/<lemma>_<step>.lean` (model + shared lemmas + the step),
with a 10 s solver timeout and no counterexample search, so a step that lacks a premise
fails quickly. Output: ok / FAIL, seconds, the invariants left unsolved, and how many goals
were closed on the solver's word (`trusted`). Read `.lake/epaxos-steps/<lemma>_<step>.out`
for the goals.
"""
import concurrent.futures as cf
import glob
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen  # noqa: E402

ROOT = gen.ROOT
WORK = os.path.join(ROOT, '.lake', 'epaxos-steps')
EXTRA = {'ordering': ['proofs8.lean.in'], 'witnesses': ['proofs9.lean.in'],
         'safety': [f'proofs{k}.lean.in' for k in (1, 2, 3, 4, 5)] + ['proofsS.lean.in']}


def lean_env():
    env = dict(os.environ)
    def lake(var):
        return subprocess.run(['lake', 'env', 'printenv', var], cwd=ROOT, capture_output=True,
                              text=True, check=True).stdout.strip()
    env['LEAN_PATH'] = lake('LEAN_PATH')
    env['PATH'] = os.path.join(ROOT, '.lake', 'build', 'bin') + os.pathsep + lake('PATH')
    return env


def blocks_of(lemma, only):
    if lemma == 'handlers':
        return [('handlers_all', gen.body('proofs6.lean.in') + '\n' + gen.body('proofs7.lean.in'))]
    txt = gen.rd(f'steps/{lemma}.txt')
    parts = [b.strip('\n') for b in re.split(r'\n(?=\w+_(?:step|entry|frame) )', '\n' + txt)
             if b.strip()]
    out = []
    for b in parts:
        m = re.match(r'(\w+)_frame ((?:\w+\s*)+)$', b)
        if m:
            t = m.group(1)
            for ev in m.group(2).split():
                out.append((f'{t}_{ev}', f'{t}_step {ev} =>\n  clear_premises\n  pverify_auto'))
            for mach in ('Replica', 'Env'):
                out.append((f'{t}_{mach}',
                            f'{t}_entry {mach} =>\n  clear_premises\n  pverify_auto'))
        else:
            m = re.match(r'(\w+)_(?:step|entry) (\w+) =>', b)
            out.append((f'{m.group(1)}_{m.group(2)}', b))
    if only:
        out = [x for x in out if x[0].split('_', 1)[1] in only]
    return out


def main():
    args = sys.argv[1:]
    if not args or args[0].startswith('-'):
        sys.exit(__doc__)
    lemma = args[0]
    P = int(args[args.index('-P') + 1]) if '-P' in args else 4
    cap = int(args[args.index('-T') + 1]) if '-T' in args else 300
    only = args[args.index('--only') + 1].split(',') if '--only' in args else None
    os.makedirs(WORK, exist_ok=True)
    env = lean_env()
    plugin = glob.glob(os.path.join(ROOT, '.lake', 'packages', 'crush', '.lake', 'build', 'lib',
                                    'libcrush_Crush.*'))
    cmd = ['lean'] + ([f'--plugin={plugin[0]}'] if plugin else []) + [
        '-Dexperimental.intrinsic=true', '-Dpp.unicode.fun=true',
        '-Dweak.pverify.timeout=10', '-Dweak.pverify.cex=false']
    base = gen.model_text() + gen.in_namespace(
        [gen.body('proofs0.lean.in'), gen.projections_text(), gen.macros_text()]
        + [gen.body(e) for e in EXTRA.get(lemma, [])])

    def run(x):
        tag, b = x
        f = os.path.join(WORK, tag + '.lean')
        open(f, 'w').write(base + gen.in_namespace([b]))
        t0 = time.time()
        try:
            r = subprocess.run(cmd + [os.path.basename(f)], cwd=WORK, env=env,
                               capture_output=True, text=True, timeout=cap)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            subprocess.run(['pkill', '-f', os.path.basename(f)])
            out = f'{os.path.basename(f)}:1:0: error: killed after {cap} s\n'
        open(f[:-5] + '.out', 'w').write(out)
        errs = [l for l in out.split('\n') if re.search(r'\berror\b', l) and 'warning:' not in l]
        cases = sorted(set(re.findall(r'case pv_inv\.«?(\w+?)(?:\._@|\b)', out)))
        trusted = len(re.findall(r'closing with the `crushSorry` axiom', out))
        return tag, time.time() - t0, errs, cases, trusted

    n_ok = n_fail = 0
    with cf.ThreadPoolExecutor(P) as ex:
        for tag, dt, errs, cases, trusted in ex.map(run, blocks_of(lemma, only)):
            ok = not errs
            n_ok += ok
            n_fail += not ok
            note = ' '.join(cases) if cases else (errs[0][:110] if errs else '')
            if trusted:
                note += f'  [{trusted} goals trusted]'
            print(f'{"ok  " if ok else "FAIL"} {tag:40s} {dt:6.0f}s  {note}', flush=True)
    print(f'== {lemma}: {n_ok} ok, {n_fail} fail')


if __name__ == '__main__':
    main()
