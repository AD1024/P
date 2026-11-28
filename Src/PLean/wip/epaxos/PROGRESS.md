# EPaxos\* in PLean: progress and what remains

State of 2026-11-28, branch `dev/p-lean-epaxos`. The model is written, the argument for
Agreement is proved by hand and compiles, and 105 of the 663 obligations (about a third of
those stated by hand) pass one at a time on the current model. **The module has not been verified end to end:
`#pverify EPaxos` has never run on the whole thing, so `EPaxos.safe` does not exist yet.**

## What this is

A PLean model of EPaxos\*, the corrected Egalitarian Paxos of

- F. Ryabinin, A. Gotsman, P. Sutra, "Making Democracy Work: Fixing and Simplifying
  Egalitarian Paxos", OPODIS 2025, doi:10.4230/LIPIcs.OPODIS.2025.22; extended version
  arXiv:2511.02743 (Appendix D has the proofs). The authors' TLA+ of the commit and recovery
  protocols is the ancillary file
  `https://arxiv.org/src/2511.02743v3/anc/EPaxosCommitWithRecovery.tla`.
- P. Sutra, "On the correctness of Egalitarian Paxos", IPL 156 (2020), arXiv:1906.10917, is
  the paper that found the flaw EPaxos\* repairs. Both are cited in the header of
  `Examples/EPaxos/Model.lean`.

The property is the paper's Invariant 1 (the TLA+'s `Agreement`): two replicas that committed
a command hold the same payload and the same dependencies for it. Neither paper nor TLA+ file
is in the repository.

## Layout

The example is several modules, like `Examples/PingPong/`:

| Module | Content |
|---|---|
| `Examples/EPaxos/Model.lean` | the protocol, 241 invariants in 25 lemmas and one theorem, the `Proof` block, `#gen_module` |
| `Examples/EPaxos/Basics.lean` | set / map / fold lemmas, three base cases, `L.inv` projections, the step macros |
| `Examples/EPaxos/Agreement.lean` | the hand-proved argument (about 1,700 lines) |
| `Examples/EPaxos/Steps/<Lemma>.lean` | the obligations of a lemma, stated by hand |
| `Examples/EPaxos/Steps/Handlers.lean` | no handler fails; `Env` receives nothing |
| `Examples/EPaxos.lean` | imports the step modules and runs `#pverify EPaxos` |

**These files are generated.** The sources are the pieces in this directory, and
`gen.py` assembles them:

- `header.lean.in`, `head.lean.in`, `invs1.lean.in`, `invs2.lean.in`: the model file;
- `proofs0` (shared lemmas), `proofs1..5` (the argument), `proofs6/7` (handlers),
  `proofs8/9/S` (helpers for `ordering`, `witnesses`, `safety`), `macros.lean.in`;
- `steps/<lemma>.txt`: the per-step proofs;
- `exec/` (a harness that runs the model), `audit/Init.lean.in` (the initial conditions have
  a model).

Once the example verifies, either keep generating or delete `wip/` and maintain the files
under `Examples/` by hand.

## How to work on it

```bash
cd Src/PLean
export PATH=$PWD/.lake/build/bin:$PATH
python3 wip/epaxos/gen.py                           # regenerate Examples/EPaxos*
python3 wip/epaxos/check_steps.py recovery -P 8     # every step of a lemma, one file each
python3 wip/epaxos/check_steps.py recovery --only eRecoverOK,Env
python3 wip/epaxos/unframe.py recovery eRecoverOK 'have h1 := promises.promise_unique h_promises'
lake build Examples.EPaxos.Agreement                # model + hand proofs: 10 s
lake build Examples.EPaxos.Steps.Voters             # one lemma's obligations
lake build Examples.EPaxos                          # everything, then #pverify
./wip/epaxos/exec/replay.sh                         # run the paper's scenarios on the model
```

`check_steps.py` kills a step after 5 minutes (`-T`) and gives the solvers 10 s per call. A
step that passes took 15–160 s on a loaded 10-core Mac; nothing that ran longer ever passed.

### How a lemma's obligations are stated

`prove T using P₁, … ;` gives each obligation of `T` the hypotheses `T ∧ P₁ ∧ …`. With all of
them, normalising the hypotheses for each goal takes minutes per obligation, so every
obligation of a lemma with a `using` list is stated by hand and keeps only what it needs.
In `steps/<T>.txt`:

```
T_frame ev₁ ev₂ …        -- steps (and both entries) on which T carries over on its own

T_step ev =>             -- a step that needs something
  have h1 := owners.rc_owner h_owners      -- premises are named h_<lemma>; hT is T itself
  clear_premises                           -- drops hInv and every h_<lemma>
  pverify_auto
```

To fix a failing step: read `.lake/epaxos-steps/<T>_<ev>.out` (it names the invariant,
`case pv_inv.<name>`, and shows the goal), find the invariant of a premise lemma that closes
it, and add it with `unframe.py`. A lemma that is not in `T`'s `using` list must be added to
it in `invs2.lean.in`; nothing else changes, since premises are found by name.

## Status of the 663 obligations

25 lemmas, the theorem `safety` and the automatic `NoHalt`, each with 20 Replica steps, 2 entries and a base
case (621); 22 "handler does not fail"; 20 "`Env` never receives".

"Earlier version" below means the model before three changes made on 2026-11-28: 26
invariants split in two, 8 restated, and a new `Env` machine. Results from before must be
re-run.

### Stated by hand (`steps/`)

| Lemma | Checked on the current model | Notes |
|---|---|---|
| `voters` | 22 / 22 pass | |
| `phase1` | 21 / 22 pass | `Env` entry not re-run with the current `Env` |
| `votes` | 21 / 22 pass | `Env` entry not run; `eStartRecover` passes with 3 goals trusted |
| `accepted` | 21 / 22 pass | Replica entry not run |
| `fastpath` | 11 / 22 pass | the first 11 steps; the rest not run |
| `safety` | 8 / 22 pass | the hard ones (`eDecideRecover` 160 s, `eDecideValidate`, `eWaitLate`, `eCommit`, …); the others are the same patterns. All 22 passed on the earlier version |
| `ordering` (Invariant 8) | 1 / 22 pass | all 22 passed on the earlier version; `ePreAccept` was edited for the split invariants and not re-run |
| `witnesses` | 0 / 2 | both passed on the earlier version; its other 20 steps are left to `#pverify` |
| `promises` | not run | premises for `ePreAccept` confirmed earlier; those for `eRecover`, `eStartRecover` are my prediction |
| `recovery` | not run | premises for `eStartRecover`, `eRecoverOK` are my prediction |
| `initial`, `values` | not run | passed automatically (very slowly) on the earlier version; here every step is still in the `_frame` line |
| `waiting` | not run | never proved; every step still in the `_frame` line |
| `decisions`, `evidence`, `entries` | not run | never proved; every step still in the `_frame` line |
| `Steps/Handlers` (42) | not re-run | all 42 compiled on the earlier version in 3 minutes |

### Left to `#pverify`

`config`, `senders`, `routing`, `sizes`, `leaders`, `conflict_facts`, `set_facts`, `owners`,
`stages`, `records` (230 of 230 on the earlier version), `NoHalt` (never run), the base
cases, and 20 steps of `witnesses`. End to end, `#pverify` has only been run on 8
obligations of `voters`: it accepted the 5 hand-stated ones from the imported module and
proved the other 3, none trusted.

## What remains

1. **Finish the per-step checks**, lemma by lemma with `check_steps.py`: `promises`,
   `recovery`, the rest of `fastpath`, `waiting`, `initial`, `values`, `decisions`,
   `evidence`, `entries`; then re-run `ordering`, `witnesses`, `safety` and `handlers`.
   Expect the steps that create a record or send a message the lemma speaks of to need one
   to four premise invariants; the others carry over. My guesses, not checked:
   - `recovery`: as already written in `steps/recovery.txt`.
   - `decisions`: the steps that send `Commit` (`eDecidePreAccept`, `eDecideAccept`,
     `eDecideRecover`, `eWaitLate`) need `owners` (`pa_owner`, `ac_owner`, `rc_owner`),
     `leaders`, `stages`, `votes.own_vote`, `accepted.accepted_value` / `accepted_deps`, and
     `dst ∈ replicas`.
   - `evidence`: the steps that end a recovery (`eDecideRecover`, `eDecideValidate`,
     `eWait*`) need `owners`, `stages`, `records`, `decisions`.
   - `waiting`: `eDecideValidate` (sends `Waiting`) needs `evidence.rc_validating`,
     `evidence.rc_quorum`, `owners.rc_owner`.
   - `entries`: `eValidate` and the validation inside `eDecideRecover` need `set_facts`,
     `initial`, `records`, `decisions`.
   - `initial`, `values`: `eSubmit`, `ePreAccept`, `eValidate`, `eRecover`, `eStartRecover`,
     `eRecoverOK` and the proposing steps.
2. **One full run from an empty cache**: `rm -rf .lake/pverify`, `lake build Examples.EPaxos`,
   then read `.lake/pverify/EPaxos.txt`: 663 proved, how many trusted, and what `EPaxos.safe`
   assumes. The step modules build in parallel; I expect well under an hour on a fast machine.
3. **Audit**: `#print axioms EPaxos.safe` and `EPaxos.safety_holds`; `lake env leanchecker`
   one module at a time; `audit/Init.lean.in` (copy to a `.lean` file and compile after
   building the model: `∃ g, InitConditions g` for every parameter choice that meets the
   bound and has no `null` replica; it passed on the current model); `exec/replay.sh`.
4. **Tidy**: drop from each `using` list the lemmas no step uses; a last accuracy pass over
   `header.lean.in`; a row in `docs/STATUS.md` and a line in `README.md`.

## What to state when reporting the result

- The proof assumes the paper's **baseline** bound `n ≥ max {2e + f + 1, 2f + 1}`, although
  the model has the optimized protocol's lines. `rival_not_validated` needs `n - f > 2e`. At
  the optimized bound `n ≥ 2e + f - 1` the paper argues by induction on the length of the
  execution, which this proof does not have.
- A replica that has accepted or committed a command ignores a `Validate` for it (a guard the
  paper does not need, because its coordinator sends one `Validate` per replica).
- Only Agreement is proved. Visibility (Invariant 2) and the execution protocol are not
  modelled.
- The other deviations are listed in the header of `Model.lean`.

## Lessons that shaped the current form

- **A conclusion that mixes scalar facts with a set equality stalls the solvers.** As a
  hypothesis, `… → e.cmd = a.vcmd ∧ e.dep = a.vdeps` is instantiated only for a goal that names
  a member of the sets; the goals for the scalar half then cost 13 s each or fail. Such
  invariants are split (`…_value` / `…_deps`). One step went from 293 s to 71 s. The three
  invariants of `Theorem safety` stay combined; `safety_halves` gives their halves.
- **`is_Replica (leader i b) s` in a conclusion makes z3 explode** (537,000 instantiations in
  20 s): each instance is a new machine term for every machine-quantified hypothesis. The
  eight `…_leader` invariants say `leader i b ∈ replicas` instead, and a step that needs the
  conversion gets one instance (`have hme : dst ∈ replicas := (config.replicas_kind h_config
  dst).mpr hst`), never `config.replicas_kind` itself.
- **Facts about all sets** (`x ∈ unionOf a b ↔ …`) are given as an instance in the step that
  takes the union, not as an invariant.
- **`Env`** sends one message, chosen by its `kind` field. Ten sends in one entry made proof
  replay take minutes per goal, and a ten-way `if ($)` was worse.
- **Names in macros**: an identifier that passed through another macro's quotation carries
  hygiene marks; `plainName` (`eraseMacroScopes`) removes them. Without it the generated
  theorem names and `PostInv` strings were silently wrong and `#pverify` would have ignored
  every hand-stated obligation.
- **A `match` restated in another file is a different constant** than the one in a model
  `function`; the fold lemmas of `proofs0` go through the fold's step function instead.
- **When a step is slow, profile it**: `set_option pverify.profile true in pverify_auto`, then
  count the `pverify-time:` lines by the solver that closed the goal. Goals closed by `cvc5`
  rather than `z3 (5s)` are the ones to read.
