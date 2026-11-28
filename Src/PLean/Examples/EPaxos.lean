/-
EPaxos*: the corrected Egalitarian Paxos of Ryabinin, Gotsman and Sutra (OPODIS 2025), and a
proof of its Agreement property.

- `Examples/EPaxos/Model.lean`: the protocol, its invariants, and an outline of the proof;
- `Examples/EPaxos/Basics.lean`, `Examples/EPaxos/Agreement.lean`: the lemmas proved by hand;
- `Examples/EPaxos/Steps/`: the obligations that are stated by hand, one file per lemma.

`#pverify` proves the remaining obligations and assembles `EPaxos.safe` and
`EPaxos.safety_holds`.
-/
import Examples.EPaxos.Steps.Initial
import Examples.EPaxos.Steps.Values
import Examples.EPaxos.Steps.Voters
import Examples.EPaxos.Steps.Witnesses
import Examples.EPaxos.Steps.Ordering
import Examples.EPaxos.Steps.Phase1
import Examples.EPaxos.Steps.Votes
import Examples.EPaxos.Steps.Accepted
import Examples.EPaxos.Steps.Promises
import Examples.EPaxos.Steps.Recovery
import Examples.EPaxos.Steps.Decisions
import Examples.EPaxos.Steps.Evidence
import Examples.EPaxos.Steps.Waiting
import Examples.EPaxos.Steps.Entries
import Examples.EPaxos.Steps.Fastpath
import Examples.EPaxos.Steps.Safety
import Examples.EPaxos.Steps.Handlers

#pverify EPaxos
