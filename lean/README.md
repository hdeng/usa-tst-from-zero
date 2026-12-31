# Lean proofs

Each file `PNNN.lean` proves one USA TST problem in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4). `NNN` is the problem's number on the map of all 127. The main theorem is named after the problem, for example `tst2008_p4`, and its comment gives the problem in words.

Lean confirms the statement written in the file. Each statement was compared with the original problem by an AI, not by a human expert. A Lean proof can follow a different route from the film or lab for the same problem.

## Check a proof yourself

- Lean `leanprover/lean4:v4.38.0-rc2`
- Mathlib commit `beeca7a23beca70f010006913e43518d951dc419`

```
git clone https://github.com/leanprover-community/mathlib4
cd mathlib4
git checkout beeca7a23beca70f010006913e43518d951dc419
lake exe cache get
lake env lean path/to/P010.lean
```

No error message means that the proof is accepted. To see what a proof relies on, add `#print axioms` and the theorem's name at the end of the file. It should list at most `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms, and never `sorryAx`.
