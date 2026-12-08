# Frame sets: Lean verification

[![Roadmap: which results of the paper are proved in Lean, and the status of every work item](docs/roadmap.svg)](ROADMAP.md)

**[Interactive map](https://claude.ai/artifact/66UjTACFWPVFs3n5aobyG8)** (external link, claude.ai): the same roadmap. Selecting an item shows its full
statement, its Lean file, its verified theorems and what it needs. CI redraws the picture after every verified build
of `main`. The repository also has the interactive page itself at [`docs/roadmap.html`](docs/roadmap.html), which
reads ROADMAP.md and the status live from `main` when it is opened in a browser from a downloaded copy.

This folder holds a Lean 4 + Mathlib (v4.35.0) project, `FramesAudit`, that formalizes results of

> *Sharp universal frame criteria and missing-Hermite multiwindow systems*, Checkpoint 3 (4 Nov 2026),
> [`../frame-sets-checkpoint-03.pdf`](../frame-sets-checkpoint-03.pdf).

It follows the conventions of the stealth project's `stealth-lean/`: one file per roadmap item, no `sorry`
or escape hatches, an axiom audit after every build, and unproved statements of the paper allowed only as
named hypotheses.

- [ROADMAP.md](ROADMAP.md): the ordered work list, with a feasibility tier for every part of the paper.
- [verification/STATUS.md](verification/STATUS.md): every theorem with its axioms (written by CI).
- An hourly scheduled task takes the first unticked roadmap item, pushes it to `main`, and ticks it only after CI
  passes. It reverts its own commits if it cannot make CI pass.

## What is and is not verified

| Paper result | Status in Lean | Lean statements |
|---|---|---|
| `m_N`, `μ` closed forms (§3 scalar case, §6 first sentence) | **Proved** | `jetMult_scalar`, `le_jetMult`, `jetMult_missingProfile`, `profileMu_missingProfile` (`DegreeProfile.lean`) |
| Region of Theorem E from the criterion `m_q > p` of Theorem D | **Proved** (arithmetic only) | `lt_jetMult_missing_iff` (`AreaArithmetic.lean`) |
| `q − p > 1` ⟺ `p/q ≠ 1 − 1/N` (Theorem A at `n = 1` vs. the Lyubarskii–Nes / Faulhuber–Petersen form) | **Proved** (arithmetic only) | `one_lt_sub_iff_forall_ne` (`AreaArithmetic.lean`) |
| Theorems A, C, D, E | Not yet. Planned as conditional theorems on named analytic inputs (roadmap F) | none |
| Theorem B (Chern classes) | Not planned (roadmap G1) | none |

No frame statement is proved yet. The items above are arithmetic steps of the paper's proofs.

## Build

```sh
lake exe cache get
lake build
python3 axiom_audit.py
```
