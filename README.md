# Two results on ternary Hamming space

**Benjamin Langton** · Formal proofs in Lean 4.36.0 and independent checks in Python.

| Result | Theorem to read | How to verify |
| --- | --- | --- |
| The ternary covering number K₃(7,3) is twelve | [Rare.minimumTwelve](covering/IndexTwelve.lean) | [Covering instructions](covering/README.md) |
| A sharp stability threshold for radius-two balls in ternary Hamming space | [Boundary.threshold](stability/Threshold.lean) and [definitions](stability/Boundary.lean) | [Stability instructions](stability/README.md) |

The first proof excludes all eleven-center covers and checks an explicit twelve-center cover. The second concerns arbitrary sets A and B of density one third in the ternary n-cube, n ≥ 6. A cap of 2n elements of A in every closed ball of radius two centered outside B forces B to fix one coordinate exactly in dimensions 6 through 9. Explicit counterexamples work in every dimension from 10 on.

## Reproduce the release

Download the source at tag **v1.0.0** or clone this repository at that tag. In the project root, run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS` on Linux) before building. Both proofs use only the standard Lean distribution with trust level zero. The final declarations report only `propext`, `Classical.choice` and `Quot.sound`. Python 3.9 or later with assertions enabled suffices for the independent checks. No external solver, Wolfram installation or model access is required to verify either proof.

## Research process

Benjamin Langton directed the project. OpenAI Codex proposed mathematical arguments, wrote search programs and proof scripts, and drafted the accompanying papers. Wolfram Language was used in exploration and independent checks. The supplied Wolfram and LeanLink scripts for the stability theorem are optional. The formal statements and source files are the reference for the scope of verification. The historical twelve-word upper bound and the ternary Golay code are prior work. See the individual directories for provenance.

This repository contains verification material for the two results. It makes no claim about peer review or priority.
