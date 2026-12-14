# The ternary radius-two stability threshold

Start with **Threshold.lean**, theorem **Boundary.threshold**. Read **Boundary.lean** for the definitions of Face and Rigid and the finite part of the proof.

For every integer n ≥ 6, the following assertion holds if and only if n ≤ 9. Given arbitrary subsets A and B of size 3^(n−1) in the ternary n-cube, if every center outside B sees at most 2n elements of A at Hamming distance at most two, then B fixes a single coordinate to one letter.

The sets may overlap. The statement does not require A to be a face. Its negation for n ≥ 10 asserts existence of a counterexample, not that all admissible B fail to be faces. The theorem does not address n < 6.

## Clean replay

With Python 3 and Lean 4.36.0, run this from the extracted directory.

```sh
python3 replay.py
```

Only the standard Lean distribution is required. The script compiles 69 modules in dependency order in a fresh temporary directory, with two threads and a 4096 MB Lean memory limit per invocation. It uses the pinned elan executable or lean on the path. The LEAN environment variable can specify another executable of the same version. The recorded cold build took about 104 seconds on the development machine. Seed.lean checks 486 explicit words in batches to keep the kernel memory requirement modest.

The replay uses --trust=0. The final theorem depends on propext, Classical.choice and Quot.sound. No admitted proof, native_decide, externally supplied solver verdict or precompiled project module is needed. See replay.log for the full run, including upstream linter warnings. No web access is necessary once the toolchain is installed.

## Definition and source map

- QCube.lean and QCut.lean define words, the cube, distance, load and balance. The load threshold 3 is exclusive, so distances 0, 1 and 2 count. balancedSize n 1 is three times the selected size equal to 3^n. Both predicates are considered only on cube 3 n.
- StabilitySix.lean, StabilitySeven.lean, StabilityEight.lean and StabilityNine.lean prove the four positive cases. They also prove minimum overlaps of 231, 705, 2,135 and 6,444 respectively. No optimality of these overlap bounds is asserted. InsideFaceEight.lean was renamed from InsideFace.lean and its import adjusted to avoid a name collision with the length-nine module.
- Packing.lean, Edits.lean and StabilityTen.lean construct and verify the length-ten counterexample. See Ten.A, Ten.B and Ten.counterexample. Each set has size 19,683. Outside the exemption set the maximum load is 20.
- Boundary.lean joins lengths six through ten using one common definition.
- Seed.lean, Supplies.lean, GeneralEdits.lean and GeneralLoad.lean give the construction for every higher length. The list checked in Seed.lean has 486 length-eleven words. The proof pads for lengths 11–15 and triples the available supply in steps of five thereafter.
- Threshold.lean joins the two ranges. It is the formal endpoint. The popular-sumset corollary is deduced in the paper in ordinary mathematics.

## Independent construction checks

```sh
python3 tables.py
python3 makepack.py
python3 make11.py
python3 verify.py
```

The first command verifies the small tables in the paper using exact arithmetic. It also checks the combined moment argument directly for every possible exception count. The Lean proof uses dimension-specific intermediate estimates and has the same main conclusion. The two generation commands recreate the code lists and compare the generated Lean sources byte for byte. The optional flag --write regenerates those two sources. The last command checks the ten-coordinate example by counting the centers reached by each demand, including every one of the 39,366 centers outside B.

The classical ternary Golay generator has coefficients (2,0,1,2,1,1) in ascending degree modulo three. Multiplying by all polynomials of degree below six gives length eleven. Restricting the degree to below five shortens the last coordinate. Taking the words whose first symbol is nonzero gives the two seeds. The formal proofs only rely on their checked finite properties. See [Hill, A First Course in Coding Theory, p. 157](https://sites.math.rutgers.edu/~zeilberg/akherim/RHcoding.pdf#page=168) and [Elkies's notes](https://people.math.harvard.edu/~elkies/M256.13/golay3.pdf).

## Optional Wolfram and LeanLink replay

```sh
WolframKernel -noinit -noprompt -script "$PWD/audit.wls"
python3 replay.py bridge
WolframKernel -noinit -noprompt -script "$PWD/link.wls"
```

audit.wls regenerates the code lists and counts all loads by squaring the one-coordinate adjacency operator. audit.log records the result. Use a fresh bridge directory for replay.py. The optional link.wls check expects a compatible LeanLink paclet. If needed, set PILOT_LEANLINK to the directory containing PacletInfo.wl. LEAN_PROJECT overrides the bridge path. Twelve selected declarations were checked through LeanLink. See leanlink.json. Run in a fresh copy to preserve the archived receipt.
