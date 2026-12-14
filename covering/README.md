# The ternary covering number K₃(7,3) is twelve

Start with [IndexTwelve.lean](IndexTwelve.lean), an exact copy of the final module in the archive. The theorem `Rare.minimumTwelve` proves that twelve indexed centers suffice and every covering family has at least twelve members. Repetitions are allowed. See `lean/SevenVector.lean` in the restored source for words and distance.

## Full Lean verification

In this directory, with Lean 4.36.0 and Python 3.9+ installed, use fresh directories for an independent build.

```sh
mkdir formal
tar -xJf lean-proof.tar.xz -C formal
cd formal
python3 restore.py
cmp lean/IndexTwelve.lean ../IndexTwelve.lean
python3 rebuild.py
```

The source pack stores some long integer literals compactly. The restoration checks the SHA-256 hashes of all 9,151 original Lean files. The default build includes supporting results as well as the main theorem. It compiles with `--trust=0` and verifies the axiom report. Allow about 16 GiB of working disk space. The environment variables LEAN and JOBS select the compiler path and number of concurrent processes (default four). A fresh extraction avoids any cached project modules.

[VERIFICATION.txt](VERIFICATION.txt) records the original clean build on 1 December 2026 and the hashes of the two distribution archives. It is a historical receipt. The restored source hashes were checked again for this release.

## Shorter independent check

From this directory run the following with assertions enabled.

```sh
mkdir check
unzip -q certificates.zip -d check
cd check
python3 verify.py
```

This checks the witness, both preliminary finite exclusions, the 46 direct trees and 165 label conflicts. See [the verification log](certificate-replay.log). The Python check covers the finite calculations. The Lean proof also establishes the reductions from arbitrary covers.

The witness extends Ruturaj R. Raval’s [eleven-word example](https://doi.org/10.5281/zenodo.22647770). The twelve-center upper bound predates this work. For prior bounds see [Kéri’s ternary table](https://old.sztaki.hu/~keri/codes/3_tables.pdf) and [Patzdorf](https://doi.org/10.5281/zenodo.23214556).
