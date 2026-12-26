# Three upper bounds for binary constant-weight codes

KΛRMA Research · Release v1.0.1 · MIT License

The English note gives the argument and the comparison with the tables. See SUMMARY_KO.md for the Korean summary. The only claims are upper bounds on the maximum number of distinct binary words of length n and weight w at pairwise Hamming distance at least d.

| (n,d,w) | Upper bound | Lean theorem in WeightBound |
| --- | ---: | --- |
| (22,6,9) | 3668 | ub_22_6_9 |
| (27,8,12) | 10348 | ub_27_8_12 |
| (28,8,14) | 22147 | ub_28_8_14 |

## Integer replay

Use Python 3.11 or later with its standard library. Run from the directory containing this file.

```
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The first command checks the listed SHA-256 digests, reads the orbit terms from the Lean files, tests all 27 shell inequalities and independently evaluates the three full integer certificates. Success prints FloatOps=0 BAD=0 EXIT=0. The second command makes a diagonal entry negative in memory. It must report BAD=1 and exit with status 1. Keep assertions enabled. The digest list covers all distribution files except itself. It provides a local consistency check only.

## Lean replay

The original proofs passed the Lean 4.37.1 kernel, leanchecker and nanoda using propext, Classical.choice and Quot.sound. No Mathlib is needed. The source identifiers have been normalized for this edition. Reversing the edits reproduced the original Lean bytes. This edition was then compiled twice from an empty directory on macOS arm64. All 161 object files agreed byte for byte, and leanchecker and nanoda accepted the three exports with only the three axioms above permitted. Verification is self-contained via lake build, leanchecker, nanoda, and verify.py.

For a separate replay, use Lean 4.37.1 and a writable copy. A serial build took 28 minutes on an Apple M2 Max with other jobs running. WeightBound/A28/Main.lean needs about 10 GB of memory. From the lean directory, the following POSIX shell commands compile one module at a time in dependency order and inspect the public theorems.

```
set -e
export LEAN_PATH="$PWD"
while IFS= read -r src; do
  lean -o "${src%.lean}.olean" "$src"
done < modules.txt
printf '%s\n' 'import WeightBound.A22.Final' 'import WeightBound.A27.Final' 'import WeightBound.A28.Final' '#print axioms WeightBound.ub_22_6_9' '#print axioms WeightBound.ub_27_8_12' '#print axioms WeightBound.ub_28_8_14' | lean --stdin
```

Bound.lean defines the list-of-bits formulation. Finish.lean proves the signed shell reduction. Sound.lean and Extended/Sound2.lean combine the block and row checks with this reduction. In each case Main.lean excludes one cardinality and Final.lean establishes the upper bound.

## Regeneration

Run these commands from lean with a fresh output directory. Compare the three resulting subdirectories with their counterparts under WeightBound, including order.json. The generator uses exact integer and rational arithmetic. Integer replay above needs no generation step.

```
python -I -B -X utf8 generator/generate.py --deep data/deep_22_6_9.json --ns A22 --out rebuilt
python -I -B -X utf8 generator/generate.py --deep data/deep_27_8_12.json --prim data/primitive_10348.json --keep data/replay_10348.json --ns A27 --out rebuilt
python -I -B -X utf8 generator/generate.py --deep data/proof_28_8_14.json --ns A28 --out rebuilt
```

Length 27 uses a subset of the blocks and rows and a scaled Gram decomposition. The replay file records the retained indices and orbit coefficients. The other two cases use the full input directly. Changing the order of the length 27 input would invalidate its indices. No numerical solver, network access or third-party proof source is required.
