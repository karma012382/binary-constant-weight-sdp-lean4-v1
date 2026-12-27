# Three upper bounds for binary constant-weight codes

KΛRMA Research · Release v1.0.4 · MIT License

Let A(n,d,w) be the maximum number of distinct binary words of length n and weight w at pairwise Hamming distance at least d. This package proves three upper bounds for A(n,d,w). Each bound has an exact integer semidefinite certificate and a Lean 4 kernel proof, and an independent integer replay evaluates the certificates.

| (n,d,w) | Brouwer | ekrenzke | Upper bound | Lean theorem in WeightBound |
| --- | ---: | ---: | ---: | --- |
| (22,6,9) | 3736 | 3691 | 3668 | ub_22_6_9 |
| (27,8,12) | 10460 | 10459 | 10348 | ub_27_8_12 |
| (28,8,14) | 22710 | 22419 | 22147 | ub_28_8_14 |

The comparison columns give the table of Brouwer and the bounds of ekrenzke/constant-weight-codes at commit 71e8d0aa of 24 December 2026, both checked on 26 December 2026. MANUSCRIPT.md gives the argument and the references, MANUSCRIPT.pdf is its typeset version, and SUMMARY_KO.md is a summary in Korean.

## Integer replay

Use Python 3.11 or later with its standard library. Run from the directory containing this file.

```
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The first command checks the listed SHA-256 digests, reads the orbit terms from the Lean files, tests all 27 shell inequalities and independently evaluates the three full integer certificates. Success prints FloatOps=0 BAD=0 EXIT=0. The second command makes a diagonal entry negative in memory. It must report BAD=1 and exit with status 1. Keep assertions enabled. SHA256SUMS.txt lists every distributed file except itself.

## Lean replay

The proofs use Lean 4.37.1 without Mathlib. The three theorems depend on the standard axioms propext, Classical.choice and Quot.sound. Two builds from an empty directory produced byte-identical object files for all 161 modules. leanchecker and nanoda accepted the three exports with only these axioms permitted.

To repeat the build, use Lean 4.37.1 and a writable copy. A serial build takes about half an hour, and WeightBound/A28/Main.lean needs about 10 GB of memory. From the lean directory, the following POSIX shell commands compile one module at a time in dependency order and inspect the public theorems.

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

Run these commands from lean with a fresh output directory. Compare the three resulting subdirectories with their counterparts under WeightBound, including order.json. The generator uses exact integer and rational arithmetic.

```
python -I -B -X utf8 generator/generate.py --deep data/deep_22_6_9.json --ns A22 --out regenerated
python -I -B -X utf8 generator/generate.py --deep data/deep_27_8_12.json --prim data/primitive_10348.json --keep data/replay_10348.json --ns A27 --out regenerated
python -I -B -X utf8 generator/generate.py --deep data/proof_28_8_14.json --ns A28 --out regenerated
```

Length 27 uses a subset of the blocks and rows and a scaled Gram decomposition. The replay file records the retained indices, which refer to the order of the length 27 input, and the orbit coefficients. The other two cases use the full input directly. The generator runs offline and needs no numerical solver.
