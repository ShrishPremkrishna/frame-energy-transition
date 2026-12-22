# Lean proof: the first transition of the `p`-frame energy

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](FrameTransition/Statement.lean) and [ProjectionStatement.lean](FrameTransition/ProjectionStatement.lean) is proved. The energy is the sum of `|G i j| ^ p` over all ordered pairs with `i ≠ j`, for a Gram matrix `G` of `N ≥ d` unit vectors in dimension `d`, or for a more general matrix. The critical exponent is `log 3 / log 2`.

| Lean theorem | Says |
| --- | --- |
| `sharpMatrixTheorem` | For `0 < p ≤ log 3 / log 2` the energy is at least `2 (N - d)` for every real or complex `N × N` matrix of rank at most `d` with ones on the diagonal, Hermitian or not. For `p < 1` the entries are assumed to have absolute value at most one. Equality holds exactly for the Gram matrices, up to factors of absolute value one, of orthogonal unions of single vectors and `N - d` regular simplices, which are pairs below the critical exponent and pairs or equilateral triangles at the critical exponent |
| `sharpVectorTheorem` | The same for unit vectors. Below the critical exponent equality holds exactly for an orthonormal basis, up to factors of absolute value one, with every vector taken once or twice. The bound is attained for `N ≤ 2 d`. For `d < N < 2 d` there are unit vectors with energy less than `2 (N - d)` for every `p > log 3 / log 2` |
| `sharpRealTheorem` | The bound for unit vectors in `ℝ^d` and the cases of equality below the critical exponent, written out |
| `projectionTheorem` | The main tool. Let `Q` be a real or complex orthogonal projection, that is, a Hermitian matrix with `Q * Q = Q`, and let `q = log 3 / log (3 / 2)` be the exponent conjugate to `log 3 / log 2`. The sum of `|Q i j| ^ q` over `i ≠ j` is at most `2 ^ (1 - q)` times the rank of `Q`. Equality holds exactly when `Q` is, up to factors of absolute value one and a permutation of the indices, a direct sum of a zero matrix and of blocks `J / 2` of size two and `J / 3` of size three, where all entries of `J` are one |

Quaternionic vectors and matrices are not covered.

## What to read

`FrameTransition/Statement.lean`, `FrameTransition/ProjectionStatement.lean` and the definitions of repeated bases in `FrameEnergy/Statement.lean` have no proofs. The statements were written before their proofs and have not changed since.

## What is trusted

The definitions in these three files, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. A few inequalities between powers of integers are evaluated by the kernel itself.

## Files

| File | Contents |
| --- | --- |
| `FrameTransition/Simplex` | An inequality for probability vectors, by comparison with a few linear functions |
| `FrameTransition/Projection` | The bound for the entries of an orthogonal projection |
| `FrameTransition/Bound` | The projection to the complement of the columns, Young's inequality, and absolute values in the case of equality |
| `FrameTransition/ProjectionTheorem` | The theorem on orthogonal projections |
| `FrameTransition/Main` | The theorems |
| `FrameTransition/Audit` | Statements and axioms |
| `FrameEnergy/` | Lemmas on repeated bases, copied without changes from the proof of the first theorem on frame energies |

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
