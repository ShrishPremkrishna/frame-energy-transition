import FrameEnergy.Statement

/-!
# The first transition of the `p`-frame energy, statements only

For `N ≥ d` unit vectors in dimension `d` the sum of `|⟨v i, v j⟩| ^ p` over all ordered pairs with `i ≠ j` is at
least `2 (N - d)` for `0 < p ≤ log 3 / log 2`. For larger `p` this fails when `d < N < 2 d`.
-/

namespace FrameTransition

open Finset FrameEnergy

/-- The critical exponent. -/
noncomputable def criticalExponent : ℝ := Real.log 3 / Real.log 2

/-- The sum of `‖G i j‖ ^ p` over all ordered pairs `(i, j)` with `i ≠ j`. -/
noncomputable def offEnergy {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (p : ℝ) (G : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ‖G i j‖ ^ p

/-- The Gram matrix of the vectors `v i`. -/
noncomputable def gramMatrix (𝕜 : Type) [RCLike 𝕜] {d N : ℕ} (v : Fin N → EuclideanSpace 𝕜 (Fin d)) :
    Matrix (Fin N) (Fin N) 𝕜 := fun i j => inner 𝕜 (v i) (v j)

/-- Up to factors of absolute value one, `G` is the Gram matrix of an orthogonal union of single unit vectors
and of `m` regular simplices with at least two and at most `s` vertices, centred at the origin: the indices
are divided into classes `f i = a` with at most `s` elements, exactly `m` of them have at least two elements,
and an entry off the diagonal is zero between different classes and `-1 / (n - 1)` in a class of size `n`. A
simplex with two vertices is a pair of opposite vectors, and one with three vertices is an equilateral triangle
in a plane. -/
def IsSimplexUnion {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (s m : ℕ) (G : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∃ (f : Fin N → Fin N) (c : Fin N → 𝕜), (∀ i, ‖c i‖ = 1) ∧
    (∀ a, (univ.filter fun i => f i = a).card ≤ s) ∧
    (univ.filter fun a => 2 ≤ (univ.filter fun i => f i = a).card).card = m ∧
    ∀ i j, i ≠ j → G i j =
      if f i = f j then star (c i) * c j * (-1 / (((univ.filter fun l => f l = f i).card : 𝕜) - 1)) else 0

/-- The bound for matrices of rank at most `d` with ones on the diagonal, with all cases of equality. The matrix
need not be Hermitian. For `p < 1` the entries are assumed to have absolute value at most one. -/
def SharpMatrixTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d N : ℕ, d ≤ N → ∀ p : ℝ, 0 < p → p ≤ criticalExponent →
    ∀ G : Matrix (Fin N) (Fin N) 𝕜, (∀ i, G i i = 1) → (p < 1 → ∀ i j, ‖G i j‖ ≤ 1) → G.rank ≤ d →
      2 * ((N : ℝ) - d) ≤ offEnergy p G ∧
      (p < criticalExponent → (offEnergy p G = 2 * ((N : ℝ) - d) ↔ IsSimplexUnion 2 (N - d) G)) ∧
      (p = criticalExponent → (offEnergy p G = 2 * ((N : ℝ) - d) ↔ IsSimplexUnion 3 (N - d) G))

/-- The theorem for unit vectors over the real or the complex numbers. Below the critical exponent equality
holds only for an orthonormal basis with every vector taken once or twice. At the critical exponent there are
also equilateral triangles. The bound is attained for `N ≤ 2 d`, and above the critical exponent it fails for
`d < N < 2 d`. -/
def SharpVectorTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d N : ℕ, d ≤ N →
    (∀ p : ℝ, 0 < p → p ≤ criticalExponent →
      ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
        2 * ((N : ℝ) - d) ≤ offEnergy p (gramMatrix 𝕜 v) ∧
        (p < criticalExponent →
          (offEnergy p (gramMatrix 𝕜 v) = 2 * ((N : ℝ) - d) ↔ IsRepeatedBasisOver 𝕜 1 v)) ∧
        (p = criticalExponent →
          (offEnergy p (gramMatrix 𝕜 v) = 2 * ((N : ℝ) - d) ↔ IsSimplexUnion 3 (N - d) (gramMatrix 𝕜 v)))) ∧
    (N ≤ 2 * d → ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      ∀ p : ℝ, 0 < p → offEnergy p (gramMatrix 𝕜 v) = 2 * ((N : ℝ) - d)) ∧
    (d < N → N < 2 * d → ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      ∀ p : ℝ, criticalExponent < p → offEnergy p (gramMatrix 𝕜 v) < 2 * ((N : ℝ) - d))

/-- The theorem for real unit vectors, written out. -/
def SharpRealTheorem : Prop :=
  ∀ d N : ℕ, d ≤ N → ∀ p : ℝ, 0 < p → p ≤ criticalExponent →
    ∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
      2 * ((N : ℝ) - d) ≤ ∑ i, ∑ j ∈ univ.erase i, |inner ℝ (v i) (v j)| ^ p ∧
      (p < criticalExponent →
        (∑ i, ∑ j ∈ univ.erase i, |inner ℝ (v i) (v j)| ^ p = 2 * ((N : ℝ) - d) ↔ IsRepeatedBasis 1 v))

end FrameTransition
