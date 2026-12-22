import FrameTransition.Statement

/-!
# The entries of an orthogonal projection, statements only
-/

namespace FrameTransition

open Finset

/-- The exponent conjugate to the critical one. It equals `log 3 / log (3 / 2)`. -/
noncomputable def projectionExponent : ℝ := criticalExponent / (criticalExponent - 1)

/-- Up to factors of absolute value one and a permutation of the indices, `Q` is a direct sum of a zero matrix
and of blocks of size two or three in which all entries are equal to one divided by the size: the indices are
divided into classes `f i = a` with at most three elements, and an entry is one divided by the size of the class
if both indices are in the same class and the class has at least two elements. All other entries are zero. -/
def IsBlockProjection {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (Q : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∃ (f : Fin N → Fin N) (c : Fin N → 𝕜), (∀ i, ‖c i‖ = 1) ∧
    (∀ a, (univ.filter fun i => f i = a).card ≤ 3) ∧
    ∀ i j, Q i j = if f i = f j ∧ 2 ≤ (univ.filter fun l => f l = f i).card then
      star (c i) * c j * (1 / ((univ.filter fun l => f l = f i).card : 𝕜)) else 0

/-- The inequality for orthogonal projections, with all cases of equality. -/
def ProjectionTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) 𝕜), Q.IsHermitian → Q * Q = Q →
    ∑ i, ∑ j ∈ univ.erase i, ‖Q i j‖ ^ projectionExponent ≤ 2 ^ (1 - projectionExponent) * (Q.rank : ℝ) ∧
    (∑ i, ∑ j ∈ univ.erase i, ‖Q i j‖ ^ projectionExponent = 2 ^ (1 - projectionExponent) * (Q.rank : ℝ) ↔
      IsBlockProjection Q)

end FrameTransition
