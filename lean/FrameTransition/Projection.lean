import FrameTransition.Simplex

/-!
# The entries of an orthogonal projection

Let `A i j ≥ 0` be symmetric with `∑ j, A i j ^ 2 = A i i` and `A i j ^ 2 ≤ A i i * A j j`, as for the absolute
values of the entries of an orthogonal projection. The sum of `A i j ^ (2 + expo)` over `i ≠ j` is at most
`best` times the trace.
-/

namespace FrameTransition

open Finset Real

/-- What is used about the absolute values of the entries of an orthogonal projection. -/
structure ProjectionLike {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  symm : ∀ i j, A i j = A j i
  row : ∀ i, ∑ j, A i j ^ 2 = A i i
  cauchy : ∀ i j, A i j ^ 2 ≤ A i i * A j j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ι → ℝ}

omit [DecidableEq ι] in
lemma ProjectionLike.zero (h : ProjectionLike A) {i : ι} (hi : A i i = 0) (j : ι) : A i j = 0 := by
  have h1 := h.cauchy i j
  rw [hi, zero_mul] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- Entries off the diagonal are at most one half. -/
lemma ProjectionLike.le_half (h : ProjectionLike A) {i j : ι} (hij : i ≠ j) : A i j ≤ 1 / 2 := by
  have h1 := h.row i
  rw [← add_sum_erase _ _ (mem_univ i)] at h1
  have h2 : A i j ^ 2 ≤ ∑ j ∈ univ.erase i, A i j ^ 2 :=
    single_le_sum (f := fun j => A i j ^ 2) (fun _ _ => sq_nonneg _) (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h3 := h.nonneg i j
  nlinarith [sq_nonneg (A i i - 1 / 2)]

/-- One row, after the transfer. -/
lemma ProjectionLike.row_le (h : ProjectionLike A) (i : ι) :
    ∑ j ∈ univ.erase i, (A i j ^ (2 + expo) + A i j ^ 2 * (shift (A i i) - shift (A j j))) ≤ best * A i i ∧
    (∑ j ∈ univ.erase i, (A i j ^ (2 + expo) + A i j ^ 2 * (shift (A i i) - shift (A j j))) = best * A i i →
      A i i ≠ 0 → ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ A i i = 1 / n ∧ #{j | A i j ≠ 0} = n ∧
        ∀ j, A i j = 0 ∨ A i j = 1 / n) := by
  have ha := expo_gt
  rcases (h.nonneg i i).eq_or_lt with hx | hx
  · refine ⟨le_of_eq ?_, fun _ h0 => absurd hx.symm h0⟩
    rw [← hx, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [h.zero hx.symm j, zero_rpow (by linarith)]; ring
  set x := A i i
  let u : ι → ℝ := fun j => A i j ^ 2 / x
  have hu : ∀ j, A i j ^ 2 = x * u j := fun j => by simp only [u]; field_simp
  have hu0 : ∀ j, 0 ≤ u j := fun j => by have := h.nonneg i j; positivity
  have husum : ∑ j, u j = 1 := by
    simp only [u]; rw [← sum_div, h.row i, div_self hx.ne']
  have hui : u i = x := by
    simp only [u]; change x ^ 2 / x = x; rw [sq, mul_div_assoc, div_self hx.ne', mul_one]
  have hule : ∀ j, u j ≤ A j j := by
    intro j
    simp only [u]; rw [div_le_iff₀ hx]; linarith [h.cauchy i j]
  have hterm : ∀ j ∈ univ.erase i, A i j ^ (2 + expo) + A i j ^ 2 * (shift x - shift (A j j)) ≤
      x * (u j * (x ^ expo / 2 + shift x) + cost (u j)) := by
    intro j _
    have h1 : A i j ^ (2 + expo) ≤ x * u j * ((x ^ expo + u j ^ expo) / 2) := by
      rcases (h.nonneg i j).eq_or_lt with h2 | h2
      · rw [← h2, zero_rpow (by linarith)]
        have := hu0 j
        positivity
      · have h3 : A i j ^ (2 + expo) = A i j ^ 2 * A i j ^ expo := by
          rw [rpow_add h2]; norm_num
        have h4 : A i j ^ expo = x ^ (expo / 2) * u j ^ (expo / 2) := by
          rw [← mul_rpow hx.le (hu0 j), ← hu j, ← rpow_natCast, ← rpow_mul h2.le]; congr 1; push_cast; ring
        have h5 : ∀ y : ℝ, 0 ≤ y → y ^ expo = (y ^ (expo / 2)) ^ 2 := by
          intro y hy
          rw [← rpow_natCast, ← rpow_mul hy]; congr 1; push_cast; ring
        rw [h3, h4, hu j]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hx.le (hu0 j))
        rw [h5 x hx.le, h5 (u j) (hu0 j)]
        nlinarith [sq_nonneg (x ^ (expo / 2) - u j ^ (expo / 2))]
    have h2 := mul_le_mul_of_nonneg_left (shift_mono (hule j)) (mul_nonneg hx.le (hu0 j))
    rw [hu j]
    unfold cost
    linarith
  have hsum1 : ∑ j ∈ univ.erase i, u j = 1 - x := by
    have := add_sum_erase univ u (mem_univ i)
    rw [husum, hui] at this; linarith
  have hx1 : x ≤ 1 := by
    have : 0 ≤ ∑ j ∈ univ.erase i, u j := sum_nonneg fun j _ => hu0 j
    linarith
  have hdiag : (1 - x) * (x ^ expo / 2 + shift x) ≤ cost x := by
    refine le_trans ?_ (cost_ge hx.le)
    calc (1 - x) * (x ^ expo / 2 + shift x) ≤ (1 - x) * (x ^ expo / 2 + (x - 1 / 2) * x ^ expo) :=
          mul_le_mul_of_nonneg_left (by linarith [shift_le hx.le]) (by linarith)
      _ = _ := by ring
  have hs := sum_cost_le u hu0 husum
  have htotal : ∑ j ∈ univ.erase i, x * (u j * (x ^ expo / 2 + shift x) + cost (u j)) ≤ x * ∑ j, cost (u j) := by
    rw [← mul_sum, sum_add_distrib, ← sum_mul, hsum1, ← add_sum_erase univ (fun j => cost (u j)) (mem_univ i)]
    simp only [hui]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  have hle := (sum_le_sum hterm).trans htotal
  have hbest := mul_le_mul_of_nonneg_left hs.1 hx.le
  refine ⟨by linarith, fun heq _ => ?_⟩
  have h1 : ∑ j, cost (u j) = best := by
    refine le_antisymm hs.1 ?_
    refine le_of_mul_le_mul_left ?_ hx
    linarith
  obtain ⟨n, hn, hcard, hval⟩ := hs.2 h1
  have hn0 : (0 : ℝ) < n := by rcases hn with rfl | rfl <;> norm_num
  have hxn : x = 1 / n := by
    rcases hval i with h2 | h2
    · rw [hui] at h2; exact absurd h2 hx.ne'
    · rwa [hui] at h2
  have hzero : ∀ j, A i j = 0 ↔ u j = 0 := by
    intro j
    simp only [u]
    rw [div_eq_zero_iff, or_iff_left hx.ne', pow_eq_zero_iff two_ne_zero]
  refine ⟨n, hn, hxn, ?_, fun j => ?_⟩
  · rw [← hcard]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and, ne_eq, hzero]
  · rcases hval j with h2 | h2
    · exact Or.inl ((hzero j).2 h2)
    · right
      have h3 := hu j
      rw [h2, hxn] at h3
      have h4 : A i j ^ 2 = (1 / (n : ℝ)) ^ 2 := by rw [h3]; ring
      exact (pow_left_inj₀ (h.nonneg i j) (by positivity) two_ne_zero).1 h4

/-- The inequality for projections, with the cases of equality. -/
theorem ProjectionLike.sum_le (h : ProjectionLike A) :
    ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) ≤ best * ∑ i, A i i ∧
    (∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) = best * ∑ i, A i i →
      ∀ i, A i i ≠ 0 → ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ A i i = 1 / n ∧ #{j | A i j ≠ 0} = n ∧
        ∀ j, A i j = 0 ∨ A i j = 1 / n) := by
  -- the transfer cancels
  have hcancel : ∑ i, ∑ j ∈ univ.erase i, A i j ^ 2 * (shift (A i i) - shift (A j j)) = 0 := by
    have hfull : ∀ i, ∑ j ∈ univ.erase i, A i j ^ 2 * (shift (A i i) - shift (A j j)) =
        ∑ j, A i j ^ 2 * (shift (A i i) - shift (A j j)) := by
      intro i
      rw [← add_sum_erase univ _ (mem_univ i), sub_self, mul_zero, zero_add]
    rw [sum_congr rfl fun i _ => hfull i]
    have hswap : ∑ i, ∑ j, A i j ^ 2 * (shift (A i i) - shift (A j j)) =
        -∑ i, ∑ j, A i j ^ 2 * (shift (A i i) - shift (A j j)) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [h.symm j i]; ring
    linarith
  have hsum : ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) = ∑ i, ∑ j ∈ univ.erase i,
      (A i j ^ (2 + expo) + A i j ^ 2 * (shift (A i i) - shift (A j j))) := by
    simp only [sum_add_distrib]; rw [hcancel, add_zero]
  rw [hsum, mul_sum]
  refine ⟨sum_le_sum fun i _ => (h.row_le i).1, fun heq i hi => ?_⟩
  exact (h.row_le i).2 ((sum_eq_sum_iff_of_le fun i _ => (h.row_le i).1).1 heq i (mem_univ i)) hi

end FrameTransition
