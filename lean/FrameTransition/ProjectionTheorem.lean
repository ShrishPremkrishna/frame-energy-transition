import FrameTransition.Bound
import FrameTransition.ProjectionStatement
import Mathlib.LinearAlgebra.Trace

/-!
# The theorem on orthogonal projections
-/

namespace FrameTransition

open Finset Module

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {Q : Matrix (Fin N) (Fin N) 𝕜}

/-- The columns of a matrix. -/
noncomputable def colVec (Q : Matrix (Fin N) (Fin N) 𝕜) (i : Fin N) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun l => Q l i

lemma inner_colVec (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (i j : Fin N) :
    (inner 𝕜 (colVec Q i) (colVec Q j) : 𝕜) = Q i j := by
  rw [PiLp.inner_apply]
  nth_rw 3 [← hQQ]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply, ← hQ.apply i l, RCLike.star_def]
  simp [colVec, mul_comm]

lemma colVec_row (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (i : Fin N) :
    ∑ j, ‖(inner 𝕜 (colVec Q i) (colVec Q j) : 𝕜)‖ ^ 2 = ‖colVec Q i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_colVec hQ hQQ, ← hQ.apply i j, norm_star]; rfl

lemma diag_eq (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (i : Fin N) : Q i i = ((‖Q i i‖ : ℝ) : 𝕜) := by
  rw [← inner_colVec hQ hQQ, inner_self_eq_norm_sq_to_K]; simp

/-- The rank is the trace. -/
lemma rank_eq (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) : (Q.rank : ℝ) = ∑ i, ‖Q i i‖ := by
  let g := Q.mulVecLin
  have hproj : LinearMap.IsProj (LinearMap.range g) g := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [g, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQQ]
  have h1 := hproj.trace
  have h2 : LinearMap.trace 𝕜 _ g = Q.trace := Matrix.trace_mulVecLin_eq Q
  have h3 : finrank 𝕜 (LinearMap.range g) = Q.rank := by
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col]
  rw [h2, h3] at h1
  have h4 : Q.trace = ((∑ i, ‖Q i i‖ : ℝ) : 𝕜) := by
    unfold Matrix.trace
    push_cast
    exact sum_congr rfl fun i _ => diag_eq hQ hQQ i
  rw [h4] at h1
  exact_mod_cast h1.symm

lemma projectionExponent_eq : projectionExponent = 2 + expo := critical_conj

lemma best_eq : (2 : ℝ) ^ (1 - projectionExponent) = best := by
  rw [projectionExponent_eq]; unfold best; congr 1; ring

/-- The contribution of a row of a block. -/
lemma block_row {n : ℕ} (hn : n = 2 ∨ n = 3) : ((n : ℝ) - 1) * (1 / n) ^ (2 + expo) = best * (1 / n) := by
  rcases hn with rfl | rfl
  · rw [Real.rpow_add (by norm_num)]
    push_cast; rw [half_pow]; norm_num; ring
  · rw [Real.rpow_add (by norm_num)]
    push_cast; rw [third_pow]; norm_num; ring

/-- Blocks give equality. -/
lemma sum_of_blocks (h : IsBlockProjection Q) :
    ∑ i, ∑ j ∈ univ.erase i, ‖Q i j‖ ^ (2 + expo) = best * ∑ i, ‖Q i i‖ := by
  classical
  obtain ⟨f, c, hc, hle, hQ⟩ := h
  have he : (2 + expo) ≠ 0 := by linarith [expo_gt]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  set n := #(univ.filter fun l => f l = f i) with hn
  have hi : i ∈ univ.filter fun l => f l = f i := mem_filter.2 ⟨mem_univ _, rfl⟩
  have hnorm : ∀ j, ‖Q i j‖ = if f i = f j ∧ 2 ≤ n then 1 / (n : ℝ) else 0 := by
    intro j
    rw [hQ i j]
    split_ifs
    · rw [norm_mul, norm_mul, norm_star, hc, hc, norm_div, norm_one, RCLike.norm_natCast]; ring
    · exact norm_zero
  by_cases h2 : 2 ≤ n
  · have h3 : n = 2 ∨ n = 3 := by
      have : n ≤ 3 := hle (f i)
      omega
    have h4 : ∀ j ∈ univ.erase i, ‖Q i j‖ ^ (2 + expo) = if f j = f i then (1 / (n : ℝ)) ^ (2 + expo) else 0 := by
      intro j _
      rw [hnorm]
      by_cases hij : f i = f j
      · rw [ite_eq_left ⟨hij, h2⟩, ite_eq_left hij.symm]
      · rw [ite_eq_right fun h => hij h.1, ite_eq_right (Ne.symm hij), Real.zero_rpow he]
    have h5 : ((univ.erase i).filter fun j => f j = f i) = (univ.filter fun l => f l = f i).erase i := by
      ext j; simp [and_comm]
    rw [sum_congr rfl h4, ← sum_filter, sum_const, nsmul_eq_mul, h5, card_erase_of_mem hi, ← hn,
      Nat.cast_sub (by omega), Nat.cast_one, block_row h3, hnorm, ite_eq_left ⟨rfl, h2⟩]
  · rw [hnorm, ite_eq_right fun h => h2 h.2, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [hnorm, ite_eq_right fun h => h2 h.2, Real.zero_rpow he]

/-- Equality gives blocks. -/
lemma blocks_of_equality (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hrow : ∀ i, ‖Q i i‖ ≠ 0 → ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ ‖Q i i‖ = 1 / n ∧ #{j | ‖Q i j‖ ≠ 0} = n ∧
      ∀ j, ‖Q i j‖ = 0 ∨ ‖Q i j‖ = 1 / n) : IsBlockProjection Q := by
  classical
  let w := colVec Q
  have hin : ∀ i j, (inner 𝕜 (w i) (w j) : 𝕜) = Q i j := inner_colVec hQ hQQ
  have hA : ProjectionLike fun i j => ‖Q i j‖ := by
    have := projectionLike (colVec_row hQ hQQ)
    simpa only [inner_colVec hQ hQQ] using this
  have hsymm : ∀ i j, ‖Q i j‖ = ‖Q j i‖ := hA.symm
  have hdiag : ∀ i, ‖Q i i‖ = ‖w i‖ ^ 2 := fun i => by
    rw [← hin, inner_self_eq_norm_sq_to_K]; simp
  have hdiagne : ∀ i j, ‖Q i j‖ ≠ 0 → ‖Q i i‖ ≠ 0 := fun i j hij h => hij (hA.zero h j)
  -- columns with nonzero inner product are parallel
  have hpar : ∀ i j, ‖Q i j‖ ≠ 0 → ∃ c : 𝕜, ‖c‖ = 1 ∧ w j = c • w i := by
    intro i j hij
    have hi := hdiagne i j hij
    have hji : ‖Q j i‖ ≠ 0 := by rwa [← hsymm]
    have hj := hdiagne j i hji
    obtain ⟨n, -, hx, -, hval⟩ := hrow i hi
    obtain ⟨n', -, hx', -, hval'⟩ := hrow j hj
    have h2 : ‖Q i j‖ = ‖Q i i‖ := ((hval j).resolve_left hij).trans hx.symm
    have h3 : ‖Q i j‖ = ‖Q j j‖ := by rw [hsymm]; exact ((hval' i).resolve_left hji).trans hx'.symm
    have h4 : ‖w i‖ = ‖w j‖ := by
      have : ‖w i‖ ^ 2 = ‖w j‖ ^ 2 := by rw [← hdiag, ← hdiag, ← h2, ← h3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have hwi : w i ≠ 0 := fun h => hi (by rw [hdiag, h, norm_zero]; norm_num)
    have hwj : w j ≠ 0 := fun h => hj (by rw [hdiag, h, norm_zero]; norm_num)
    obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff (𝕜 := 𝕜) hwi hwj).1 (by rw [hin, h2, hdiag, ← h4]; ring)
    refine ⟨c, ?_, hc⟩
    have h5 := congrArg norm hc
    rw [norm_smul, h4] at h5
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hwj) (by rw [one_mul]; exact h5.symm)
  have hsmul : ∀ i j l (c : 𝕜), ‖c‖ = 1 → w j = c • w i → ‖Q l j‖ = ‖Q l i‖ := by
    intro i j l c hc h
    rw [← hin, ← hin, h, inner_smul_right, norm_mul, hc, one_mul]
  -- the classes
  let s : Setoid (Fin N) :=
    { r := fun i j => i = j ∨ ‖Q i j‖ ≠ 0
      iseqv :=
        { refl := fun i => Or.inl rfl
          symm := by
            rintro i j (h | h)
            · exact Or.inl h.symm
            · exact Or.inr (by rwa [← hsymm])
          trans := by
            rintro i j l (rfl | h) (rfl | h')
            · exact Or.inl rfl
            · exact Or.inr h'
            · exact Or.inr h
            · obtain ⟨c, hc, he⟩ := hpar j l h'
              exact Or.inr (by rwa [hsmul j l i c hc he]) } }
  let f : Fin N → Fin N := fun i => (Quotient.mk s i).out
  have hf : ∀ i j, f i = f j ↔ (i = j ∨ ‖Q i j‖ ≠ 0) := by
    intro i j
    constructor
    · intro h
      have : Quotient.mk s i = Quotient.mk s j := by
        rw [← Quotient.out_eq (Quotient.mk s i), ← Quotient.out_eq (Quotient.mk s j)]
        exact congrArg _ h
      exact Quotient.exact this
    · intro h; exact congrArg Quotient.out (Quotient.sound h)
  have hff : ∀ i, f (f i) = f i := fun i => congrArg Quotient.out (Quotient.out_eq (Quotient.mk s i))
  have hclass : ∀ i, ‖Q i i‖ ≠ 0 → (univ.filter fun l => f l = f i) = univ.filter fun l => ‖Q i l‖ ≠ 0 := by
    intro i hi
    ext l
    simp only [mem_filter, mem_univ, true_and]
    rw [eq_comm, hf]
    constructor
    · rintro (rfl | h)
      · exact hi
      · exact h
    · exact Or.inr
  have hclass0 : ∀ i, ‖Q i i‖ = 0 → #(univ.filter fun l => f l = f i) ≤ 1 := by
    intro i hi
    refine card_le_one.2 fun l hl l' hl' => ?_
    have key : ∀ l ∈ univ.filter (fun l => f l = f i), l = i := by
      intro l hl
      rcases (hf i l).1 (mem_filter.1 hl).2.symm with h | h
      · exact h.symm
      · exact absurd (hA.zero hi l) h
    rw [key l hl, key l' hl']
  -- factors relative to the representative
  have hfac : ∀ i, ∃ c : 𝕜, ‖c‖ = 1 ∧ (‖Q i i‖ ≠ 0 → w i = c • w (f i)) := by
    intro i
    by_cases hi : ‖Q i i‖ = 0
    · exact ⟨1, norm_one, fun h => absurd hi h⟩
    · have h2 : ‖Q (f i) i‖ ≠ 0 := by
        rcases (hf (f i) i).1 (hff i) with h | h
        · rwa [h]
        · exact h
      obtain ⟨c, hc, he⟩ := hpar _ _ h2
      exact ⟨c, hc, fun _ => he⟩
  choose c hc hcw using hfac
  refine ⟨f, c, hc, fun a => ?_, fun i j => ?_⟩
  · rcases (univ.filter fun i => f i = a).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he]; simp
    · rw [← (mem_filter.1 hi).2]
      by_cases h0 : ‖Q i i‖ = 0
      · exact (hclass0 i h0).trans (by norm_num)
      · obtain ⟨n, hn, -, hcard, -⟩ := hrow i h0
        rw [hclass i h0, hcard]; omega
  · by_cases h0 : ‖Q i i‖ = 0
    · rw [ite_eq_right fun h => absurd (h.2.trans (hclass0 i h0)) (by norm_num)]
      exact norm_eq_zero.1 (hA.zero h0 j)
    obtain ⟨n, hn, hx, hcard, -⟩ := hrow i h0
    have hncard : #(univ.filter fun l => f l = f i) = n := by rw [hclass i h0]; exact hcard
    by_cases hij : f i = f j
    · rw [ite_eq_left ⟨hij, by rw [hncard]; omega⟩, hncard]
      have hj : ‖Q j j‖ ≠ 0 := by
        rcases (hf i j).1 hij with rfl | h
        · exact h0
        · exact hdiagne j i (by rwa [← hsymm])
      have h2 : (inner 𝕜 (w (f i)) (w (f i)) : 𝕜) = 1 / (n : 𝕜) := by
        have h3 : ‖Q i i‖ = ‖w (f i)‖ ^ 2 := by rw [hdiag, hcw i h0, norm_smul, hc, one_mul]
        rw [inner_self_eq_norm_sq_to_K]
        have h4 : ((‖w (f i)‖ : ℝ) : 𝕜) ^ 2 = ((‖w (f i)‖ ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
        rw [h4, ← h3, hx]; push_cast; rfl
      rw [← hin, hcw i h0, hcw j hj, ← hij, inner_smul_left, inner_smul_right, h2, RCLike.star_def]; ring
    · rw [ite_eq_right fun h => hij h.1]
      by_contra h
      exact hij ((hf i j).2 (Or.inr (norm_ne_zero_iff.2 h)))

theorem projectionTheorem : ProjectionTheorem 𝕜 := by
  intro N Q hQ hQQ
  have hA : ProjectionLike fun i j => ‖Q i j‖ := by
    have := projectionLike (colVec_row hQ hQQ)
    simpa only [inner_colVec hQ hQQ] using this
  have h := hA.sum_le
  rw [best_eq, projectionExponent_eq, rank_eq hQ hQQ]
  exact ⟨h.1, fun heq => blocks_of_equality hQ hQQ (h.2 heq), sum_of_blocks⟩

end FrameTransition
