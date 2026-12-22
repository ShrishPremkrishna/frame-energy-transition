import FrameEnergy.Main
import FrameTransition.Bound

/-!
# The theorems on the first transition
-/

namespace FrameTransition

open Finset Module FrameEnergy

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-! ### Simplex unions have the least energy -/

/-- The energy of an orthogonal union of simplices. -/
lemma offEnergy_union {G : Matrix (Fin N) (Fin N) 𝕜} {s m : ℕ} (h : IsSimplexUnion s m G) {p : ℝ} (hp : 0 < p)
    (hs : s ≤ 2 ∨ s ≤ 3 ∧ p = criticalExponent) : offEnergy p G = 2 * m := by
  classical
  obtain ⟨f, c, hc, hle, hm, hG⟩ := h
  let n : Fin N → ℕ := fun a => #(univ.filter fun i => f i = a)
  -- the contribution of one index
  have hrow : ∀ i, ∑ j ∈ univ.erase i, ‖G i j‖ ^ p =
      ((n (f i) : ℝ) - 1) * (1 / ((n (f i) : ℝ) - 1)) ^ p := by
    intro i
    have hi : i ∈ univ.filter fun l => f l = f i := mem_filter.2 ⟨mem_univ _, rfl⟩
    have h1n : 1 ≤ n (f i) := card_pos.2 ⟨i, hi⟩
    have h1 : ∀ j ∈ univ.erase i, ‖G i j‖ ^ p = if f j = f i then (1 / ((n (f i) : ℝ) - 1)) ^ p else 0 := by
      intro j hj
      rw [hG i j (ne_of_mem_erase hj).symm]
      by_cases hij : f i = f j
      · rw [ite_eq_left hij, ite_eq_left hij.symm]
        congr 1
        have h2 : ((n (f i) : 𝕜) - 1) = (((n (f i) : ℝ) - 1 : ℝ) : 𝕜) := by push_cast; rfl
        change ‖star (c i) * c j * (-1 / ((n (f i) : 𝕜) - 1))‖ = _
        have h3 : (0 : ℝ) ≤ (n (f i) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n (f i) := by exact_mod_cast h1n
          linarith
        rw [norm_mul, norm_mul, norm_star, hc, hc, h2, norm_div, norm_neg, norm_one, RCLike.norm_ofReal,
          abs_of_nonneg h3]
        ring
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), norm_zero, Real.zero_rpow hp.ne']
    rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have h2 : ((univ.erase i).filter fun j => f j = f i) = (univ.filter fun l => f l = f i).erase i := by
      ext j; simp [and_comm]
    rw [h2, card_erase_of_mem hi, Nat.cast_sub h1n, Nat.cast_one]
  unfold offEnergy
  rw [sum_congr rfl fun i _ => hrow i, ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    fun _ _ => mem_univ _]
  have hclass : ∀ a, ∑ i ∈ univ.filter (fun i => f i = a),
      ((n (f i) : ℝ) - 1) * (1 / ((n (f i) : ℝ) - 1)) ^ p = if 2 ≤ n a then 2 else 0 := by
    intro a
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
    change (n a : ℝ) * _ = _
    have hna : n a ≤ s := hle a
    have hcases : n a = 0 ∨ n a = 1 ∨ n a = 2 ∨ (n a = 3 ∧ p = criticalExponent) := by
      rcases hs with h | ⟨h, h'⟩
      · omega
      · rcases (by omega : n a = 0 ∨ n a = 1 ∨ n a = 2 ∨ n a = 3) with h1 | h1 | h1 | h1 <;> simp [h1, h']
    rcases hcases with h1 | h1 | h1 | ⟨h1, h2⟩
    · rw [h1]; simp
    · rw [h1]; simp
    · rw [h1]; norm_num
    · rw [h1, h2]
      have h3 : (1 / ((3 : ℕ) - 1) : ℝ) = 2⁻¹ := by norm_num
      rw [h3, Real.inv_rpow two_pos.le, two_pow_critical]; norm_num
  rw [sum_congr rfl fun a _ => hclass a, ← sum_filter, sum_const, hm, nsmul_eq_mul]; ring

/-! ### Equality forces a union of simplices -/

/-- Numbers of absolute value at most `t` with sum `-(n t)`. -/
lemma eq_neg_of_sum {ι : Type*} (s : Finset ι) (z : ι → 𝕜) {t : ℝ} (hz : ∀ i ∈ s, ‖z i‖ = t)
    (hs : ∑ i ∈ s, z i = -((#s * t : ℝ) : 𝕜)) : ∀ i ∈ s, z i = -((t : ℝ) : 𝕜) := by
  have h1 : ∀ i ∈ s, -t ≤ RCLike.re (z i) := fun i hi => by
    have := RCLike.abs_re_le_norm (z i)
    rw [hz i hi] at this
    exact (abs_le.1 this).1
  have h2 : ∑ i ∈ s, RCLike.re (z i) = ∑ _i ∈ s, -t := by
    rw [← map_sum, hs, sum_const, nsmul_eq_mul, map_neg, RCLike.ofReal_re]; ring
  intro i hi
  have h3 : -t = RCLike.re (z i) := (sum_eq_sum_iff_of_le h1).1 h2.symm i hi
  have h4 : RCLike.im (z i) = 0 := by
    have h5 := RCLike.norm_sq_eq_def (z := z i)
    rw [hz i hi, ← h3] at h5
    have h6 : RCLike.im (z i) * RCLike.im (z i) = 0 := by linarith
    exact mul_self_eq_zero.1 h6
  rw [← RCLike.re_add_im (z i), h4, ← h3]
  push_cast; ring

theorem union_of_extremal {G : Matrix (Fin N) (Fin N) 𝕜} (h1 : ∀ i, G i i = 1) {r : ℕ}
    {w : Fin N → EuclideanSpace 𝕜 (Fin r)} (hrow : ∀ i, ∑ j, ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ ^ 2 = ‖w i‖ ^ 2)
    (horth : ∀ i k, ∑ j, inner 𝕜 (w i) (w j) * G j k = 0) {m : ℕ} (hm : ∑ i, ‖w i‖ ^ 2 = m) {p : ℝ}
    (hext : Extremal p (fun i j => ‖(inner 𝕜 (w i) (w j) : 𝕜)‖) fun i j => ‖G j i‖) :
    IsSimplexUnion 3 m G ∧ (p ≠ criticalExponent → IsSimplexUnion 2 m G) := by
  classical
  let A : Fin N → Fin N → ℝ := fun i j => ‖(inner 𝕜 (w i) (w j) : 𝕜)‖
  have hA : ProjectionLike A := projectionLike hrow
  have hdiag : ∀ i, A i i = ‖w i‖ ^ 2 := fun i => by
    simp only [A]; rw [inner_self_eq_norm_sq_to_K]; simp
  have hdiagne : ∀ i j, A i j ≠ 0 → A i i ≠ 0 := fun i j hij h => hij (hA.zero h j)
  -- vectors with nonzero inner product are parallel
  have hpar : ∀ i j, A i j ≠ 0 → ∃ c : 𝕜, ‖c‖ = 1 ∧ w j = c • w i := by
    intro i j hij
    have hi := hdiagne i j hij
    have hji : A j i ≠ 0 := by rwa [hA.symm]
    have hj := hdiagne j i hji
    obtain ⟨n, -, hx, -, hval⟩ := (hext i).2 hi
    obtain ⟨n', -, hx', -, hval'⟩ := (hext j).2 hj
    have h2 : A i j = A i i := (hval j hij).1.trans hx.symm
    have h3 : A i j = A j j := by rw [hA.symm]; exact (hval' i hji).1.trans hx'.symm
    have h4 : ‖w i‖ = ‖w j‖ := by
      have : ‖w i‖ ^ 2 = ‖w j‖ ^ 2 := by rw [← hdiag, ← hdiag, ← h2, ← h3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have hwi : w i ≠ 0 := fun h => hi (by rw [hdiag, h, norm_zero]; norm_num)
    have hwj : w j ≠ 0 := fun h => hj (by rw [hdiag, h, norm_zero]; norm_num)
    obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff (𝕜 := 𝕜) hwi hwj).1 (by
      change A i j = _; rw [h2, hdiag, ← h4]; ring)
    refine ⟨c, ?_, hc⟩
    have h5 := congrArg norm hc
    rw [norm_smul, h4] at h5
    have h6 : ‖w j‖ ≠ 0 := norm_ne_zero_iff.2 hwj
    exact mul_right_cancel₀ h6 (by rw [one_mul]; exact h5.symm)
  have hAsmul : ∀ i j l (c : 𝕜), ‖c‖ = 1 → w j = c • w i → A l j = A l i := by
    intro i j l c hc h
    simp only [A]; rw [h, inner_smul_right, norm_mul, hc, one_mul]
  -- the classes
  let s : Setoid (Fin N) :=
    { r := fun i j => i = j ∨ A i j ≠ 0
      iseqv :=
        { refl := fun i => Or.inl rfl
          symm := by
            rintro i j (h | h)
            · exact Or.inl h.symm
            · exact Or.inr (by rwa [hA.symm])
          trans := by
            rintro i j l (rfl | h) (rfl | h')
            · exact Or.inl rfl
            · exact Or.inr h'
            · exact Or.inr h
            · obtain ⟨c, hc, he⟩ := hpar j l h'
              exact Or.inr (by rwa [hAsmul j l i c hc he]) } }
  let f : Fin N → Fin N := fun i => (Quotient.mk s i).out
  have hf : ∀ i j, f i = f j ↔ (i = j ∨ A i j ≠ 0) := by
    intro i j
    constructor
    · intro h
      have : Quotient.mk s i = Quotient.mk s j := by
        rw [← Quotient.out_eq (Quotient.mk s i), ← Quotient.out_eq (Quotient.mk s j)]
        exact congrArg _ h
      exact Quotient.exact this
    · intro h; exact congrArg Quotient.out (Quotient.sound h)
  have hff : ∀ i, f (f i) = f i := fun i => congrArg Quotient.out (Quotient.out_eq (Quotient.mk s i))
  -- the class of an index
  have hclass : ∀ i, A i i ≠ 0 → (univ.filter fun l => f l = f i) = univ.filter fun l => A i l ≠ 0 := by
    intro i hi
    ext l
    simp only [mem_filter, mem_univ, true_and]
    rw [eq_comm, hf]
    constructor
    · rintro (rfl | h)
      · exact hi
      · exact h
    · exact Or.inr
  have hclass0 : ∀ i, A i i = 0 → (univ.filter fun l => f l = f i) = {i} := by
    intro i hi
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [eq_comm, hf]
    constructor
    · rintro (h | h)
      · exact h.symm
      · exact absurd (hA.zero hi l) h
    · rintro rfl; exact Or.inl rfl
  -- factors relative to the representative
  have hfac : ∀ i, ∃ c : 𝕜, ‖c‖ = 1 ∧ (A i i ≠ 0 → w i = c • w (f i)) := by
    intro i
    by_cases hi : A i i = 0
    · exact ⟨1, norm_one, fun h => absurd hi h⟩
    · have h2 : A (f i) i ≠ 0 := by
        rcases (hf (f i) i).1 (hff i) with h | h
        · rwa [h]
        · exact h
      obtain ⟨c, hc, he⟩ := hpar _ _ h2
      exact ⟨c, hc, fun _ => he⟩
  choose c hc hcw using hfac
  -- the size of a class
  have hsize : ∀ i, A i i ≠ 0 → ∃ n : ℕ, (n = 2 ∨ n = 3 ∧ p = criticalExponent) ∧ A i i = 1 / n ∧
      #(univ.filter fun l => f l = f i) = n := by
    intro i hi
    obtain ⟨n, hn, hx, hcard, -⟩ := (hext i).2 hi
    exact ⟨n, hn, hx, by rw [hclass i hi]; exact hcard⟩
  have hbound : ∀ a, #(univ.filter fun i => f i = a) ≤ 3 ∧
      (p ≠ criticalExponent → #(univ.filter fun i => f i = a) ≤ 2) := by
    intro a
    rcases (univ.filter fun i => f i = a).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he]; simp
    · have hi := (mem_filter.1 hi).2
      rw [← hi]
      by_cases h0 : A i i = 0
      · rw [hclass0 i h0]; simp
      · obtain ⟨n, hn, -, hcard⟩ := hsize i h0
        rw [hcard]
        rcases hn with rfl | ⟨rfl, hpc⟩
        · exact ⟨by norm_num, fun _ => le_rfl⟩
        · exact ⟨le_rfl, fun h => absurd hpc h⟩
  -- the number of classes
  have hnumber : #(univ.filter fun a => 2 ≤ #(univ.filter fun i => f i = a)) = m := by
    have h2 : ∑ i, A i i = (#(univ.filter fun a => 2 ≤ #(univ.filter fun i => f i = a)) : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) fun _ _ => mem_univ _, ← sum_boole]
      refine sum_congr rfl fun a _ => ?_
      rcases (univ.filter fun i => f i = a).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · rw [he]; simp
      have hi := (mem_filter.1 hi).2
      rw [← hi]
      by_cases h0 : A i i = 0
      · rw [hclass0 i h0]; simp [h0]
      · obtain ⟨n, hn, hx, hcard⟩ := hsize i h0
        have hsame : ∀ l ∈ univ.filter (fun l => f l = f i), A l l = 1 / n := by
          intro l hl
          have hl := (mem_filter.1 hl).2
          have hl0 : A l l ≠ 0 := by
            rcases (hf l i).1 hl with rfl | h
            · exact h0
            · exact hdiagne l i h
          obtain ⟨n', -, hx', hcard'⟩ := hsize l hl0
          rw [hl, hcard] at hcard'
          rw [hx', hcard']
        have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [sum_congr rfl hsame, sum_const, hcard, nsmul_eq_mul, ite_eq_left hn2]
        field_simp
    simp only [hdiag] at h2
    rw [hm] at h2
    exact_mod_cast h2.symm
  -- the entries
  have hentry : ∀ i j, i ≠ j → G i j =
      if f i = f j then star (c i) * c j * (-1 / ((#(univ.filter fun l => f l = f i) : 𝕜) - 1)) else 0 := by
    intro i j hij
    by_cases hfij : f i = f j
    swap
    · rw [ite_eq_right hfij]
      have h2 : A j i = 0 := by
        by_contra h; exact hfij ((hf i j).2 (Or.inr (by rwa [hA.symm])))
      exact norm_eq_zero.1 ((hext j).1 i hij h2)
    rw [ite_eq_left hfij]
    have hAij : A i j ≠ 0 := ((hf i j).1 hfij).resolve_left hij
    have hAji : A j i ≠ 0 := by rwa [hA.symm]
    have hj := hdiagne j i hAji
    have hi := hdiagne i j hAij
    obtain ⟨n, hn, hx, hcard, hval⟩ := (hext j).2 hj
    have hncard : #(univ.filter fun l => f l = f i) = n := by rw [hfij, hclass j hj]; exact hcard
    have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hn0 : (0 : ℝ) < n := by linarith
    -- the diagonal equation at `j`
    let S := (univ.filter fun l => A j l ≠ 0).erase j
    have hSc : (#S : ℝ) = n - 1 := by
      simp only [S]
      rw [card_erase_of_mem (show j ∈ univ.filter fun l => A j l ≠ 0 from mem_filter.2 ⟨mem_univ _, hj⟩), hcard, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum : ∑ l ∈ S, (inner 𝕜 (w j) (w l) * G l j : 𝕜) = -((#S * (1 / n * (1 / (n - 1))) : ℝ) : 𝕜) := by
      have h2 := horth j j
      rw [← add_sum_erase _ _ (mem_univ j), h1 j, mul_one] at h2
      have h3 : ∑ l ∈ univ.erase j, (inner 𝕜 (w j) (w l) * G l j : 𝕜) = ∑ l ∈ S, inner 𝕜 (w j) (w l) * G l j := by
        refine (sum_subset (fun l hl => ?_) fun l hl hlS => ?_).symm
        · exact mem_erase.2 ⟨ne_of_mem_erase hl, mem_univ _⟩
        · have h4 : A j l = 0 := by
            by_contra h
            exact hlS (mem_erase.2 ⟨ne_of_mem_erase hl, mem_filter.2 ⟨mem_univ _, h⟩⟩)
          rw [norm_eq_zero.1 h4, zero_mul]
      rw [h3] at h2
      have h4 : (inner 𝕜 (w j) (w j) : 𝕜) = ((1 / n : ℝ) : 𝕜) := by
        rw [← hx]
        change _ = ((A j j : ℝ) : 𝕜)
        rw [hdiag, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h4] at h2
      have h5 : (#S * (1 / n * (1 / (n - 1))) : ℝ) = 1 / n := by
        rw [hSc]; have := hn1.ne'; field_simp
      rw [h5]
      exact eq_neg_of_add_eq_zero_right h2
    have hnorm : ∀ l ∈ S, ‖(inner 𝕜 (w j) (w l) * G l j : 𝕜)‖ = 1 / n * (1 / (n - 1)) := by
      intro l hl
      have hlj := ne_of_mem_erase hl
      have h2 := hval l (mem_filter.1 (mem_of_mem_erase hl)).2
      rw [norm_mul]
      exact congrArg₂ _ h2.1 (h2.2 hlj)
    have hiS : i ∈ S := mem_erase.2 ⟨hij, mem_filter.2 ⟨mem_univ _, hAji⟩⟩
    have hprod := eq_neg_of_sum S _ hnorm hsum i hiS
    -- the entry of the projection
    have hwij : (inner 𝕜 (w j) (w i) : 𝕜) = star (c j) * c i * ((1 / n : ℝ) : 𝕜) := by
      have h2 : (inner 𝕜 (w (f j)) (w (f j)) : 𝕜) = ((1 / n : ℝ) : 𝕜) := by
        have h3 : A j j = ‖w (f j)‖ ^ 2 := by
          rw [hdiag, hcw j hj, norm_smul, hc, one_mul]
        rw [← hx]
        change _ = ((A j j : ℝ) : 𝕜)
        rw [h3, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hcw j hj, hcw i hi, hfij, inner_smul_left, inner_smul_right, h2, RCLike.star_def]; ring
    rw [hwij] at hprod
    have hunit : ∀ i, star (c i) * c i = (1 : 𝕜) := by
      intro i
      rw [RCLike.star_def, RCLike.conj_mul, hc]; simp
    rw [hncard]
    have hnK : ((n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hn0.ne'
    have hn1K : (((n : ℝ) - 1 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hn1.ne'
    have h6 : (n : 𝕜) - 1 = (((n : ℝ) - 1 : ℝ) : 𝕜) := by push_cast; rfl
    rw [h6]
    -- multiply by the inverse factors
    have h7 : star (c j) * c i * G i j = -1 / (((n : ℝ) - 1 : ℝ) : 𝕜) := by
      have h8 : ((1 / n : ℝ) : 𝕜) * (star (c j) * c i * G i j) =
          ((1 / n : ℝ) : 𝕜) * (-1 / (((n : ℝ) - 1 : ℝ) : 𝕜)) := by
        calc _ = star (c j) * c i * ((1 / n : ℝ) : 𝕜) * G i j := by ring
          _ = _ := by rw [hprod]; push_cast; ring
      refine mul_left_cancel₀ ?_ h8
      exact RCLike.ofReal_ne_zero.2 (by positivity)
    calc G i j = star (c i) * c i * (star (c j) * c j) * G i j := by rw [hunit, hunit]; ring
      _ = star (c i) * c j * (star (c j) * c i * G i j) := by ring
      _ = _ := by rw [h7]
  exact ⟨⟨f, c, hc, fun a => (hbound a).1, hnumber, hentry⟩,
    fun h => ⟨f, c, hc, fun a => (hbound a).2 h, hnumber, hentry⟩⟩

theorem sharpMatrixTheorem : SharpMatrixTheorem 𝕜 := by
  intro d N hdN p hp hpc G h1 hle hrank
  obtain ⟨r, w, hrow, htrace, horth⟩ := exists_complement G hrank
  have hA := projectionLike hrow
  have hd : ∀ i, ‖(inner 𝕜 (w i) (w i) : 𝕜)‖ = ‖w i‖ ^ 2 := by
    intro i; rw [inner_self_eq_norm_sq_to_K]; simp
  have hdiag : ∀ i, ‖(inner 𝕜 (w i) (w i) : 𝕜)‖ ≤
      ∑ j ∈ univ.erase i, ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ * ‖G j i‖ := by
    intro i
    have h2 := horth i i
    rw [← add_sum_erase _ _ (mem_univ i), h1 i, mul_one] at h2
    rw [eq_neg_of_add_eq_zero_left h2, norm_neg]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))
  have hb := bound hA (B := fun i j => ‖G j i‖) (fun _ _ => norm_nonneg _) hdiag hp hpc fun h i j => hle h j i
  have hE : offEnergy p G = ∑ i, ∑ j ∈ univ.erase i, ‖G j i‖ ^ p := sum_off_swap fun i j => ‖G i j‖ ^ p
  simp only [hd] at hb
  rw [← hE] at hb
  have hcast : ((N - d : ℕ) : ℝ) = N - d := by rw [Nat.cast_sub hdN]
  have hmain : 2 * ((N : ℝ) - d) ≤ offEnergy p G := by linarith [hb.1]
  have heq : offEnergy p G = 2 * ((N : ℝ) - d) →
      IsSimplexUnion 3 (N - d) G ∧ (p ≠ criticalExponent → IsSimplexUnion 2 (N - d) G) := by
    intro h
    have htr : ∑ i, ‖w i‖ ^ 2 = (N : ℝ) - d := by linarith [hb.1]
    exact union_of_extremal h1 hrow horth (by rw [htr, hcast]) (hb.2 (by rw [htr]; exact h))
  refine ⟨hmain, fun hlt => ⟨fun h => (heq h).2 hlt.ne, fun h => ?_⟩,
    fun hpeq => ⟨fun h => (heq h).1, fun h => ?_⟩⟩
  · rw [offEnergy_union h hp (Or.inl le_rfl), hcast]
  · rw [offEnergy_union h hp (Or.inr ⟨le_rfl, hpeq⟩), hcast]

/-! ### Unit vectors -/

lemma gram_rank (v : Fin N → EuclideanSpace 𝕜 (Fin d)) : (gramMatrix 𝕜 v).rank ≤ d := by
  let E := (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  rw [← Matrix.finrank_span_range_col, ← LinearEquiv.finrank_map_eq E]
  have h1 : (Submodule.span 𝕜 (Set.range (gramMatrix 𝕜 v).col)).map
      (E : (Fin N → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ≤ LinearMap.range (coords v) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨v j, rfl⟩
  exact (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le _).trans (by simp))

lemma gram_diag {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) (i : Fin N) :
    gramMatrix 𝕜 v i i = 1 := by
  change (inner 𝕜 (v i) (v i) : 𝕜) = 1
  rw [inner_self_eq_norm_sq_to_K, hv]; simp

/-- The energy with and without the diagonal. -/
lemma energy_eq_off {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) (p : ℝ) :
    energy p v = N + offEnergy p (gramMatrix 𝕜 v) := by
  unfold energy offEnergy
  have h1 : ∀ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p =
      1 + ∑ j ∈ univ.erase i, ‖gramMatrix 𝕜 v i j‖ ^ p := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i)]
    have h2 : (inner 𝕜 (v i) (v i) : 𝕜) = 1 := gram_diag hv i
    rw [h2, norm_one, Real.one_rpow]; rfl
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib]; simp

lemma off_of_repeated (hdN : d ≤ N) {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) {p : ℝ}
    (hp : 0 < p) (h : IsRepeatedBasisOver 𝕜 1 v) : offEnergy p (gramMatrix 𝕜 v) = 2 * ((N : ℝ) - d) := by
  have h1 := energy_repeated (k := 1) (m := N - d) (by omega) hp h
  rw [energy_eq_off hv] at h1
  unfold basisEnergy at h1
  rw [Nat.cast_sub hdN] at h1
  push_cast at h1; linarith

/-- With classes of at most two elements the vectors form a repeated basis. -/
lemma repeated_of_union (hdN : d ≤ N) {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (h : IsSimplexUnion 2 (N - d) (gramMatrix 𝕜 v)) : IsRepeatedBasisOver 𝕜 1 v := by
  classical
  obtain ⟨f, c, hc, hle, hm, hG⟩ := h
  let n : Fin N → ℕ := fun a => #(univ.filter fun i => f i = a)
  have hn : ∀ i, n (f i) = 1 ∨ n (f i) = 2 := by
    intro i
    have h1 : 1 ≤ n (f i) := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have h2 : n (f i) ≤ 2 := hle (f i)
    omega
  have hnorm : ∀ i j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ = if f j = f i then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h2 : (inner 𝕜 (v i) (v i) : 𝕜) = 1 := gram_diag hv i
      rw [h2, norm_one, ite_eq_left rfl]
    · have h2 : (inner 𝕜 (v i) (v j) : 𝕜) = _ := hG i j hij
      rw [h2]
      by_cases hf : f i = f j
      · rw [ite_eq_left hf, ite_eq_left hf.symm]
        have h3 : n (f i) = 2 := by
          refine (hn i).resolve_left fun h => hij ?_
          exact card_le_one.1 (le_of_eq h) i (mem_filter.2 ⟨mem_univ _, rfl⟩) j
            (mem_filter.2 ⟨mem_univ _, hf.symm⟩)
        change ‖star (c i) * c j * (-1 / ((n (f i) : 𝕜) - 1))‖ = 1
        rw [h3, norm_mul, norm_mul, norm_star, hc, hc]
        have h4 : ((2 : ℕ) : 𝕜) - 1 = 1 := by push_cast; ring
        rw [h4, neg_div, norm_neg, div_one, norm_one, one_mul, one_mul]
      · rw [ite_eq_right hf, ite_eq_right (Ne.symm hf), norm_zero]
  have hsum : ∀ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = n (f i) := by
    intro i
    have : ∀ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = if f j = f i then (1 : ℝ) else 0 := by
      intro j; rw [hnorm]; split_ifs <;> norm_num
    simp only [this, sum_boole, n]
  -- the number of classes
  have hcount : ∑ i, 1 / ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = (d : ℝ) := by
    have h1 : ∀ i, 1 / ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 = 1 - 1 / 2 * if 2 ≤ n (f i) then 1 else 0 := by
      intro i
      rw [hsum]
      rcases hn i with h | h <;> rw [h] <;> norm_num
    have h2 : ∑ i, (if 2 ≤ n (f i) then (1 : ℝ) else 0) = 2 * (N - d : ℕ) := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) fun _ _ => mem_univ _]
      have h3 : ∀ a, ∑ i ∈ univ.filter (fun i => f i = a), (if 2 ≤ n (f i) then (1 : ℝ) else 0) =
          if 2 ≤ n a then 2 else 0 := by
        intro a
        rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
        change (n a : ℝ) * _ = _
        by_cases h : 2 ≤ n a
        · have : n a = 2 := le_antisymm (hle a) h
          simp [this]
        · simp [h]
      rw [sum_congr rfl fun a _ => h3 a, ← sum_filter, sum_const, hm, nsmul_eq_mul]; ring
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← mul_sum, h2, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hdN]
    ring
  refine repeated_of_equality hv hcount fun i => ⟨?_, fun j => ?_⟩
  · rw [hsum]
    rcases hn i with h | h <;> rw [h]
    · exact Or.inl rfl
    · right; push_cast; norm_num
  · rw [hnorm]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- A double sum, with two indices split off. -/
lemma sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] {i₁ i₂ : ι} (h : i₁ ≠ i₂) (G : ι → ι → ℝ) :
    ∑ i, ∑ j, G i j = G i₁ i₁ + G i₁ i₂ + G i₂ i₁ + G i₂ i₂ +
      ∑ j ∈ (univ.erase i₁).erase i₂, (G i₁ j + G i₂ j + G j i₁ + G j i₂) +
      ∑ i ∈ (univ.erase i₁).erase i₂, ∑ j ∈ (univ.erase i₁).erase i₂, G i j := by
  have h2 : i₂ ∈ (univ : Finset ι).erase i₁ := mem_erase.2 ⟨h.symm, mem_univ _⟩
  have hs : ∀ u : ι → ℝ, ∑ i, u i = u i₁ + (u i₂ + ∑ i ∈ (univ.erase i₁).erase i₂, u i) := fun u => by
    rw [add_sum_erase _ _ h2, add_sum_erase _ _ (mem_univ _)]
  rw [hs]
  simp only [hs (G i₁), hs (G i₂), fun i => hs (G i), sum_add_distrib]
  ring

/-- One equilateral triangle, `N - d - 1` pairs, and single vectors. Take an orthonormal basis with some
vectors doubled, and turn the two copies of one vector by the angles `± π / 6` away from a vector that is taken
once. -/
lemma exists_triangle (hdN : d < N) (hN : N < 2 * d) :
    ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧
      ∀ p : ℝ, criticalExponent < p → offEnergy p (gramMatrix 𝕜 v) < 2 * ((N : ℝ) - d) := by
  classical
  obtain ⟨w, -, b, f, c, hc, hf⟩ := exists_repeated (𝕜 := 𝕜) (k := 1) (m := N - d) (d := d) (N := N)
    (by omega) (by omega)
  have hcount := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := f) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)
  rw [card_univ, Fintype.card_fin] at hcount
  obtain ⟨a₁, ha₁⟩ : ∃ a, #(univ.filter fun i => f i = a) = 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ a ∈ (univ : Finset (Fin d)), #(univ.filter fun i => f i = a) = 1 + 1 := fun a _ =>
      (hf a).resolve_left (hcon a)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hcount
    omega
  obtain ⟨a₂, ha₂⟩ : ∃ a, #(univ.filter fun i => f i = a) = 1 + 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ a ∈ (univ : Finset (Fin d)), #(univ.filter fun i => f i = a) = 1 := fun a _ =>
      (hf a).resolve_right (hcon a)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hcount
    omega
  have ha : a₁ ≠ a₂ := fun h => by rw [h, ha₂] at ha₁; omega
  obtain ⟨i₁, h₁, i₂, h₂, h12⟩ := one_lt_card.1 (show 1 < #(univ.filter fun i => f i = a₂) by omega)
  have h₁ := (mem_filter.1 h₁).2
  have h₂ := (mem_filter.1 h₂).2
  set s : ℝ := Real.sqrt 3 / 2
  have hs : s * s = 3 / 4 := by
    simp only [s]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  -- the two turned vectors
  let turn : ℝ → EuclideanSpace 𝕜 (Fin d) := fun t => ((t : ℝ) : 𝕜) • b a₂ + ((-(1 / 2) : ℝ) : 𝕜) • b a₁
  let v : Fin N → EuclideanSpace 𝕜 (Fin d) := fun i =>
    if i = i₁ then turn s else if i = i₂ then turn (-s) else b (f i)
  have hb : ∀ a a', (inner 𝕜 (b a) (b a') : 𝕜) = if a = a' then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  have hturn : ∀ t u, (inner 𝕜 (turn t) (turn u) : 𝕜) = ((t * u + 1 / 4 : ℝ) : 𝕜) := by
    intro t u
    simp only [turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb, RCLike.conj_ofReal,
      ha, ha.symm, ite_true, ite_false]
    push_cast; ring
  have hturnb : ∀ t a, a ≠ a₂ → ‖(inner 𝕜 (turn t) (b a) : 𝕜)‖ = if a = a₁ then 1 / 2 else 0 := by
    intro t a h1
    simp only [turn, inner_add_left, inner_smul_left, hb, RCLike.conj_ofReal]
    by_cases h2 : a = a₁
    · subst h2
      simp only [ite_true, ha.symm, ite_false, mul_one, mul_zero, zero_add, RCLike.norm_ofReal]
      norm_num
    · simp [h2, Ne.symm h1, Ne.symm h2]
  have hv1 : v i₁ = turn s := by simp [v]
  have hv2 : v i₂ = turn (-s) := by simp [v, h12.symm]
  set r := (univ.erase i₁).erase i₂
  have hvr : ∀ i ∈ r, v i = b (f i) := by
    intro i hi
    obtain ⟨h3, h4⟩ := mem_erase.1 hi
    simp [v, h3, (mem_erase.1 h4).1]
  have hunit : ∀ i, ‖v i‖ = 1 := by
    have hl : ∀ t, t * t = 3 / 4 → ‖turn t‖ = 1 := by
      intro t ht
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (turn t)
      rw [hturn, ht] at h3
      have h4 : ‖turn t‖ ^ 2 = 1 := by
        have : ((3 / 4 + 1 / 4 : ℝ) : 𝕜) = ((‖turn t‖ ^ 2 : ℝ) : 𝕜) := by rw [h3]; push_cast; rfl
        rw [← RCLike.ofReal_inj.1 this]; norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
    intro i
    by_cases h3 : i = i₁
    · rw [h3, hv1]; exact hl _ hs
    · by_cases h4 : i = i₂
      · rw [h4, hv2]; exact hl _ (by linarith)
      · rw [hvr i (mem_erase.2 ⟨h4, mem_erase.2 ⟨h3, mem_univ _⟩⟩)]; exact b.orthonormal.1 _
  refine ⟨v, hunit, fun p hpc => ?_⟩
  have hp : 0 < p := by linarith [critical_gt]
  -- compare with the repeated basis
  let u : Fin N → EuclideanSpace 𝕜 (Fin d) := fun i => b (f i)
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => b.orthonormal.1 _
  have hu := off_of_repeated hdN.le hu1 hp ⟨b, f, fun _ => 1, fun i => ⟨norm_one, (one_smul _ _).symm⟩, hf⟩
  have hev := energy_eq_off hunit p
  have heu := energy_eq_off hu1 p
  set h : ℝ := (1 / 2) ^ p
  have hh : h < 1 / 3 := by
    have h3 : (2 : ℝ) ^ criticalExponent < 2 ^ p := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hpc
    rw [two_pow_critical] at h3
    simp only [h]
    rw [one_div, Real.inv_rpow two_pos.le, inv_lt_comm₀ (by positivity) (by norm_num)]
    norm_num; exact h3
  have hsymm : ∀ x y : EuclideanSpace 𝕜 (Fin d), ‖(inner 𝕜 x y : 𝕜)‖ = ‖(inner 𝕜 y x : 𝕜)‖ :=
    fun x y => norm_inner_symm x y
  -- the doubled vector does not occur elsewhere
  have hr2 : ∀ j ∈ r, f j ≠ a₂ := by
    intro j hj hfj
    obtain ⟨h3, h4⟩ := mem_erase.1 hj
    have h5 : ({i₁, i₂, j} : Finset (Fin N)) ⊆ univ.filter fun i => f i = a₂ := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨mem_univ _, h₁⟩, mem_filter.2 ⟨mem_univ _, h₂⟩, mem_filter.2 ⟨mem_univ _, hfj⟩]
    have h6 := card_le_card h5
    rw [ha₂, card_insert_of_notMem (by simp [h12, (mem_erase.1 h4).1.symm]), card_pair h3.symm] at h6
    omega
  have hn1 : ∑ j ∈ r, (if f j = a₁ then (1 : ℝ) else 0) = 1 := by
    have h3 : ∑ j, (if f j = a₁ then (1 : ℝ) else 0) = 1 := by rw [sum_boole, ha₁]; norm_num
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ (mem_erase.2 ⟨h12.symm, mem_univ i₂⟩),
      ite_eq_right (by rw [h₁]; exact ha.symm), ite_eq_right (by rw [h₂]; exact ha.symm)] at h3
    linarith
  have hEv : energy p v = 2 + 6 * h + ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p := by
    unfold energy
    rw [sum_split h12]
    have hrest : ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p =
        ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hvr i hi, hvr j hj]
    have hcross : ∑ j ∈ r, (‖(inner 𝕜 (v i₁) (v j) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v i₂) (v j) : 𝕜)‖ ^ p +
        ‖(inner 𝕜 (v j) (v i₁) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v j) (v i₂) : 𝕜)‖ ^ p) = 4 * h := by
      have h3 : ∀ j ∈ r, ‖(inner 𝕜 (v i₁) (v j) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v i₂) (v j) : 𝕜)‖ ^ p +
          ‖(inner 𝕜 (v j) (v i₁) : 𝕜)‖ ^ p + ‖(inner 𝕜 (v j) (v i₂) : 𝕜)‖ ^ p =
          4 * h * if f j = a₁ then 1 else 0 := by
        intro j hj
        rw [hsymm (v j) (v i₁), hsymm (v j) (v i₂), hvr j hj, hv1, hv2, hturnb _ _ (hr2 j hj),
          hturnb _ _ (hr2 j hj)]
        by_cases h4 : f j = a₁
        · simp only [h4, ite_true]; ring
        · simp only [h4, ite_false]; rw [Real.zero_rpow hp.ne']; ring
      rw [sum_congr rfl h3, ← mul_sum, hn1, mul_one]
    have hself : ∀ i, ‖(inner 𝕜 (v i) (v i) : 𝕜)‖ ^ p = 1 := by
      intro i
      have h3 : (inner 𝕜 (v i) (v i) : 𝕜) = 1 := gram_diag hunit i
      rw [h3, norm_one, Real.one_rpow]
    have h12' : ‖(inner 𝕜 (v i₁) (v i₂) : 𝕜)‖ ^ p = h := by
      rw [hv1, hv2, hturn, RCLike.norm_ofReal, mul_neg, hs]
      have : |(-(3 / 4) + 1 / 4 : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
      rw [this]
    rw [hrest, hcross, hself, hself, hsymm (v i₂) (v i₁), h12']; ring
  have hEu : energy p u = 4 + ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ p := by
    unfold energy
    rw [sum_split h12]
    have hcross : ∑ j ∈ r, (‖(inner 𝕜 (u i₁) (u j) : 𝕜)‖ ^ p + ‖(inner 𝕜 (u i₂) (u j) : 𝕜)‖ ^ p +
        ‖(inner 𝕜 (u j) (u i₁) : 𝕜)‖ ^ p + ‖(inner 𝕜 (u j) (u i₂) : 𝕜)‖ ^ p) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have h3 := hr2 j hj
      simp only [u, h₁, h₂, hb, h3, Ne.symm h3, ite_false, norm_zero, Real.zero_rpow hp.ne', add_zero]
    have hone : ∀ i i', f i = a₂ → f i' = a₂ → ‖(inner 𝕜 (u i) (u i') : 𝕜)‖ ^ p = 1 := by
      intro i i' h3 h4; simp [u, h3, h4]
    rw [hcross, hone _ _ h₁ h₁, hone _ _ h₁ h₂, hone _ _ h₂ h₁, hone _ _ h₂ h₂]; ring
  linarith

theorem sharpVectorTheorem : SharpVectorTheorem 𝕜 := by
  intro d N hdN
  refine ⟨fun p hp hpc v hv => ?_, fun h2 => ?_, exists_triangle⟩
  · obtain ⟨h1, h2, h3⟩ := sharpMatrixTheorem d N hdN p hp hpc (gramMatrix 𝕜 v) (gram_diag hv) (fun _ i j => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hv, hv, one_mul]) (gram_rank v)
    exact ⟨h1, fun hlt => ⟨fun h => repeated_of_union hdN hv ((h2 hlt).1 h), off_of_repeated hdN hv hp⟩, h3⟩
  · -- an orthonormal basis with some vectors doubled
    rcases Nat.lt_or_ge N (2 * d) with h | h
    · obtain ⟨v, hv, hrep⟩ := exists_repeated (𝕜 := 𝕜) (k := 1) (m := N - d) (d := d) (N := N) (by omega) (by omega)
      exact ⟨v, hv, fun p hp => off_of_repeated hdN hv hp hrep⟩
    · obtain rfl : N = 2 * d := le_antisymm h2 h
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨fun i => absurd i.2 (by simp), fun i => absurd i.2 (by simp), fun p _ => by
          unfold offEnergy
          have : IsEmpty (Fin (2 * 0)) := by simp
          simp⟩
      · obtain ⟨v, hv, b, f, c, hbf, hcount⟩ := exists_repeated (𝕜 := 𝕜) (k := 2) (m := 0) (d := d) (N := 2 * d) hd rfl
        -- every basis vector is taken exactly twice
        have hall : ∀ a, #(univ.filter fun i => f i = a) = 2 := by
          have h3 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (2 * d)))) (f := f) (t := univ)
            fun _ _ => mem_coe.2 (mem_univ _)
          rw [card_univ, Fintype.card_fin] at h3
          have h4 : ∀ a ∈ (univ : Finset (Fin d)), 2 ≤ #(univ.filter fun i => f i = a) := fun a _ => by
            rcases hcount a with h | h <;> omega
          have h5 : ∑ _a : Fin d, 2 = ∑ a, #(univ.filter fun i => f i = a) := by
            rw [← h3]; simp [mul_comm]
          exact fun a => ((sum_eq_sum_iff_of_le h4).1 h5 a (mem_univ a)).symm
        exact ⟨v, hv, fun p hp => off_of_repeated hdN hv hp ⟨b, f, c, hbf, fun a => Or.inr (hall a)⟩⟩

theorem sharpRealTheorem : SharpRealTheorem := by
  intro d N hdN p hp hpc v hv
  obtain ⟨h1, h2, -⟩ := (sharpVectorTheorem (𝕜 := ℝ) d N hdN).1 p hp hpc v hv
  refine ⟨h1, fun hlt => ?_⟩
  rw [← isRepeatedBasis_iff]
  exact h2 hlt

end FrameTransition
