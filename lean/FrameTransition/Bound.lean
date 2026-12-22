import FrameTransition.Projection
import FrameTransition.Statement
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The bound, and the absolute values in the case of equality

The projection to the orthogonal complement of the column space is a Gram matrix of vectors `w i`, and it
annihilates the columns of `G`.
-/

namespace FrameTransition

open Finset Module Real

variable {𝕜 : Type} [RCLike 𝕜] {d N : ℕ}

/-- The entries of the projection to the orthogonal complement of the columns, as inner products. -/
theorem exists_complement (G : Matrix (Fin N) (Fin N) 𝕜) (hG : G.rank ≤ d) :
    ∃ (r : ℕ) (w : Fin N → EuclideanSpace 𝕜 (Fin r)),
      (∀ i, ∑ j, ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ ^ 2 = ‖w i‖ ^ 2) ∧ (N : ℝ) - d ≤ ∑ i, ‖w i‖ ^ 2 ∧
      ∀ i k, ∑ j, inner 𝕜 (w i) (w j) * G j k = 0 := by
  let E := (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  let W := (Submodule.span 𝕜 (Set.range G.col)).map (E : (Fin N → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
  have hW : finrank 𝕜 W ≤ d := by
    rw [LinearEquiv.finrank_map_eq E, Matrix.finrank_span_range_col]; exact hG
  have hsum : finrank 𝕜 W + finrank 𝕜 Wᗮ = N := by
    rw [Submodule.finrank_add_finrank_orthogonal]; simp
  let b := stdOrthonormalBasis 𝕜 Wᗮ
  let w : Fin N → EuclideanSpace 𝕜 (Fin (finrank 𝕜 Wᗮ)) := fun i =>
    WithLp.toLp 2 fun a => star ((b a : EuclideanSpace 𝕜 (Fin N)) i)
  have hin : ∀ i j, (inner 𝕜 (w i) (w j) : 𝕜) =
      ∑ a, star ((b a : EuclideanSpace 𝕜 (Fin N)) j) * (b a : EuclideanSpace 𝕜 (Fin N)) i := by
    intro i j
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    simp [w, mul_comm]
  -- the rows of the projection
  let y : Fin N → Wᗮ := fun i => b.repr.symm (w i)
  have hy : ∀ i j, (y i : EuclideanSpace 𝕜 (Fin N)) j = star (inner 𝕜 (w i) (w j) : 𝕜) := by
    intro i j
    have h1 : (y i : EuclideanSpace 𝕜 (Fin N)) = ∑ a, w i a • (b a : EuclideanSpace 𝕜 (Fin N)) := by
      simp only [y]
      rw [← b.sum_repr (b.repr.symm (w i))]
      simp
    rw [h1, hin]
    simp [w, mul_comm]
  refine ⟨_, w, fun i => ?_, ?_, fun i k => ?_⟩
  · have h1 : ‖(y i : EuclideanSpace 𝕜 (Fin N))‖ ^ 2 = ‖w i‖ ^ 2 := by
      have : ‖y i‖ = ‖w i‖ := b.repr.symm.norm_map (w i)
      rw [← this]; rfl
    rw [← h1, EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun j _ => by rw [hy, norm_star]
  · have h1 : ∑ i, ‖w i‖ ^ 2 = (finrank 𝕜 Wᗮ : ℝ) := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [sum_comm]
      have : ∀ a, ∑ i, ‖w i a‖ ^ 2 = 1 := by
        intro a
        have h2 : ‖(b a : EuclideanSpace 𝕜 (Fin N))‖ = 1 := b.orthonormal.1 a
        have h3 : ∑ i, ‖w i a‖ ^ 2 = ‖(b a : EuclideanSpace 𝕜 (Fin N))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_congr rfl fun i _ => by simp [w]
        rw [h3, h2, one_pow]
      simp [this]
    rw [h1]
    have h2 : (N : ℝ) = finrank 𝕜 W + finrank 𝕜 Wᗮ := by exact_mod_cast hsum.symm
    have h3 : (finrank 𝕜 W : ℝ) ≤ d := by exact_mod_cast hW
    linarith
  · simp only [hin, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have h1 : (inner 𝕜 (b a : EuclideanSpace 𝕜 (Fin N)) (E (G.col k)) : 𝕜) = 0 := by
      have := (b a).2
      rw [Submodule.mem_orthogonal'] at this
      exact this _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩))
    rw [PiLp.inner_apply] at h1
    calc _ = (b a : EuclideanSpace 𝕜 (Fin N)) i *
          ∑ j, inner 𝕜 ((b a : EuclideanSpace 𝕜 (Fin N)) j) (E (G.col k) j) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          have : E (G.col k) j = G j k := rfl
          rw [this, RCLike.inner_apply, RCLike.star_def]; ring
      _ = 0 := by rw [h1, mul_zero]

lemma projectionLike {r : ℕ} {w : Fin N → EuclideanSpace 𝕜 (Fin r)}
    (h : ∀ i, ∑ j, ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ ^ 2 = ‖w i‖ ^ 2) :
    ProjectionLike fun i j => ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ := by
  have hd : ∀ i, ‖(inner 𝕜 (w i) (w i) : 𝕜)‖ = ‖w i‖ ^ 2 := by
    intro i; rw [inner_self_eq_norm_sq_to_K]; simp
  refine ⟨fun _ _ => norm_nonneg _, fun i j => norm_inner_symm _ _, fun i => by rw [h, hd], fun i j => ?_⟩
  rw [hd, hd, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-! ### Exponents -/

lemma critical_gt : 3 / 2 < criticalExponent := by
  unfold criticalExponent
  rw [lt_div_iff₀ (log_pos one_lt_two)]
  have h1 : log ((2 : ℝ) ^ 3) < log ((3 : ℝ) ^ 2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h1
  push_cast at h1; linarith

/-- The conjugate of the critical exponent. -/
lemma critical_conj : criticalExponent / (criticalExponent - 1) = 2 + expo := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have h1 := log_ratio_pos
  have h3 : log (3 / 2 : ℝ) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  unfold criticalExponent expo
  rw [h3] at h1 ⊢
  have h4 := h1.ne'
  have h5 := h2.ne'
  have h6 : log 3 / log 2 - 1 = (log 3 - log 2) / log 2 := by field_simp
  rw [h6]
  field_simp
  ring

lemma conj_ge {p : ℝ} (hp : 1 < p) (hpc : p ≤ criticalExponent) : 2 + expo ≤ p / (p - 1) := by
  rw [← critical_conj, div_le_div_iff₀ (by linarith [critical_gt]) (by linarith)]; nlinarith

lemma conj_gt {p : ℝ} (hp : 1 < p) (hpc : p < criticalExponent) : 2 + expo < p / (p - 1) := by
  rw [← critical_conj, div_lt_div_iff₀ (by linarith [critical_gt]) (by linarith)]; nlinarith

lemma two_pow_critical : (2 : ℝ) ^ criticalExponent = 3 := by
  rw [rpow_def_of_pos two_pos]
  unfold criticalExponent
  rw [mul_div_cancel₀ _ (log_pos one_lt_two).ne', exp_log three_pos]

lemma two_thirds_pow : (2 / 3 : ℝ) ^ (2 + expo) = (1 / 2) ^ criticalExponent := by
  have h1 : (3 / 2 : ℝ) ^ (2 + expo) = 3 := by
    rw [show 2 + expo = 1 + (1 + expo) by ring, rpow_add (by norm_num), three_halves_pow, rpow_one]; norm_num
  rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_rpow (by norm_num),
    inv_rpow (by norm_num), h1, two_pow_critical]

/-- Young's inequality with the case of equality, scaled for the application. -/
lemma young {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (2 * a) ^ (p / (p - 1)) * ((p - 1) / (2 * p)) + b ^ p * (1 / (2 * p)) ∧
    (a * b = (2 * a) ^ (p / (p - 1)) * ((p - 1) / (2 * p)) + b ^ p * (1 / (2 * p)) →
      b ^ p = (2 * a) ^ (p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set X := (2 * a) ^ q
  set Y := b ^ p
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hc1 : 0 < (p - 1) / (2 * p) := by positivity
  have hc2 : 0 < 1 / (2 * p) := by positivity
  rcases hb.eq_or_lt with hb0 | hb0
  · have hY0 : Y = 0 := by simp only [Y]; rw [← hb0, zero_rpow hp0.ne']
    rw [← hb0, hY0, mul_zero]
    refine ⟨by positivity, fun h => ?_⟩
    have : X * ((p - 1) / (2 * p)) = 0 := by linarith
    exact ((mul_eq_zero.1 this).resolve_right hc1.ne').symm
  have hYpos : 0 < Y := by positivity
  set θ := (p - 1) / p
  have hθ : 0 < θ := by positivity
  have hθ1 : θ < 1 := by simp only [θ]; rw [div_lt_one hp0]; linarith
  have hqθ : q * θ = 1 := by simp only [q, θ]; field_simp
  -- the product as a weighted geometric mean
  have hprod : 2 * (a * b) = Y * (X / Y) ^ θ := by
    rw [div_rpow hX hY]
    have h1 : X ^ θ = 2 * a := by
      simp only [X]; rw [← rpow_mul (by positivity), hqθ, rpow_one]
    have h2 : Y / Y ^ θ = b := by
      nth_rw 1 [← rpow_one Y]
      rw [← rpow_sub hYpos]
      simp only [Y]
      rw [← rpow_mul hb]
      have : p * (1 - θ) = 1 := by simp only [θ]; field_simp; ring
      rw [this, rpow_one]
    calc 2 * (a * b) = 2 * a * b := by ring
      _ = X ^ θ * (Y / Y ^ θ) := by rw [h1, h2]
      _ = _ := by ring
  have hrhs : 2 * (X * ((p - 1) / (2 * p)) + Y * (1 / (2 * p))) = Y * (1 + θ * (X / Y - 1)) := by
    simp only [θ]; field_simp; ring
  have hs : -1 ≤ X / Y - 1 := by
    have : 0 ≤ X / Y := by positivity
    linarith
  have h1 := rpow_one_add_le_one_add_mul_self hs hθ.le hθ1.le
  rw [show 1 + (X / Y - 1) = X / Y by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hY
  refine ⟨by linarith, fun heq => ?_⟩
  by_contra hne
  have h3 : X / Y - 1 ≠ 0 := by
    intro h
    have : X / Y = 1 := by linarith
    rw [div_eq_one_iff_eq hYpos.ne'] at this
    exact hne this.symm
  have h4 := rpow_one_add_lt_one_add_mul_self hs h3 hθ hθ1
  rw [show 1 + (X / Y - 1) = X / Y by ring] at h4
  have h5 := mul_lt_mul_of_pos_left h4 hYpos
  linarith

/-! ### The bound -/

lemma sum_off_swap (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j ∈ univ.erase i, F j i := by
  refine sum_comm' fun i j => ?_
  simp only [mem_univ, true_and, mem_erase, and_true]
  exact ne_comm

/-- What equality says about absolute values: `A` is the projection and `B i j` belongs to the entry `G j i`. -/
def Extremal (p : ℝ) (A B : Fin N → Fin N → ℝ) : Prop :=
  ∀ i, (∀ j, j ≠ i → A i j = 0 → B i j = 0) ∧
    (A i i ≠ 0 → ∃ n : ℕ, (n = 2 ∨ n = 3 ∧ p = criticalExponent) ∧ A i i = 1 / n ∧ #{j | A i j ≠ 0} = n ∧
      ∀ j, A i j ≠ 0 → A i j = 1 / n ∧ (j ≠ i → B i j = 1 / (n - 1)))

/-- The case `p > 1`. -/
lemma bound_large {A B : Fin N → Fin N → ℝ} (hA : ProjectionLike A) (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, A i i ≤ ∑ j ∈ univ.erase i, A i j * B i j) {p : ℝ} (hp : 1 < p) (hpc : p ≤ criticalExponent) :
    2 * ∑ i, A i i ≤ ∑ i, ∑ j ∈ univ.erase i, B i j ^ p ∧
    (∑ i, ∑ j ∈ univ.erase i, B i j ^ p = 2 * ∑ i, A i i → Extremal p A B) := by
  have hp0 : 0 < p := by linarith
  have ha := expo_gt
  set q := p / (p - 1)
  have hq : 2 + expo ≤ q := conj_ge hp hpc
  set T := ∑ i, A i i
  set E := ∑ i, ∑ j ∈ univ.erase i, B i j ^ p
  have hT := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hdiag i
  -- powers of the entries of the projection
  have hpow : ∀ i, ∀ j ∈ univ.erase i, (2 * A i j) ^ q ≤ 2 ^ (2 + expo) * A i j ^ (2 + expo) := by
    intro i j hj
    have h1 := hA.le_half (ne_of_mem_erase hj).symm
    have h2 := hA.nonneg i j
    rw [← mul_rpow two_pos.le h2]
    exact rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) (by linarith) hq
  have hproj := hA.sum_le
  have hbest : (2 : ℝ) ^ (2 + expo) * best = 2 := by
    unfold best; rw [← rpow_add two_pos]; norm_num
  have hX : ∑ i, ∑ j ∈ univ.erase i, (2 * A i j) ^ q ≤ 2 ^ (2 + expo) *
      ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]; exact sum_le_sum (hpow i)
  have hX2 : 2 ^ (2 + expo) * ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) ≤ 2 * T := by
    have := mul_le_mul_of_nonneg_left hproj.1 (show (0 : ℝ) ≤ 2 ^ (2 + expo) by positivity)
    rwa [← mul_assoc, hbest] at this
  have hY : ∑ i, ∑ j ∈ univ.erase i, A i j * B i j ≤ ∑ i, ∑ j ∈ univ.erase i,
      ((2 * A i j) ^ q * ((p - 1) / (2 * p)) + B i j ^ p * (1 / (2 * p))) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (young hp (hA.nonneg i j) (hB i j)).1
  have hYs : ∑ i, ∑ j ∈ univ.erase i, ((2 * A i j) ^ q * ((p - 1) / (2 * p)) + B i j ^ p * (1 / (2 * p))) =
      (∑ i, ∑ j ∈ univ.erase i, (2 * A i j) ^ q) * ((p - 1) / (2 * p)) + E * (1 / (2 * p)) := by
    simp only [sum_add_distrib, ← sum_mul]; rfl
  have hc1 : 0 < (p - 1) / (2 * p) := div_pos (by linarith) (by linarith)
  have hc2 : 0 < 1 / (2 * p) := by positivity
  have hcc : 2 * T * ((p - 1) / (2 * p)) + 2 * T * (1 / (2 * p)) = T := by field_simp; ring
  have hXc := mul_le_mul_of_nonneg_right (hX.trans hX2) hc1.le
  have hmain : 2 * T ≤ E := by
    have : 2 * T * (1 / (2 * p)) ≤ E * (1 / (2 * p)) := by linarith
    exact le_of_mul_le_mul_right this hc2
  refine ⟨hmain, fun heq => ?_⟩
  -- all inequalities are equalities
  have hE : E * (1 / (2 * p)) = 2 * T * (1 / (2 * p)) := by rw [heq]
  have h1 : ∑ i, ∑ j ∈ univ.erase i, (2 * A i j) ^ q = 2 * T := by
    refine le_antisymm (hX.trans hX2) (le_of_mul_le_mul_right ?_ hc1)
    linarith
  have h2 : ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) = best * T := by
    have h3 : (2 : ℝ) ^ (2 + expo) * ∑ i, ∑ j ∈ univ.erase i, A i j ^ (2 + expo) = 2 ^ (2 + expo) * (best * T) := by
      rw [← mul_assoc, hbest]; linarith
    exact mul_left_cancel₀ (show (2 : ℝ) ^ (2 + expo) ≠ 0 by positivity) h3
  have h3 : ∀ i, ∀ j ∈ univ.erase i, (2 * A i j) ^ q = 2 ^ (2 + expo) * A i j ^ (2 + expo) := by
    have h4 : ∑ i, ∑ j ∈ univ.erase i, (2 * A i j) ^ q =
        ∑ i, ∑ j ∈ univ.erase i, 2 ^ (2 + expo) * A i j ^ (2 + expo) := by
      simp only [← mul_sum]; linarith
    intro i j hj
    have h5 := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum (hpow i)).1 h4 i (mem_univ i)
    exact (sum_eq_sum_iff_of_le (hpow i)).1 h5 j hj
  have h4 : ∀ i, ∀ j ∈ univ.erase i, B i j ^ p = (2 * A i j) ^ q := by
    have h5 : ∑ i, ∑ j ∈ univ.erase i, A i j * B i j = ∑ i, ∑ j ∈ univ.erase i,
        ((2 * A i j) ^ q * ((p - 1) / (2 * p)) + B i j ^ p * (1 / (2 * p))) := by
      refine le_antisymm hY ?_
      rw [hYs, h1]; linarith
    intro i j hj
    have h6 := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum fun j _ =>
      (young hp (hA.nonneg i j) (hB i j)).1).1 h5 i (mem_univ i)
    exact (young hp (hA.nonneg i j) (hB i j)).2
      ((sum_eq_sum_iff_of_le fun j _ => (young hp (hA.nonneg i j) (hB i j)).1).1 h6 j hj)
  have hroot : ∀ i j, ∀ y : ℝ, 0 ≤ y → B i j ^ p = y ^ p → B i j = y := fun i j y hy h =>
    (rpow_left_inj (hB i j) hy hp0.ne').1 h
  intro i
  refine ⟨fun j hj h0 => hroot i j 0 le_rfl ?_, fun hi => ?_⟩
  · rw [h4 i j (mem_erase.2 ⟨hj, mem_univ _⟩), h0, mul_zero, zero_rpow (by linarith), zero_rpow hp0.ne']
  obtain ⟨n, hn, hx, hcard, hval⟩ := hproj.2 h2 i hi
  rcases hn with rfl | rfl
  · refine ⟨2, Or.inl rfl, hx, hcard, fun j hj => ⟨(hval j).resolve_left hj, fun hji => hroot i j _ (by norm_num) ?_⟩⟩
    rw [h4 i j (mem_erase.2 ⟨hji, mem_univ _⟩), (hval j).resolve_left hj]
    norm_num
  · -- triples only at the critical exponent
    have hpeq : p = criticalExponent := by
      by_contra hne
      have hlt := conj_gt hp (lt_of_le_of_ne hpc hne)
      obtain ⟨j, hj, hji⟩ := exists_mem_ne (show 1 < #{j | A i j ≠ 0} by rw [hcard]; norm_num) i
      have hj := (mem_filter.1 hj).2
      have h5 := h3 i j (mem_erase.2 ⟨hji, mem_univ _⟩)
      have h6 := (hval j).resolve_left hj
      rw [← mul_rpow two_pos.le (hA.nonneg i j), h6] at h5
      have h7 : (2 * (1 / (3 : ℕ)) : ℝ) = 2 / 3 := by norm_num
      rw [h7] at h5
      have := rpow_lt_rpow_of_exponent_gt (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num) hlt
      linarith
    refine ⟨3, Or.inr ⟨rfl, hpeq⟩, hx, hcard, fun j hj => ⟨(hval j).resolve_left hj, fun hji =>
      hroot i j _ (by norm_num) ?_⟩⟩
    rw [h4 i j (mem_erase.2 ⟨hji, mem_univ _⟩), (hval j).resolve_left hj]
    have h7 : (2 * (1 / (3 : ℕ)) : ℝ) = 2 / 3 := by norm_num
    have h8 : (1 / ((3 : ℕ) - 1) : ℝ) = 1 / 2 := by norm_num
    have h9 : q = 2 + expo := by simp only [q]; rw [hpeq, critical_conj]
    rw [h7, h8, h9, two_thirds_pow, hpeq]

/-- The case `p = 1`. -/
lemma bound_one {A B : Fin N → Fin N → ℝ} (hA : ProjectionLike A) (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, A i i ≤ ∑ j ∈ univ.erase i, A i j * B i j) (p : ℝ) :
    2 * ∑ i, A i i ≤ ∑ i, ∑ j ∈ univ.erase i, B i j ∧
    (∑ i, ∑ j ∈ univ.erase i, B i j = 2 * ∑ i, A i i → Extremal p A B) := by
  have hterm : ∀ i, ∀ j ∈ univ.erase i, A i j * B i j ≤ 1 / 2 * B i j := fun i j hj =>
    mul_le_mul_of_nonneg_right (hA.le_half (ne_of_mem_erase hj).symm) (hB i j)
  have hT := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hdiag i
  have hS := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => sum_le_sum (hterm i)
  have hhalf : ∑ i, ∑ j ∈ univ.erase i, 1 / 2 * B i j = 1 / 2 * ∑ i, ∑ j ∈ univ.erase i, B i j := by
    simp only [mul_sum]
  rw [hhalf] at hS
  refine ⟨by linarith, fun heq => ?_⟩
  have h1 : ∀ i, A i i = ∑ j ∈ univ.erase i, A i j * B i j := fun i =>
    (sum_eq_sum_iff_of_le fun i _ => hdiag i).1 (by linarith) i (mem_univ i)
  have h2 : ∀ i, ∀ j ∈ univ.erase i, A i j * B i j = 1 / 2 * B i j := by
    intro i j hj
    have h3 := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum (hterm i)).1
      (by rw [hhalf]; linarith) i (mem_univ i)
    exact (sum_eq_sum_iff_of_le (hterm i)).1 h3 j hj
  intro i
  refine ⟨fun j hj h0 => ?_, fun hi => ?_⟩
  · have := h2 i j (mem_erase.2 ⟨hj, mem_univ _⟩)
    rw [h0, zero_mul] at this; linarith
  -- some entry is one half
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ univ.erase i, A i j * B i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hi (by rw [h1 i, sum_eq_zero hcon])
  have hji := ne_of_mem_erase hj
  have hAj : A i j = 1 / 2 := by
    have := h2 i j hj
    have hBj : B i j ≠ 0 := fun h => hne (by rw [h, mul_zero])
    exact mul_right_cancel₀ hBj this
  have hrow := hA.row i
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj, hAj] at hrow
  have hrest : 0 ≤ ∑ l ∈ (univ.erase i).erase j, A i l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hAi : A i i = 1 / 2 := by
    have : (A i i - 1 / 2) ^ 2 ≤ 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    linarith
  have hzero : ∀ l, l ≠ i → l ≠ j → A i l = 0 := by
    intro l hli hlj
    have h3 : ∑ l ∈ (univ.erase i).erase j, A i l ^ 2 = 0 := by rw [hAi] at hrow; linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 l
      (mem_erase.2 ⟨hlj, mem_erase.2 ⟨hli, mem_univ _⟩⟩))
  have hsupp : (univ.filter fun l => A i l ≠ 0) = {i, j} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      exact h (hzero l hcon.1 hcon.2)
    · rintro (rfl | rfl)
      · exact hi
      · rw [hAj]; norm_num
  have hBj : B i j = 1 := by
    have h3 := h1 i
    rw [← add_sum_erase _ _ hj, sum_eq_zero (s := (univ.erase i).erase j) fun l hl => by
      obtain ⟨h4, h5⟩ := mem_erase.1 hl
      rw [hzero l (ne_of_mem_erase h5) h4, zero_mul], hAj, hAi] at h3
    linarith
  refine ⟨2, Or.inl rfl, by rw [hAi]; norm_num, by rw [hsupp, card_pair hji.symm], fun l hl => ?_⟩
  have hl : l = i ∨ l = j := by
    have : l ∈ univ.filter fun l => A i l ≠ 0 := mem_filter.2 ⟨mem_univ _, hl⟩
    rw [hsupp] at this; simpa using this
  rcases hl with rfl | rfl
  · exact ⟨by rw [hAi]; norm_num, fun h => absurd rfl h⟩
  · exact ⟨by rw [hAj]; norm_num, fun _ => by rw [hBj]; norm_num⟩

/-- The bound in terms of the trace of the projection, for all exponents. -/
theorem bound {A B : Fin N → Fin N → ℝ} (hA : ProjectionLike A) (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, A i i ≤ ∑ j ∈ univ.erase i, A i j * B i j) {p : ℝ} (hp : 0 < p) (hpc : p ≤ criticalExponent)
    (hB1 : p < 1 → ∀ i j, B i j ≤ 1) :
    2 * ∑ i, A i i ≤ ∑ i, ∑ j ∈ univ.erase i, B i j ^ p ∧
    (∑ i, ∑ j ∈ univ.erase i, B i j ^ p = 2 * ∑ i, A i i → Extremal p A B) := by
  rcases lt_trichotomy p 1 with h | h | h
  · have h1 := bound_one hA hB hdiag p
    have h2 : ∑ i, ∑ j ∈ univ.erase i, B i j ≤ ∑ i, ∑ j ∈ univ.erase i, B i j ^ p := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      nth_rw 1 [← rpow_one (B i j)]
      exact rpow_le_rpow_of_exponent_ge' (hB i j) (hB1 h i j) hp.le h.le
    exact ⟨h1.1.trans h2, fun heq => h1.2 (le_antisymm (by linarith) h1.1)⟩
  · subst h
    simp only [rpow_one]
    exact bound_one hA hB hdiag 1
  · exact bound_large hA hB hdiag h hpc

end FrameTransition
