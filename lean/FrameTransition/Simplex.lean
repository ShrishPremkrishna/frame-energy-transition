import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# An inequality for probability vectors

With `a = log 2 / log (3 / 2) - 1` and `z = a / (2 (1 + a))` let `F x = x (x ^ a / 2 - h x)`, where
`h x = (y - 1 / 2) y ^ a` for `y = max x z`. The sum of `F` over a probability vector is at most
`2 ^ (-1 - a)`, with equality only for the uniform vectors on two or three positions. The proof compares
`F` with a few linear functions.
-/

namespace FrameTransition

open Finset Real

/-- The exponent `a`. -/
noncomputable def expo : ℝ := log 2 / log (3 / 2) - 1

/-- The best constant. -/
noncomputable def best : ℝ := 2 ^ (-1 - expo)

/-- The point where the increasing part begins. -/
noncomputable def cut : ℝ := expo / (2 * (1 + expo))

lemma log_ratio_pos : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)

lemma three_halves_pow : (3 / 2 : ℝ) ^ (1 + expo) = 2 := by
  rw [rpow_def_of_pos (by norm_num)]
  have : log (3 / 2 : ℝ) * (1 + expo) = log 2 := by
    unfold expo; have := log_ratio_pos.ne'; field_simp; ring
  rw [this, exp_log two_pos]

lemma pow_root {x r : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hn : 0 < n) (hr : r = m / n) : (x ^ r) ^ n = x ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← rpow_natCast, ← rpow_mul hx, hr, div_mul_cancel₀ _ hn', rpow_natCast]

lemma expo_gt : 709 / 1000 < expo := by
  by_contra h
  push Not at h
  have h1 : (3 / 2 : ℝ) ^ (1 + expo) ≤ (3 / 2 : ℝ) ^ (1709 / 1000 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [three_halves_pow] at h1
  have h2 := pow_le_pow_left₀ zero_le_two h1 1000
  rw [pow_root (m := 1709) (n := 1000) (by norm_num) (by norm_num) (by norm_num)] at h2
  have h3 : ¬(2 : ℝ) ^ 1000 ≤ (3 / 2) ^ 1709 := by
    rw [div_pow, le_div_iff₀ (by positivity), ← pow_add]
    exact_mod_cast (show ¬2 ^ (1000 + 1709) ≤ 3 ^ 1709 by decide +kernel)
  exact h3 h2

lemma expo_lt : expo < 71 / 100 := by
  by_contra h
  push Not at h
  have h1 : (3 / 2 : ℝ) ^ (171 / 100 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 + expo) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [three_halves_pow] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 100
  rw [pow_root (m := 171) (n := 100) (by norm_num) (by norm_num) (by norm_num)] at h2
  norm_num at h2

lemma best_pos : 0 < best := rpow_pos_of_pos two_pos _

lemma best_ge : 3056 / 10000 ≤ best := by
  have h1 : (2 : ℝ) ^ (-(171 / 100) : ℝ) ≤ best :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [expo_lt])
  refine le_trans ?_ h1
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
  rw [rpow_neg zero_le_two, inv_pow, pow_root (m := 171) (n := 100) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma half_pow : (1 / 2 : ℝ) ^ expo = 2 * best := by
  unfold best
  rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two]
  nth_rw 2 [← rpow_one (2 : ℝ)]
  rw [← rpow_add two_pos]; congr 1; ring

lemma third_pow : (1 / 3 : ℝ) ^ expo = 3 / 2 * best := by
  have h1 := three_halves_pow
  rw [div_rpow (by norm_num) zero_le_two, div_eq_iff (by positivity)] at h1
  have h2 : best = ((2 : ℝ) ^ (1 + expo))⁻¹ := by
    unfold best; rw [← rpow_neg zero_le_two]; congr 1; ring
  rw [rpow_add three_pos, rpow_one] at h1
  rw [h2, one_div, inv_rpow (by norm_num)]
  have h3 : (0 : ℝ) < 3 ^ expo := by positivity
  have h4 : (0 : ℝ) < 2 ^ (1 + expo) := by positivity
  field_simp
  linarith

lemma cut_gt : 2074 / 10000 < cut := by
  unfold cut
  have := expo_gt
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

lemma cut_lt : cut < 2077 / 10000 := by
  unfold cut
  have := expo_gt
  have := expo_lt
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma expo_eq_cut : expo = cut * (2 * (1 + expo)) := by
  unfold cut
  have := expo_gt
  rw [div_mul_cancel₀]; linarith

lemma rpow_le_of_pow_le {x y r : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) (hr : r = m / n)
    (h : x ^ m ≤ y ^ n) : x ^ r ≤ y := by
  refine le_of_pow_le_pow_left₀ hn.ne' hy ?_
  rwa [pow_root hx hn hr]

/-- An upper bound for a power by a root of a rational number. -/
lemma pow_le_of_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a ^ 709 * d ^ 1000 ≤ c ^ 1000 * b ^ 709) :
    ((a : ℝ) / b) ^ 709 ≤ ((c : ℝ) / d) ^ 1000 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma pow_le_of {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (h : x ^ 709 ≤ y ^ 1000) : x ^ expo ≤ y := by
  have h1 : x ^ expo ≤ x ^ (709 / 1000 : ℝ) := rpow_le_rpow_of_exponent_ge hx hx1 expo_gt.le
  exact h1.trans (rpow_le_of_pow_le (m := 709) (n := 1000) hx.le hy.le (by norm_num) (by norm_num) h)

lemma cut_pow_le : cut ^ expo ≤ 3285 / 10000 := by
  have hc := cut_gt
  have h1 : cut ^ expo ≤ (2077 / 10000 : ℝ) ^ expo :=
    rpow_le_rpow (by linarith) cut_lt.le (by linarith [expo_gt])
  refine h1.trans (pow_le_of (by norm_num) (by norm_num) (by norm_num) ?_)
  have h := pow_le_of_nat (a := 2077) (b := 10000) (c := 3285) (d := 10000) (by norm_num) (by norm_num)
    (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

lemma mid_pow_le : (43 / 100 : ℝ) ^ expo ≤ 55 / 100 := by
  refine pow_le_of (by norm_num) (by norm_num) (by norm_num) ?_
  have h := pow_le_of_nat (a := 43) (b := 100) (c := 55) (d := 100) (by norm_num) (by norm_num)
    (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

/-- Bernoulli's inequality at the point `t`. -/
lemma pow_le_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ expo ≤ t ^ expo * (1 - expo + expo * (x / t)) := by
  have h1 := rpow_one_add_le_one_add_mul_self (s := x / t - 1) (p := expo)
    (by have : 0 ≤ x / t := by positivity
        linarith) (by linarith [expo_gt]) (by linarith [expo_lt])
  rw [show 1 + (x / t - 1) = x / t by ring, div_rpow hx ht.le, div_le_iff₀ (by positivity)] at h1
  linarith

/-! ### The functions -/

/-- The transferred part. -/
noncomputable def shift (x : ℝ) : ℝ := (max x cut - 1 / 2) * max x cut ^ expo

/-- The function that is added up. -/
noncomputable def cost (x : ℝ) : ℝ := x * (x ^ expo / 2 - shift x)

lemma shift_mono {x y : ℝ} (h : x ≤ y) : shift x ≤ shift y := by
  unfold shift
  set s := max x cut
  set t := max y cut
  have hst : s ≤ t := max_le_max_right _ h
  have hs : cut ≤ s := le_max_right _ _
  have hc := cut_gt
  have ha := expo_gt
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hsp : 0 < s ^ expo := by positivity
  have htp : 0 < t ^ expo := by positivity
  have hpow : s ^ expo ≤ t ^ expo := rpow_le_rpow hs0.le hst (by linarith)
  rcases le_or_gt (1 / 2) s with h2 | h2
  · exact mul_le_mul (by linarith) hpow hsp.le (by linarith)
  rcases le_or_gt (1 / 2) t with h3 | h3
  · have h4 : (s - 1 / 2) * s ^ expo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsp.le
    have h5 : 0 ≤ (t - 1 / 2) * t ^ expo := mul_nonneg (by linarith) htp.le
    linarith
  · have h4 := pow_le_tangent ht0.le hs0
    have h5 : (1 / 2 - t) * (1 - expo + expo * (t / s)) ≤ 1 / 2 - s := by
      have e1 : 1 - expo + expo * (t / s) = 1 + expo * (t - s) / s := by field_simp; ring
      rw [e1]
      have h6 : expo * (1 / 2 - s) ≤ s := by
        have h7 : expo / 2 = cut * (1 + expo) := by have := expo_eq_cut; linarith
        nlinarith
      have h8 : (1 / 2 - t) * (1 + expo * (t - s) / s) =
          1 / 2 - s + ((t - s) * (expo * (1 / 2 - s) - s) - expo * (t - s) ^ 2) / s := by
        field_simp; ring
      rw [h8]
      have h9 : ((t - s) * (expo * (1 / 2 - s) - s) - expo * (t - s) ^ 2) / s ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hs0.le
        have h10 : (t - s) * (expo * (1 / 2 - s) - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h11 : 0 ≤ expo * (t - s) ^ 2 := by positivity
        linarith
      linarith
    have h6 : (1 / 2 - t) * t ^ expo ≤ (1 / 2 - s) * s ^ expo := by
      calc (1 / 2 - t) * t ^ expo ≤ (1 / 2 - t) * (s ^ expo * (1 - expo + expo * (t / s))) :=
            mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = (1 / 2 - t) * (1 - expo + expo * (t / s)) * s ^ expo := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hsp.le
    linarith

lemma shift_le {x : ℝ} (hx : 0 ≤ x) : shift x ≤ (x - 1 / 2) * x ^ expo := by
  rcases le_or_gt cut x with h | h
  · unfold shift; rw [max_eq_left h]
  · unfold shift
    rw [max_eq_right h.le]
    have hc := cut_gt
    have hc' := cut_lt
    have hz : 0 < cut := by linarith
    have hzp : 0 < cut ^ expo := by positivity
    have h1 := pow_le_tangent hx hz
    have ha := expo_gt
    have h2 : (1 / 2 - x) * (1 - expo + expo * (x / cut)) ≤ 1 / 2 - cut := by
      have h3 : expo * (x / cut) = 2 * (1 + expo) * x := by
        nth_rw 1 [expo_eq_cut]; field_simp
      rw [h3]
      have h4 : expo = cut * (2 * (1 + expo)) := expo_eq_cut
      nlinarith [mul_nonneg (show 0 ≤ 2 * (1 + expo) by linarith) (sq_nonneg (x - cut))]
    have h5 : (1 / 2 - x) * x ^ expo ≤ (1 / 2 - cut) * cut ^ expo := by
      calc (1 / 2 - x) * x ^ expo ≤ (1 / 2 - x) * (cut ^ expo * (1 - expo + expo * (x / cut))) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 / 2 - x) * (1 - expo + expo * (x / cut)) * cut ^ expo := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hzp.le
    linarith

lemma cost_high {x : ℝ} (h : cut ≤ x) : cost x = x * (1 - x) * x ^ expo := by
  unfold cost shift; rw [max_eq_left h]; ring

lemma cost_ge {x : ℝ} (hx : 0 ≤ x) : x * (1 - x) * x ^ expo ≤ cost x := by
  unfold cost
  have := mul_le_mul_of_nonneg_left (shift_le hx) hx
  linarith

lemma cost_low {x : ℝ} (hx : 0 ≤ x) (h : x ≤ cut) :
    cost x ≤ 3285 / 10000 * (x * (4381 / 10000 + 171 / 100 * x)) := by
  have hc := cut_gt
  have hc' := cut_lt
  have ha := expo_gt
  have ha' := expo_lt
  have hz : 0 < cut := by linarith
  have h1 := pow_le_tangent hx hz
  have h3 : expo * (x / cut) = 2 * (1 + expo) * x := by
    nth_rw 1 [expo_eq_cut]; field_simp
  rw [h3] at h1
  have h4 : cost x = x * (x ^ expo / 2 + (1 / 2 - cut) * cut ^ expo) := by
    unfold cost shift; rw [max_eq_right h]; ring
  rw [h4]
  have h5 : x ^ expo / 2 + (1 / 2 - cut) * cut ^ expo ≤
      cut ^ expo * (1 - cut - expo / 2 + (1 + expo) * x) := by linarith
  have h6 : 0 ≤ 1 - cut - expo / 2 + (1 + expo) * x := by nlinarith
  have h7 : 1 - cut - expo / 2 + (1 + expo) * x ≤ 4381 / 10000 + 171 / 100 * x := by nlinarith
  calc x * (x ^ expo / 2 + (1 / 2 - cut) * cut ^ expo)
      ≤ x * (cut ^ expo * (1 - cut - expo / 2 + (1 + expo) * x)) := mul_le_mul_of_nonneg_left h5 hx
    _ ≤ x * (3285 / 10000 * (4381 / 10000 + 171 / 100 * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul cut_pow_le h7 h6 (by norm_num)) hx
    _ = _ := by ring

/-! ### Comparison with linear functions -/

lemma cost_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 16 / 100) : cost x ≤ 2338 / 10000 * x := by
  have := cost_low hx (h.trans (by linarith [cut_gt]))
  nlinarith

lemma cost_smaller {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 12 / 100) : cost x ≤ 2114 / 10000 * x := by
  have := cost_low hx (h.trans (by linarith [cut_gt]))
  nlinarith

/-- The tangent at `1 / 2`. -/
lemma cost_half {x : ℝ} (hx : 0 ≤ x) : cost x ≤ best * (1 / 2 + expo * (x - 1 / 2)) ∧
    (cost x = best * (1 / 2 + expo * (x - 1 / 2)) → x = 1 / 2) := by
  have ha := expo_gt
  have ha' := expo_lt
  have hb := best_ge
  rcases le_or_gt cut x with h | h
  · have h1 := pow_le_tangent hx (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [half_pow] at h1
    have h1' : x ^ expo ≤ 2 * best * (1 - expo + 2 * expo * x) := by
      refine h1.trans (le_of_eq ?_); ring
    rcases le_or_gt x 1 with hx1 | hx1
    · have h2 : cost x ≤ x * (1 - x) * (2 * best * (1 - expo + 2 * expo * x)) := by
        rw [cost_high h]
        exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hx (by linarith))
      have h3 : best * (1 / 2 + expo * (x - 1 / 2)) - x * (1 - x) * (2 * best * (1 - expo + 2 * expo * x)) =
          best * ((x - 1 / 2) ^ 2 * (4 * expo * x + 2 - 2 * expo)) := by ring
      have h4 : 0 < 4 * expo * x + 2 - 2 * expo := by nlinarith
      have h5 : 0 ≤ best * ((x - 1 / 2) ^ 2 * (4 * expo * x + 2 - 2 * expo)) :=
        mul_nonneg best_pos.le (mul_nonneg (sq_nonneg _) h4.le)
      refine ⟨by linarith, fun heq => ?_⟩
      have h6 : best * ((x - 1 / 2) ^ 2 * (4 * expo * x + 2 - 2 * expo)) = 0 := by linarith
      have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left best_pos.ne')).resolve_right h4.ne'
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h7]
    · have h2 : cost x ≤ 0 := by
        rw [cost_high h]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx (by linarith)) (by positivity)
      have h3 : 0 < best * (1 / 2 + expo * (x - 1 / 2)) := mul_pos best_pos (by nlinarith)
      exact ⟨by linarith, fun heq => by linarith⟩
  · have h1 := cost_low hx h.le
    have h2 := cut_lt
    have h3 : 145 / 1000 + 709 / 1000 * x ≤ 1 / 2 + expo * (x - 1 / 2) := by nlinarith
    have h4 : 3056 / 10000 * (145 / 1000 + 709 / 1000 * x) ≤ best * (1 / 2 + expo * (x - 1 / 2)) :=
      mul_le_mul hb h3 (by positivity) best_pos.le
    have h5 : 3285 / 10000 * (x * (4381 / 10000 + 171 / 100 * x)) < 3056 / 10000 * (145 / 1000 + 709 / 1000 * x) := by
      nlinarith
    exact ⟨by linarith, fun heq => by linarith⟩

/-- The tangent at `1 / 3`. -/
lemma cost_third {x : ℝ} (h16 : 16 / 100 ≤ x) (hx1 : x ≤ 1) :
    cost x ≤ best * (1 / 3 + (1 + 2 * expo) / 2 * (x - 1 / 3)) ∧
    (cost x = best * (1 / 3 + (1 + 2 * expo) / 2 * (x - 1 / 3)) → x = 1 / 3) := by
  have ha := expo_gt
  have ha' := expo_lt
  have hb := best_ge
  have hx : 0 ≤ x := by linarith
  rcases le_or_gt cut x with h | h
  · have hc := cut_gt
    have h1 := pow_le_tangent hx (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [third_pow] at h1
    have h1' : x ^ expo ≤ 3 / 2 * best * (1 - expo + 3 * expo * x) := by
      refine h1.trans (le_of_eq ?_); ring
    have h2 : cost x ≤ x * (1 - x) * (3 / 2 * best * (1 - expo + 3 * expo * x)) := by
      rw [cost_high h]
      exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hx (by linarith))
    have h3 : best * (1 / 3 + (1 + 2 * expo) / 2 * (x - 1 / 3)) -
        x * (1 - x) * (3 / 2 * best * (1 - expo + 3 * expo * x)) =
        best * ((x - 1 / 3) ^ 2 * (3 / 2 * (3 * expo * x + 1 - 2 * expo))) := by ring
    have h4 : 0 < 3 / 2 * (3 * expo * x + 1 - 2 * expo) := by nlinarith
    have h5 : 0 ≤ best * ((x - 1 / 3) ^ 2 * (3 / 2 * (3 * expo * x + 1 - 2 * expo))) :=
      mul_nonneg best_pos.le (mul_nonneg (sq_nonneg _) h4.le)
    refine ⟨by linarith, fun heq => ?_⟩
    have h6 : best * ((x - 1 / 3) ^ 2 * (3 / 2 * (3 * expo * x + 1 - 2 * expo))) = 0 := by linarith
    have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left best_pos.ne')).resolve_right h4.ne'
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h7]
  · have h1 := cost_low hx h.le
    have h2 := cut_lt
    have h3 : 1 / 3 + 121 / 100 * (x - 1 / 3) ≤ 1 / 3 + (1 + 2 * expo) / 2 * (x - 1 / 3) := by nlinarith
    have h4 : 3056 / 10000 * (1 / 3 + 121 / 100 * (x - 1 / 3)) ≤
        best * (1 / 3 + (1 + 2 * expo) / 2 * (x - 1 / 3)) :=
      mul_le_mul hb h3 (by linarith) best_pos.le
    have h5 : 3285 / 10000 * (x * (4381 / 10000 + 171 / 100 * x)) <
        3056 / 10000 * (1 / 3 + 121 / 100 * (x - 1 / 3)) := by
      nlinarith [mul_nonneg (show 0 ≤ x - 16 / 100 by linarith) (show 0 ≤ 2077 / 10000 - x by linarith)]
    exact ⟨by linarith, fun heq => by linarith⟩

/-- A line near the tangent at `43 / 100`. -/
lemma cost_mid {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : cost x ≤ 3 / 10 * x + 62 / 10000 := by
  have ha := expo_gt
  have ha' := expo_lt
  rcases le_or_gt cut x with h | h
  · have h1 := pow_le_tangent hx (show (0 : ℝ) < 43 / 100 by norm_num)
    have h0 : 0 ≤ 1 - expo + expo * (x / (43 / 100)) := by
      have : 0 ≤ expo * (x / (43 / 100)) := by positivity
      linarith
    have h1' : x ^ expo ≤ 55 / 100 * (1 - expo + expo * (x / (43 / 100))) :=
      h1.trans (mul_le_mul_of_nonneg_right mid_pow_le h0)
    have h2 : cost x ≤ x * (1 - x) * (55 / 100 * (1 - expo + expo * (x / (43 / 100)))) := by
      rw [cost_high h]
      exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hx (by linarith))
    have h3 : ∀ s : ℝ, s = 709 / 1000 ∨ s = 71 / 100 →
        x * (1 - x) * (55 / 100 * (1 - s + s * (x / (43 / 100)))) ≤ 3 / 10 * x + 62 / 10000 := by
      rintro s (rfl | rfl)
      · nlinarith [mul_nonneg hx (sq_nonneg (x - 43 / 100)), sq_nonneg (x - 43 / 100)]
      · nlinarith [mul_nonneg hx (sq_nonneg (x - 43 / 100)), sq_nonneg (x - 43 / 100)]
    have h4 := h3 _ (Or.inl rfl)
    have h5 := h3 _ (Or.inr rfl)
    have h6 : x * (1 - x) * (55 / 100 * (1 - expo + expo * (x / (43 / 100)))) =
        (71 / 100 - expo) * 1000 * (x * (1 - x) * (55 / 100 * (1 - 709 / 1000 + 709 / 1000 * (x / (43 / 100))))) +
        (expo - 709 / 1000) * 1000 * (x * (1 - x) * (55 / 100 * (1 - 71 / 100 + 71 / 100 * (x / (43 / 100))))) := by
      ring
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (71 / 100 - expo) * 1000 by linarith)
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (expo - 709 / 1000) * 1000 by linarith)
    linarith
  · have h1 := cost_low hx h.le
    have h2 := cut_lt
    nlinarith

/-! ### The inequality -/

theorem sum_cost_le {ι : Type*} [Fintype ι] (u : ι → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i = 1) :
    ∑ i, cost (u i) ≤ best ∧ (∑ i, cost (u i) = best →
      ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ #{i | u i ≠ 0} = n ∧ ∀ i, u i = 0 ∨ u i = 1 / n) := by
  classical
  have ha := expo_gt
  have ha' := expo_lt
  have hb := best_ge
  have hle : ∀ i, u i ≤ 1 := fun i => h1 ▸ single_le_sum (fun j _ => h0 j) (mem_univ i)
  set S := univ.filter fun i => 16 / 100 ≤ u i
  set V := ∑ i ∈ S, u i
  set v := ∑ i ∈ Sᶜ, u i
  have hVv : V + v = 1 := by rw [← h1]; exact sum_add_sum_compl S u
  have hv0 : 0 ≤ v := sum_nonneg fun i _ => h0 i
  have hsmall : ∑ i ∈ Sᶜ, cost (u i) ≤ 2338 / 10000 * v := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => cost_small (h0 i) ?_
    have : ¬16 / 100 ≤ u i := by simpa [S] using hi
    linarith
  have hsplit := sum_add_sum_compl S fun i => cost (u i)
  -- from equality to the uniform vectors
  have hfinish : ∀ n : ℕ, (n = 2 ∨ n = 3) → #S = n → v = 0 → (∀ i ∈ S, u i = 1 / n) →
      ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ #{i | u i ≠ 0} = n ∧ ∀ i, u i = 0 ∨ u i = 1 / n := by
    intro n hn hS hv hu
    have hzero : ∀ i ∉ S, u i = 0 := fun i hi =>
      (sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 hv i (mem_compl.2 hi)
    refine ⟨n, hn, ?_, fun i => ?_⟩
    · rw [← hS]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; by_contra hi; exact h (hzero i hi)
      · intro hi
        have := (mem_filter.1 hi).2
        linarith
    · by_cases hi : i ∈ S
      · exact Or.inr (hu i hi)
      · exact Or.inl (hzero i hi)
  rcases (by omega : #S = 0 ∨ #S = 1 ∨ #S = 2 ∨ 3 ≤ #S) with hS | hS | hS | hS
  · -- no large entry
    have hSe : S = ∅ := card_eq_zero.1 hS
    have hV : V = 0 := by simp only [V, hSe, sum_empty]
    have h2 : ∑ i ∈ S, cost (u i) = 0 := by rw [hSe, sum_empty]
    exact ⟨by linarith, fun heq => by linarith⟩
  · -- one large entry
    obtain ⟨i, hi⟩ := card_eq_one.1 hS
    have hV : V = u i := by simp only [V, hi, sum_singleton]
    have h2 : ∑ i ∈ S, cost (u i) ≤ best * (1 / 2 + expo * (u i - 1 / 2)) := by
      rw [hi, sum_singleton]; exact (cost_half (h0 i)).1
    have h3 : 16 / 100 ≤ u i := (mem_filter.1 (hi ▸ mem_singleton_self i : i ∈ S)).2
    have h4 : best * (1 / 2 + expo * (u i - 1 / 2)) + 2338 / 10000 * v < best := by
      have h5 : v = 1 - u i := by linarith
      have h6 : best * (1 / 2 + expo * (u i - 1 / 2)) + 2338 / 10000 * v - best =
          -(best * (1 / 2 - expo / 2)) - (1 - u i) * (best * expo - 2338 / 10000) := by rw [h5]; ring
      have h7 : 3056 / 10000 * (145 / 1000) ≤ best * (1 / 2 - expo / 2) :=
        mul_le_mul hb (by linarith) (by norm_num) best_pos.le
      have h8 : 3056 / 10000 * (709 / 1000) ≤ best * expo := mul_le_mul hb ha.le (by norm_num) best_pos.le
      nlinarith [hle i]
    exact ⟨by linarith, fun heq => by linarith⟩
  · -- two large entries
    rcases le_or_gt v (12 / 100) with hv | hv
    · have h2 : ∑ i ∈ Sᶜ, cost (u i) ≤ 2114 / 10000 * v := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => cost_smaller (h0 i) ?_
        exact (single_le_sum (f := u) (fun j _ => h0 j) hi).trans hv
      have h3 : ∑ i ∈ S, cost (u i) ≤ ∑ i ∈ S, best * (1 / 2 + expo * (u i - 1 / 2)) :=
        sum_le_sum fun i _ => (cost_half (h0 i)).1
      have h4 : ∑ i ∈ S, best * (1 / 2 + expo * (u i - 1 / 2)) = best - best * expo * v := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, hS]
        change best * (2 • (1 / 2 : ℝ) + expo * (V - 2 • (1 / 2 : ℝ))) = _
        rw [show V = 1 - v by linarith]; simp only [nsmul_eq_mul]; push_cast; ring
      have h8 : 3056 / 10000 * (709 / 1000) ≤ best * expo := mul_le_mul hb ha.le (by norm_num) best_pos.le
      have h9 : 2114 / 10000 * v ≤ best * expo * v := mul_le_mul_of_nonneg_right (by linarith) hv0
      refine ⟨by linarith, fun heq => ?_⟩
      have h10 : v = 0 := by nlinarith
      have h11 : ∑ i ∈ S, cost (u i) = ∑ i ∈ S, best * (1 / 2 + expo * (u i - 1 / 2)) := by linarith
      have h12 := (sum_eq_sum_iff_of_le fun i _ => (cost_half (h0 i)).1).1 h11
      exact hfinish 2 (Or.inl rfl) hS h10 fun i hi => by
        rw [(cost_half (h0 i)).2 (h12 i hi)]; norm_num
    · have h2 : ∑ i ∈ S, cost (u i) ≤ ∑ i ∈ S, (3 / 10 * u i + 62 / 10000) :=
        sum_le_sum fun i _ => cost_mid (h0 i) (hle i)
      rw [sum_add_distrib, ← mul_sum, sum_const, hS, nsmul_eq_mul] at h2
      change _ ≤ 3 / 10 * V + _ at h2
      push_cast at h2
      exact ⟨by linarith, fun heq => by linarith⟩
  · -- three or more large entries
    have hSr : (3 : ℝ) ≤ #S := by exact_mod_cast hS
    have hl := fun i (hi : i ∈ S) => cost_third (mem_filter.1 hi).2 (hle i)
    have h3 := sum_le_sum fun i hi => (hl i hi).1
    have h4 : ∑ i ∈ S, best * (1 / 3 + (1 + 2 * expo) / 2 * (u i - 1 / 3)) =
        best * (#S * ((1 - 2 * expo) / 6) + (1 + 2 * expo) / 2 * V) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      change best * (_ + (1 + 2 * expo) / 2 * (V - _)) = _
      ring
    have h5 : best * (#S * ((1 - 2 * expo) / 6) + (1 + 2 * expo) / 2 * V) =
        best - best * ((#S - 3) * ((2 * expo - 1) / 6)) - best * ((1 + 2 * expo) / 2) * v := by
      rw [show V = 1 - v by linarith]; ring
    have h6 : 0 ≤ best * ((#S - 3) * ((2 * expo - 1) / 6)) :=
      mul_nonneg best_pos.le (mul_nonneg (by linarith) (by linarith))
    have h7 : 3056 / 10000 * 1 ≤ best * ((1 + 2 * expo) / 2) :=
      mul_le_mul hb (by linarith) (by norm_num) best_pos.le
    have h8 : 3056 / 10000 * 1 * v ≤ best * ((1 + 2 * expo) / 2) * v := mul_le_mul_of_nonneg_right h7 hv0
    refine ⟨by linarith, fun heq => ?_⟩
    have h10 : v = 0 := by nlinarith
    have h11 : best * ((#S - 3) * ((2 * expo - 1) / 6)) = 0 := by rw [h10] at h5 hsmall; linarith
    have h12 : (#S : ℝ) = 3 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h11).resolve_left best_pos.ne')).resolve_right
        (show (2 * expo - 1) / 6 ≠ 0 from (by linarith : 0 < (2 * expo - 1) / 6).ne')
      linarith
    have h13 : #S = 3 := by exact_mod_cast h12
    have h14 : ∑ i ∈ S, cost (u i) = ∑ i ∈ S, best * (1 / 3 + (1 + 2 * expo) / 2 * (u i - 1 / 3)) := by
      rw [h10] at h5 hsmall; linarith
    have h15 := (sum_eq_sum_iff_of_le fun i hi => (hl i hi).1).1 h14
    exact hfinish 3 (Or.inr rfl) h13 h10 fun i hi => by
      rw [(hl i hi).2 (h15 i hi)]; norm_num

end FrameTransition
