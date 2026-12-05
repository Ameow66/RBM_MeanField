module

public import RBMProof.Drift
public import RBMProof.SplitForce
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
namespace RBMProof

def cappedPower {d : ℕ} (a : ℝ) (k : ℕ) (z : Space d) : ℝ := ((a+‖z‖)^k)⁻¹

private theorem polar_ball (n : ℕ) (f : ℝ → ℝ) :
    ∫ z in ball (0 : Space (n+1)) 1, f ‖z‖ =
      ((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1))*∫ r in Ioo (0:ℝ) 1, r^n*f r := by
  let g := (Iio (1:ℝ)).indicator f
  have hg (z : Space (n+1)) : g ‖z‖ = (ball 0 1).indicator (fun z : Space (n+1) => f ‖z‖) z := by
    simp [g, Set.indicator]
  have h := integral_fun_norm_addHaar (volume : Measure (Space (n+1))) g
  simp_rw [hg,integral_indicator measurableSet_ball] at h
  have hr : (∫ r in Ioi (0:ℝ), r^n*g r) = ∫ r in Ioo (0:ℝ) 1, r^n*f r := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Iio 1).indicator (fun r : ℝ => r^n*f r) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _
        by_cases hh : r < 1 <;> simp [g, Set.indicator, hh]
      _ = _ := by rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, Ioi_inter_Iio]
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, hr,
    Nat.cast_add, Nat.cast_one, mul_assoc] using h

private theorem capped_ball (n q : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ z in ball (0 : Space (n+1)) 1, cappedPower a (n+q) z ≤
      ((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)) * ∫ r in a..a+1, (r^q)⁻¹ := by
  unfold cappedPower
  rw [polar_ball n (fun r => ((a+r)^(n+q))⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hac : ∀ r ∈ Icc (0:ℝ) 1, a+r ≠ 0 := fun r hr => (add_pos_of_pos_of_nonneg ha hr.1).ne'
  have h₁ : ContinuousOn (fun r : ℝ => r^n*((a+r)^(n+q))⁻¹) (Icc 0 1) :=
    (continuous_id.pow n).continuousOn.mul (((continuous_const.add continuous_id).pow _).continuousOn.inv₀
      fun r hr => pow_ne_zero _ (hac r hr))
  have h₂ : ContinuousOn (fun r : ℝ => ((a+r)^q)⁻¹) (Icc 0 1) :=
    ((continuous_const.add continuous_id).pow _).continuousOn.inv₀ fun r hr => pow_ne_zero _ (hac r hr)
  calc
    _ ≤ ∫ r in Ioo (0:ℝ) 1, ((a+r)^q)⁻¹ := by
      apply setIntegral_mono_on (h₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (h₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      intro r hr
      have hr0 : 0 < r := hr.1
      have hp := pow_le_pow_left₀ hr.1.le (le_add_of_nonneg_left ha.le : r ≤ a+r) n
      rw [pow_add, mul_inv]
      calc
        _ ≤ (a+r)^n*(((a+r)^n)⁻¹*((a+r)^q)⁻¹) := by gcongr
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (f := fun r : ℝ => (r^q)⁻¹)]
      simp

private theorem capped_density (n q : ℕ) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {u : Space (n+1) → ℝ} (hu : BoundedDensity u M) (x : Space (n+1)) :
    (∫ y, u y*cappedPower a (n+q) (x-y)) ≤ 1+
      (M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*∫ r in a..a+1, (r^q)⁻¹ := by
  have hcont : Continuous (cappedPower (d := n+1) a (n+q)) := by
    unfold cappedPower
    exact ((continuous_const.add continuous_norm).pow _).inv₀
      (fun z => pow_ne_zero _ (add_pos_of_pos_of_nonneg ha (norm_nonneg z)).ne')
  have htest := hu.test_bound hcont.measurable (fun z => by dsimp [cappedPower]; positivity)
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space (n+1)) 1) |>.mono_set ball_subset_closedBall)
    (fun z hz => by
      unfold cappedPower
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ a+‖z‖))) x
  refine htest.2.trans ?_
  rw [mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (capped_ball n q ha) hM)

theorem BoundedDensity.slope_mean {n : ℕ} {a M : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hM : 0 ≤ M)
    {u : Space (n+1) → ℝ} (hu : BoundedDensity u M) (x : Space (n+1)) :
    (∫ y, u y*cappedPower a (n+1) (x-y)) ≤ 1+
      (M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*(log 2-log a) := by
  have h := capped_density n 1 ha hM hu x
  simp only [pow_one] at h
  rw [integral_inv_of_pos ha (show 0 < a+1 by positivity),
    log_div (show a+1 ≠ 0 by positivity) ha.ne'] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact sub_le_sub_right (log_le_log (by positivity) (by linarith : a+1 ≤ 2)) _

private theorem supercritical_radial (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ r in a..a+1, (r^(k+2))⁻¹) ≤ (a^(k+1))⁻¹ := by
  have hz : (0:ℝ) ∉ uIcc a (a+1) := by rw [uIcc_of_le (by linarith)]; exact fun h => (not_le_of_gt ha) h.1
  have h := integral_zpow (a := a) (b := a+1) (n := -((k+2 : ℕ) : ℤ)) (Or.inr ⟨by omega,hz⟩)
  rw [show -((k+2 : ℕ) : ℤ)+1 = -((k+1 : ℕ) : ℤ) by omega] at h
  simp only [zpow_neg, zpow_natCast] at h
  rw [h]
  push_cast
  have hb : 0 ≤ ((a+1)^(k+1))⁻¹ := by positivity
  have hc : 0 ≤ (a^(k+1))⁻¹ := by positivity
  apply (div_le_iff_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k])).2
  nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) k)]

theorem BoundedDensity.power_moment {n k : ℕ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {u : Space (n+1) → ℝ} (hu : BoundedDensity u M) (x : Space (n+1)) :
    (∫ y, u y*cappedPower a (n+(k+2)) (x-y)) ≤ 1+
      (M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*(a^(k+1))⁻¹ :=
  (capped_density n (k+2) ha hM hu x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (supercritical_radial k ha) (by positivity)))

def forceSecondScale (n : ℕ) (η : ℝ) : ℝ :=
  if n = 1 then log 2-log η else (η^(n-1))⁻¹

theorem BoundedDensity.force_square_power {n : ℕ} (hn : 1 ≤ n) {a M : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hM : 0 ≤ M) {u : Space (n+1) → ℝ} (hu : BoundedDensity u M) (x : Space (n+1)) :
    (∫ y, u y*cappedPower a (2*n) (x-y)) ≤ 1+
      (M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*forceSecondScale n a := by
  by_cases hn' : n = 1
  · subst n
    simpa [forceSecondScale] using hu.slope_mean ha ha' hM x
  · have hh := hu.power_moment (k := n-2) ha hM x
    rwa [show n+(n-2+2) = 2*n by omega, show n-2+1 = n-1 by omega,
      ← show forceSecondScale n a = (a^(n-1))⁻¹ by simp [forceSecondScale,hn']] at hh

private theorem integrable_shifted_power {d : ℕ} {u : Space d → ℝ} {M a : ℝ}
    (ha : 0 < a) (hu : BoundedDensity u M) (x : Space d) (k : ℕ) :
    Integrable (fun y => u y*cappedPower a k (x-y)) := by
  apply (hu.integrable.mul_const ((a^k)⁻¹)).mono'
    (hu.measurable.mul (by unfold cappedPower; fun_prop)).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  change ‖u y*cappedPower a k (x-y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu.nonneg _) (by unfold cappedPower; positivity))]
  apply mul_le_mul_of_nonneg_left _ (hu.nonneg _)
  exact inv_anti₀ (pow_pos ha k) (pow_le_pow_left₀ ha.le (le_add_of_nonneg_right (norm_nonneg _)) _)

theorem CriticalBounds.force_second_moment {n : ℕ} (hn : 1 ≤ n) {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) :
    ∃ C ≥ (0:ℝ), ∀ η > 0, η ≤ 1 → ∀ {M : ℝ}, 0 ≤ M →
    ∀ {u : Space (n+1) → ℝ}, BoundedDensity u M → ∀ x : Space (n+1),
    ∀ θ : Space (n+1) → ℝ, Measurable θ → (∀ z, ‖θ z‖ ≤ 1) →
      Integrable (fun y => u y*‖χ.nearForce K η θ (x-y)‖^2) ∧
      (∫ y, u y*‖χ.nearForce K η θ (x-y)‖^2) ≤
      C*(1+(M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*forceSecondScale n η) := by
  obtain ⟨C,hC,hbound⟩ := hK.mollified_envelopes χ (c := 0) le_rfl
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro η hη hη' M hM u hu x θ hmθ hθ
  have hpt (z : Space (n+1)) : ‖χ.nearForce K η θ z‖^2 ≤ C^2*cappedPower η (2*n) z := by
    have hh := (hbound η hη z z z (by simp) (by simp)).1
    have hp : 0 < (η+‖z‖)^n := pow_pos (add_pos_of_pos_of_nonneg hη (norm_nonneg _)) n
    have hraw := (le_div_iff₀ hp).2 hh
    have hs : ‖χ.nearForce K η θ z‖ ≤ ‖χ.force K η z‖ := by
      rw [Mollifier.nearForce,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ _)
    have he := pow_le_pow_left₀ (norm_nonneg _) (hs.trans hraw) 2
    rwa [div_pow, ← pow_mul, mul_comm n 2, div_eq_mul_inv] at he
  have hdom (y : Space (n+1)) : u y*‖χ.nearForce K η θ (x-y)‖^2 ≤ C^2*(u y*cappedPower η (2*n) (x-y)) := by
    simpa only [mul_left_comm (u y) (C^2)] using mul_le_mul_of_nonneg_left (hpt (x-y)) (hu.nonneg y)
  have hI := (integrable_shifted_power hη hu x (2*n)).const_mul (C^2)
  have hmF : Measurable (χ.nearForce K η θ) := hmθ.smul (χ.measurable_force hK.measurable _)
  have hi : Integrable (fun y => u y*‖χ.nearForce K η θ (x-y)‖^2) :=
    hI.mono' (hu.measurable.mul ((hmF.comp (measurable_const.sub measurable_id)).norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu.nonneg _) (sq_nonneg _))] using hdom y)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y, C^2*(u y*cappedPower η (2*n) (x-y)) := integral_mono hi hI hdom
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hu.force_square_power hn hη hη' hM x) (sq_nonneg _)

theorem BoundedDensity.slope_square {n : ℕ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {u : Space (n+1) → ℝ} (hu : BoundedDensity u M) (x : Space (n+1)) :
    (∫ y, u y*(cappedPower a (n+1) (x-y))^2) ≤ 1+
      (M*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)))*(a^(n+1))⁻¹ := by
  simpa only [cappedPower,inv_pow, ← pow_mul, show (n+1)*2 = n+(n+2) by omega]
    using hu.power_moment (k := n) ha hM x

end RBMProof
