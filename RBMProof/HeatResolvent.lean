module

public import RBMProof.GreenForces
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace RBMProof

private theorem inverse_substitution (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi 0, (b/t^2) * f (b/t)) = ∫ u in Ioi 0, f u := by
  have h := integral_comp_rpow_Ioi (fun v : ℝ => b * f (b*v))
    (p := (-1 : ℝ)) (by norm_num)
  have h₂ := integral_comp_mul_left_Ioi' f 0 hb
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h₂
  rw [← h₂, ← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  norm_num [show (-1:ℝ)-1 = -2 by norm_num, Real.rpow_neg (le_of_lt ht),
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

def heatMultiplier (a b m : ℝ) : ℝ :=
  ∫ t in Ioi 0, (b/t^2) * ((1 / Gamma a) * (b/t)^(a-1) *
    exp (-(b/t)) * exp (-(m*t)))

theorem heatMultiplier_time_form (a b m : ℝ) (hb : 0 < b) :
    heatMultiplier a b m = (b^a / Gamma a) * ∫ t in Ioi 0,
      t^(-(a+1)) * exp (-(b/t)) * exp (-(m*t)) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [Real.rpow_sub_one (div_pos hb ht').ne', Real.div_rpow hb.le ht'.le,
    Real.rpow_neg ht'.le, Real.rpow_add_one ht'.ne']
  field_simp

theorem heatMultiplier_eq_gamma (a b m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    heatMultiplier a b m =
      ∫ u, exp (-(m*(b/u))) ∂gammaMeasure a 1 := by
  let f := fun u : ℝ => (1 / Gamma a) * u^(a-1) * exp (-u) * exp (-(m*(b/u)))
  calc
    heatMultiplier a b m = ∫ t in Ioi 0, (b/t^2) * f (b/t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp [f, hb.ne']
    _ = ∫ u in Ioi 0, f u := inverse_substitution f hb
    _ = ∫ u, exp (-(m*(b/u))) ∂gammaMeasure a 1 := by
      unfold gammaMeasure
      have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      let g := fun u : ℝ => (gammaPDF a 1 u).toReal • exp (-(m*(b/u)))
      change _ = ∫ u, g u
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)
        (f := g) (fun u hu => by simp [g, gammaPDF_of_neg (lt_of_not_ge hu)]),
        integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have h := gammaPDFReal_nonneg ha zero_lt_one u
      change f u = (ENNReal.ofReal (gammaPDFReal a 1 u)).toReal * _
      rw [ENNReal.toReal_ofReal h]
      simp [f, gammaPDFReal, (mem_Ioi.mp hu).le]

theorem heatMultiplier_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    heatMultiplier a b 0 = 1 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  simp [heatMultiplier_eq_gamma a b 0 ha hb]

theorem heatMultiplier_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    heatMultiplier (((n : ℝ)+1)/2) (r^2/4) 1 = screenedProfile n r := by
  rw [heatMultiplier_eq_gamma _ _ _ (by positivity) (by positivity)]
  unfold screenedProfile
  apply integral_congr_ae
  have hsupport : ∀ᵐ u ∂gammaMeasure (((n : ℝ)+1)/2) 1, 0 ≤ u := by
    have hm : Measurable (gammaPDF (((n : ℝ)+1)/2) 1) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [gammaMeasure, ae_withDensity_iff hm]
    exact ae_of_all _ fun u hu => le_of_not_gt fun h => hu (gammaPDF_of_neg h)
  filter_upwards [hsupport] with u hu
  change exp (-(1*(r^2/4/u))) = exp (-((4*max u 0)⁻¹ * r^2))
  rw [max_eq_left hu, one_mul, div_div, div_eq_inv_mul]

def heatForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (m : ℝ) : E → E :=
  radialForce n (fun r => heatMultiplier (((n : ℝ)+1)/2) (r^2/4) m)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem heatForce_zero (n : ℕ) : heatForce (E := E) n 0 = newtonForce n := by
  funext x
  by_cases hx : x = 0
  · simp [hx, heatForce, newtonForce, radialForce]
  · have hr := norm_pos_iff.mpr hx
    simp [heatForce, newtonForce, radialForce, heatMultiplier_zero (((n:ℝ)+1)/2) _ (by positivity)
      (show 0 < ‖x‖^2/4 by positivity)]

theorem heatForce_one (n : ℕ) : heatForce (E := E) n 1 = screenedForce n := by
  funext x
  by_cases hx : x = 0
  · simp [hx, heatForce, screenedForce, radialForce]
  · simp [heatForce, screenedForce, radialForce, heatMultiplier_one n (norm_pos_iff.mpr hx)]

theorem heatForces_critical (n : ℕ) (c : ℝ) :
    CriticalBounds n (fun x : E => c • heatForce n 0 x) ∧
    CriticalBounds n (fun x : E => c • heatForce n 1 x) := by
  rw [heatForce_zero, heatForce_one]
  exact ⟨critical_const_smul (newtonForce_critical n) c,
    critical_const_smul (screenedForce_critical n) c⟩

def integratedHeatGradient (n : ℕ) (m : ℝ) (x : E) : E :=
  let a := ((n : ℝ)+1)/2
  (-(2*(4*Real.pi)^a)⁻¹ * ∫ t in Ioi 0,
    t^(-(a+1)) * exp (-(‖x‖^2/4/t)) * exp (-(m*t))) • x

theorem integratedHeatGradient_eq (n : ℕ) (m : ℝ) (x : E) :
    integratedHeatGradient n m x =
      (-(Gamma (((n : ℝ)+1)/2)) / (2*Real.pi^(((n : ℝ)+1)/2))) • heatForce n m x := by
  by_cases hx : x = 0
  · simp [hx, integratedHeatGradient, heatForce, radialForce]
  let a := ((n : ℝ)+1)/2
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrpow : (‖x‖^2/4)^a = ‖x‖^(n+1)/(4:ℝ)^a := by
    rw [Real.div_rpow (by positivity) (by norm_num)]
    congr 1
    calc
      (‖x‖^2)^a = ‖x‖^((2:ℝ)*a) := by
        rw [Real.rpow_mul hr.le]; norm_num
      _ = ‖x‖^((n+1 : ℕ) : ℝ) := by congr 1; dsimp [a]; push_cast; ring
      _ = _ := Real.rpow_natCast _ _
  change _ = (-(Gamma a)/(2*Real.pi^a)) •
    ((heatMultiplier a (‖x‖^2/4) m / ‖x‖^(n+1)) • x)
  rw [heatMultiplier_time_form _ _ _ (by positivity), hrpow, smul_smul]
  unfold integratedHeatGradient
  change (-(2*(4*Real.pi)^a)⁻¹ * _) • x = _ • x
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) Real.pi_pos.le]
  congr 1
  have hg := (Gamma_pos_of_pos (show 0 < a by dsimp [a]; positivity)).ne'
  field_simp
  simp [a, add_div, mul_comm]

theorem integratedGreenForces_critical (n : ℕ) (κ : ℝ) :
    CriticalBounds n (fun x : E => κ • integratedHeatGradient n 0 x) ∧
    CriticalBounds n (fun x : E => κ • integratedHeatGradient n 1 x) := by
  simp_rw [integratedHeatGradient_eq, smul_smul]
  exact heatForces_critical n _

end RBMProof
