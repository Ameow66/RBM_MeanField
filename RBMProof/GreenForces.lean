module

public import RBMProof.Radial
public import Mathlib.Probability.Distributions.Gamma

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
namespace RBMProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem gaussian_radial_increment (a r s : ℝ) (ha : 0 ≤ a)
    (hr : 0 < r) (hrs : r ≤ s) :
    |Real.exp (-(a*r^2)) - Real.exp (-(a*s^2))| * r ≤ 3*(s-r) := by
  have hsq : r^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (by linarith : 0 ≤ s+r)]
  have horder := mul_le_mul_of_nonneg_left hsq ha
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have hcap : Real.exp (-(a*r^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (sq_nonneg r)))
  by_cases h : s ≤ 2*r
  · have hfactor : Real.exp (-(a*s^2)) =
        Real.exp (-(a*r^2)) * Real.exp (-(a*(s^2-r^2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfactor]
    have hdiff := Real.one_sub_le_exp_neg (a*(s^2-r^2))
    have h₁ := mul_le_mul_of_nonneg_left (show 1-Real.exp (-(a*(s^2-r^2))) ≤ a*(s^2-r^2) by linarith)
      (Real.exp_pos (-(a*r^2))).le
    have h₂ : Real.exp (-(a*r^2)) * (a*r^2) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (a*r^2)]
    have h₃ := mul_le_mul_of_nonneg_left (show s+r ≤ 3*r by linarith) (sub_nonneg.mpr hrs)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (Real.exp_pos (-(a*r^2))).le ha)
    have h₅ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 3*(s-r) by linarith)
    have he := mul_le_mul_of_nonneg_right h₄ hr.le
    have hf := mul_le_mul_of_nonneg_right h₁ hr.le
    linarith only [hf, he, h₅]
  · have h₁ := (Real.exp_pos (-(a*s^2))).le
    have h₂ := mul_le_mul_of_nonneg_right (show Real.exp (-(a*r^2))-Real.exp (-(a*s^2)) ≤ 1 by linarith) hr.le
    linarith

def attenuation (r u : ℝ) : ℝ :=
  Real.exp (-((4 * max u 0)⁻¹ * r^2))

private theorem attenuation_bounds (r u : ℝ) :
    0 ≤ attenuation r u ∧ attenuation r u ≤ 1 := by
  unfold attenuation
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

private theorem attenuation_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (attenuation r) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
  · unfold attenuation
    fun_prop
  · exact ae_of_all _ fun u => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (attenuation_bounds r u).1]
        using (attenuation_bounds r u).2

def screenedProfile (n : ℕ) (r : ℝ) : ℝ :=
  ∫ u, attenuation r u ∂gammaMeasure (((n : ℝ) + 1)/2) 1

def screenedForce (n : ℕ) : E → E := radialForce n (screenedProfile n)

theorem screenedForce_critical (n : ℕ) : CriticalBounds n (screenedForce (E := E) n) := by
  let μ := gammaMeasure (((n : ℝ) + 1)/2) 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  apply radial_critical n (screenedProfile n) (L := 3) (by norm_num)
  · intro r hr
    change |∫ u, attenuation r u ∂μ| ≤ 1
    rw [abs_of_nonneg (integral_nonneg (fun u => (attenuation_bounds r u).1))]
    simpa using integral_mono (attenuation_integrable μ r) (integrable_const (μ := μ) (1 : ℝ))
      (fun u => (attenuation_bounds r u).2)
  · intro r s hr hrs
    change |(∫ u, attenuation r u ∂μ) - ∫ u, attenuation s u ∂μ| * r ≤ _
    rw [← integral_sub (attenuation_integrable μ r) (attenuation_integrable μ s)]
    have hab := abs_integral_le_integral_abs (μ := μ) (f := fun u => attenuation r u - attenuation s u)
    apply (mul_le_mul_of_nonneg_right hab hr.le).trans
    rw [← integral_mul_const]
    have hi := ((attenuation_integrable μ r).sub (attenuation_integrable μ s)).abs.mul_const r
    simpa using integral_mono hi (integrable_const (μ := μ) (3*(s-r)))
      (fun u => gaussian_radial_increment (4 * max u 0)⁻¹ r s (by positivity) hr hrs)

theorem critical_const_smul {n : ℕ} {K : E → E} (h : CriticalBounds n K) (c : ℝ) :
    CriticalBounds n (fun x => c • K x) := by
  obtain ⟨C,hC,h₁,h₂⟩ := h
  refine ⟨|c| * C + 1, by positivity, ?_, ?_⟩
  · intro x hx
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left (h₁ x hx) (abs_nonneg c)]
  · intro x y hx hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (h₂ x y hx hy) (abs_nonneg c)
    nlinarith [norm_nonneg (x-y)]

end RBMProof
