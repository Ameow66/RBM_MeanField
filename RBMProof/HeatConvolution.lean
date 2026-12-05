module

public import RBMProof.FreeTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace RBMProof

theorem heat_positive (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    0 < heat d σ t x := by unfold heat; positivity

theorem heat_size (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    heat d σ t x ≤ (4*Real.pi*σ*t)^(-(d:ℝ)/2) := by
  have h : -(‖x‖^2)/(4*σ*t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr h)

theorem heat_mass (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) : (∫ x, heat d σ t x) = 1 := by
  have hP := (gaussian_heat_law d hσ ht).isProbabilityMeasure_iff.1 inferInstance
  have h := hP.measure_univ
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hm : Measurable (heat d σ t) := by unfold heat; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (heat_positive d hσ ht x).le)
    hm.aestronglyMeasurable,h]
  simp

theorem heat_complete_square (d : ℕ) {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v)
    (w z : Space d) : heat d σ u (w-z)*heat d σ v z =
      heat d σ (u+v) w * heat d σ (u*v/(u+v)) (z-(v/(u+v)) • w) := by
  have huv : 0 < u+v := by positivity
  have hscale : 0 < u*v/(u+v) := by positivity
  unfold heat
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((4*Real.pi*σ*(u+v))^(-(d:ℝ)/2)),
    ← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity),
    ← exp_add,← exp_add]
  congr 1
  · congr 1
    field_simp
  · congr 1
    simp only [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hv huv),real_inner_smul_right,
      real_inner_comm z w]
    field_simp
    ring

theorem heat_convolution (d : ℕ) {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v) (w : Space d) :
    (∫ z, heat d σ u (w-z)*heat d σ v z) = heat d σ (u+v) w := by
  simp_rw [heat_complete_square d hσ hu hv w]
  rw [integral_const_mul,integral_sub_right_eq_self,heat_mass d hσ (by positivity),mul_one]

theorem heat_convolution_law (d : ℕ) {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v)
    (w : Space d) : (∫ z, heat d σ u (w-z) ∂densityLaw (heat d σ v)) = heat d σ (u+v) w := by
  have hm : Measurable (heat d σ v) := by unfold heat; fun_prop
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heat_positive d hσ hv _).le,smul_eq_mul]
  simpa only [mul_comm] using heat_convolution d hσ hu hv w

theorem heat_smooth (d : ℕ) (σ t : ℝ) : ContDiff ℝ ⊤ (heat d σ t) := by
  unfold heat
  have hs : ContDiff ℝ ⊤ (fun x : Space d => ‖x‖^2) := contDiff_norm_sq ℝ
  fun_prop

theorem hasFDerivAt_heat (d : ℕ) (σ t : ℝ) (x : Space d) :
    HasFDerivAt (heat d σ t) ((-(heat d σ t x)/(2*σ*t)) • innerSL ℝ x) x := by
  have h₀ := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const ((4*σ*t)⁻¹)
  have h := h₀.exp.const_mul ((4*Real.pi*σ*t)^(-(d:ℝ)/2))
  convert! h using 1
  ext y
  simp [heat,smul_eq_mul,div_eq_mul_inv]
  ring

private theorem gauss_radius {r a : ℝ} (ha : 0 < a) :
    r*exp (-(r^2)/a) ≤ sqrt a := by
  have hs := sqrt_pos.2 ha
  have h : r/sqrt a ≤ exp (r^2/a) := by
    apply le_trans _ (add_one_le_exp _)
    have he : r^2/a = (r/sqrt a)^2 := by rw [div_pow,sq_sqrt ha.le]
    rw [he]
    nlinarith [sq_nonneg (r/sqrt a-1/2)]
  have h' := (div_le_iff₀ hs).mp h
  rw [neg_div,exp_neg]
  exact (mul_inv_le_iff₀ (exp_pos _)).2 (by simpa only [mul_comm] using h')

theorem heat_derivative_gaussian (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > (0:ℝ), ∀ t > 0, ∀ x : Space d,
      ‖fderiv ℝ (heat d σ t) x‖ ≤ (C/sqrt t)*heat d σ (2*t) x := by
  let k := (2:ℝ)^(-(d:ℝ)/2)
  let C := (sqrt (8*σ)/(2*σ))/k
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hc,?_⟩
  intro t ht x
  let A := (4*Real.pi*σ*t)^(-(d:ℝ)/2)
  let e := exp (-(‖x‖^2)/(8*σ*t))
  have he : 0 < e := exp_pos _
  have hA : 0 < A := by dsimp [A]; positivity
  have h₁ : heat d σ t x = A*(e*e) := by
    dsimp [heat,A,e]
    rw [← exp_add]
    congr 2
    ring
  have h₂ : heat d σ (2*t) x = (k*A)*e := by
    dsimp [heat,k,A,e]
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity)]
    congr 2 <;> ring
  have hrad := gauss_radius (r := ‖x‖) (show 0 < 8*σ*t by positivity)
  change ‖x‖*e ≤ sqrt (8*σ*t) at hrad
  rw [sqrt_mul (by positivity : 0 ≤ 8*σ)] at hrad
  rw [(hasFDerivAt_heat d σ t x).fderiv,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_pos (heat_positive d hσ ht x),abs_of_pos (by positivity : 0 < 2*σ*t),h₁,h₂]
  calc
    _ = ((A*e)/(2*σ*t))*(‖x‖*e) := by ring
    _ ≤ ((A*e)/(2*σ*t))*(sqrt (8*σ)*sqrt t) :=
      mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = _ := by
      dsimp only [C]
      field_simp [hk.ne',(sqrt_pos.2 ht).ne']
      nlinarith [sq_sqrt ht.le]

theorem heat_derivative_convolution (d : ℕ) {σ u v : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hv : 0 < v)
    (w a : Space d) : (∫ z, fderiv ℝ (heat d σ u) (w-z) a ∂densityLaw (heat d σ v)) =
      fderiv ℝ (heat d σ (u+v)) w a := by
  let μ := densityLaw (heat d σ v)
  let _ : IsProbabilityMeasure μ := (gaussian_heat_law d hσ hv).isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨C,hC,hgrad⟩ := heat_derivative_gaussian d hσ
  let B := C/sqrt u*(4*Real.pi*σ*(2*u))^(-(d:ℝ)/2)
  have hb (z : Space d) : ‖fderiv ℝ (heat d σ u) z‖ ≤ B :=
    (hgrad u hu z).trans (mul_le_mul_of_nonneg_left (heat_size d hσ (by positivity) z) (by positivity))
  have hcont := (heat_smooth d σ u).continuous
  have hder := (heat_smooth d σ u).continuous_fderiv (by simp)
  have hi : Integrable (fun z => heat d σ u (w-z)) μ := (integrable_const
    ((4*Real.pi*σ*u)^(-(d:ℝ)/2))).mono' (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs,abs_of_pos (heat_positive d hσ hu _)] using heat_size d hσ hu (w-z))
  have hd (x z : Space d) : HasFDerivAt (fun x => heat d σ u (x-z)) (fderiv ℝ (heat d σ u) (x-z)) x := by
    simpa [Function.comp_def] using (((heat_smooth d σ u).differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ) (x₀ := w)
    (F := fun x z => heat d σ u (x-z)) (F' := fun x z => fderiv ℝ (heat d σ u) (x-z)) (bound := fun _ => B)
    Filter.univ_mem (Filter.Eventually.of_forall (fun _ => (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    hi (hder.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z x _ => hb (x-z)) (integrable_const _) (ae_of_all _ fun z x _ => hd x z)
  have hi' : Integrable (fun z => fderiv ℝ (heat d σ u) (w-z)) μ := (integrable_const B).mono'
    (hder.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun z => hb _)
  change (∫ z, fderiv ℝ (heat d σ u) (w-z) a ∂μ) = _
  rw [← ContinuousLinearMap.integral_apply hi',← hh.fderiv]
  change fderiv ℝ (fun x => ∫ z, heat d σ u (x-z) ∂densityLaw (heat d σ v)) w a = _
  simp_rw [heat_convolution_law d hσ hu hv]

end RBMProof
