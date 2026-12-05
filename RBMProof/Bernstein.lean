module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace RBMProof

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem bounded_exp_integrable {Y : Ω → ℝ} (hm : AEMeasurable Y P)
    {B : ℝ} (hb : ∀ᵐ w ∂P, |Y w| ≤ B) (t : ℝ) :
    Integrable (fun w => Real.exp (t*Y w)) P := by
  apply (integrable_const (Real.exp (|t| * B))).mono'
    ((Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hm)).aestronglyMeasurable)
  filter_upwards [hb] with w hw
  change ‖Real.exp (t*Y w)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul t _).le.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg t)))

private theorem centered_mgf {Y : Ω → ℝ} (hm : AEMeasurable Y P)
    (hc : ∫ w, Y w ∂P = 0) {B v t : ℝ} (hb : ∀ᵐ w ∂P, |Y w| ≤ B)
    (hv : ∫ w, (Y w)^2 ∂P ≤ v) (ht : |t| * B ≤ 1) :
    ∫ w, Real.exp (t*Y w) ∂P ≤ Real.exp (t^2*v) := by
  have hY : Integrable Y P := (integrable_const B).mono' hm.aestronglyMeasurable hb
  have hY2 : Integrable (fun w => (Y w)^2) P := by
    apply (integrable_const (B^2)).mono' ((hm.pow_const 2).aestronglyMeasurable)
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  calc
    _ ≤ ∫ w, (1+t*Y w) + t^2*(Y w)^2 ∂P := by
      apply integral_mono_ae (bounded_exp_integrable hm hb t)
        (((integrable_const 1).add (hY.const_mul t)).add (hY2.const_mul _))
      filter_upwards [hb] with w hw
      have ha : |t*Y w| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ht
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ha)
      change Real.exp (t*Y w) ≤ (1+t*Y w)+t^2*(Y w)^2
      nlinarith
    _ = 1+t^2*(∫ w, (Y w)^2 ∂P) := by
      rw [integral_add (f := fun w => 1+t*Y w) (g := fun w => t^2*(Y w)^2)
        ((integrable_const 1).add (hY.const_mul t)) (hY2.const_mul _),
        integral_add (integrable_const _) (hY.const_mul t), integral_const_mul, integral_const_mul, hc]
      simp
    _ ≤ 1+t^2*v := by gcongr
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^2*v)]

private theorem sum_exp_integrable [Fintype ι] {Y : ι → Ω → ℝ} (hm : ∀ j, AEMeasurable (Y j) P)
    {B : ℝ} (hb : ∀ j, ∀ᵐ w ∂P, |Y j w| ≤ B) (t : ℝ) :
    Integrable (fun w => Real.exp (t*(∑ j, Y j w))) P := by
  apply bounded_exp_integrable (Finset.aemeasurable_fun_sum _ fun j _ => hm j)
    (B := ∑ _j : ι, B) _ t
  filter_upwards [ae_all_iff.2 hb] with w hw
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hw j)

theorem independent_sum_mgf [Fintype ι] {Y : ι → Ω → ℝ} (hi : iIndepFun Y P)
    (hm : ∀ j, AEMeasurable (Y j) P) (hc : ∀ j, ∫ w, Y j w ∂P = 0)
    {B t : ℝ} (hb : ∀ j, ∀ᵐ w ∂P, |Y j w| ≤ B) (v : ι → ℝ)
    (hv : ∀ j, ∫ w, (Y j w)^2 ∂P ≤ v j) (ht : |t| * B ≤ 1) :
    mgf (fun w => ∑ j, Y j w) P t ≤ Real.exp (t^2*(∑ j, v j)) := by
  simp only [mgf, Finset.mul_sum, Real.exp_sum]
  rw [hi.integral_fun_prod_comp (f := fun _ z => Real.exp (t*z)) hm (fun _ => by fun_prop)]
  exact Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun w => (Real.exp_pos _).le)
    (fun j _ => centered_mgf (hm j) (hc j) (hb j) (hv j) ht)

theorem bernstein_independent [Fintype ι] {Y : ι → Ω → ℝ} (hi : iIndepFun Y P)
    (hm : ∀ j, AEMeasurable (Y j) P) (hc : ∀ j, ∫ w, Y j w ∂P = 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ j, ∀ᵐ w ∂P, |Y j w| ≤ B)
    (v : ι → ℝ) (hv : ∀ j, ∫ w, (Y j w)^2 ∂P ≤ v j)
    {V x : ℝ} (hV : 0 < V) (hs : ∑ j, v j ≤ V) (hx : 0 < x) :
    P.real {w | 2*Real.sqrt (V*x)+B*x ≤ |∑ j, Y j w|} ≤ 2*Real.exp (-x) := by
  let t := (Real.sqrt V/Real.sqrt x+B)⁻¹
  have hq := Real.sqrt_pos.2 hV
  have hr := Real.sqrt_pos.2 hx
  have ht : 0 < t := by dsimp [t]; positivity
  have htB : t*B ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_one (add_pos (div_pos hq hr) hB)).2
    linarith [div_pos hq hr]
  have htId : t*(Real.sqrt V/Real.sqrt x+B) = 1 := inv_mul_cancel₀ (by positivity)
  have htq : t*Real.sqrt V ≤ Real.sqrt x := by
    have h := calc t*(Real.sqrt V/Real.sqrt x) ≤ t*(Real.sqrt V/Real.sqrt x+B) := by gcongr; linarith
                   _ = 1 := htId
    rw [← mul_div_assoc, div_le_one hr] at h
    exact h
  let y := 2*Real.sqrt (V*x)+B*x
  have hex : -t*y+t^2*V ≤ -x := by
    have hbal : t*(Real.sqrt V*Real.sqrt x+B*x) = x := by
      calc
        _ = (t*(Real.sqrt V/Real.sqrt x+B))*x := by
          field_simp
          nlinarith [Real.sq_sqrt hx.le]
        _ = _ := by rw [htId, one_mul]
    dsimp [y]
    rw [Real.sqrt_mul hV.le]
    have hh := mul_le_mul_of_nonneg_left htq (mul_nonneg ht.le hq.le)
    nlinarith [Real.sq_sqrt hV.le]
  let S (w : Ω) := ∑ j, Y j w
  have hmg (z : ℝ) (hz : |z| * B ≤ 1) : mgf S P z ≤ Real.exp (z^2*V) :=
    (independent_sum_mgf hi hm hc hb v hv hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (sq_nonneg z)))
  have hupper : P.real {w | y ≤ S w} ≤ Real.exp (-x) := calc
    _ ≤ _ := measure_ge_le_exp_mul_mgf y ht.le (sum_exp_integrable hm hb t)
    _ ≤ Real.exp (-t*y)*Real.exp (t^2*V) := by
      gcongr; exact hmg t (by rwa [abs_of_pos ht])
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hex
  have hlower : P.real {w | S w ≤ -y} ≤ Real.exp (-x) := calc
    _ ≤ _ := measure_le_le_exp_mul_mgf (-y) (neg_nonpos.mpr ht.le) (sum_exp_integrable hm hb (-t))
    _ ≤ Real.exp (-(-t)*(-y))*Real.exp ((-t)^2*V) := by
      gcongr; exact hmg (-t) (by rwa [abs_neg, abs_of_pos ht])
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; convert hex using 1; ring
  change P.real {w | y ≤ |S w|} ≤ _
  calc
    _ ≤ P.real ({w | y ≤ S w} ∪ {w | S w ≤ -y}) := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro w hw
      change y ≤ |S w| at hw
      rcases le_abs.mp hw with hh | hh
      · exact Or.inl hh
      · exact Or.inr (show S w ≤ -y by linarith)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end RBMProof
