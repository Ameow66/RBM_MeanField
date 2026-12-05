module

public import RBMProof.System
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace RBMProof

theorem CriticalBounds.measurable {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) : Measurable K := by
  obtain ⟨C, _, _, hdiff⟩ := hK
  apply ContinuousOn.measurable_of_countable_compl (s := ({0} : Set (Space (n+1)))ᶜ) _ (by simp)
  intro x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_locally_lipschitz (r := ‖x‖/2) (by positivity) (C/(‖x‖/2)^(n+1))
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  rw [dist_eq_norm]
  have hrad : ‖x‖/2 ≤ ‖y‖ := by linarith [norm_sub_norm_le y x, norm_sub_norm_le x y, norm_sub_rev x y]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖/2)
    (le_min hrad (by linarith : ‖x‖/2 ≤ ‖x‖)) (n+1)
  have h := (mul_le_mul_of_nonneg_left hpow (norm_nonneg (K y-K x))).trans
    (hdiff y x (by linarith) hr)
  calc
    _ ≤ (C * ‖y-x‖) / (‖x‖/2)^(n+1) := (le_div_iff₀ (by positivity)).2 h
    _ = _ := by ring

private theorem inversePower_ball (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let g := fun x : Space (n+1) => (‖x‖^n)⁻¹
    IntegrableOn g (ball 0 r) ∧
      ∫ x in ball 0 r, g x = (n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)*r := by
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := finrank_euclideanSpace_fin
  constructor
  · apply (integrableOn_fun_norm_addHaar volume (f := fun u : ℝ => (u^n)⁻¹)).2
    apply (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne).congr_fun _ measurableSet_Ioo
    intro u hu
    simp [hdim, smul_eq_mul, (pow_pos hu.1 n).ne']
  · let f := fun u : ℝ => if u < r then (u^n)⁻¹ else 0
    have hrad := integral_fun_norm_addHaar (volume : Measure (Space (n+1))) f
    have hleft : (∫ x : Space (n+1), f ‖x‖) = ∫ x in ball (0 : Space (n+1)) r, (‖x‖^n)⁻¹ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [f, Set.indicator]
    have hright : (∫ u in Ioi (0 : ℝ), u^(n+1-1) • f u) = r := by
      calc
        _ = ∫ u in Ioi (0 : ℝ), (Iio r).indicator (fun _ => (1:ℝ)) u := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u (hu : 0 < u)
          by_cases h : u < r <;> simp [f, Set.indicator, h, (pow_pos hu n).ne', smul_eq_mul]
        _ = r := by
          rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            inter_comm, Ioi_inter_Iio, setIntegral_const, Real.volume_real_Ioo_of_le hr.le]
          simp
    rw [hleft, hdim, hright] at hrad
    simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using hrad

theorem CriticalBounds.ball_mass {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, IntegrableOn K (ball 0 r) ∧
      (∫ x in ball 0 r, ‖K x‖) ≤ B*r := by
  have hm := hK.measurable
  obtain ⟨C,hC,hsize,_⟩ := hK
  refine ⟨C*((n+1 : ℝ)*volume.real (ball (0 : Space (n+1)) 1)), by positivity, ?_⟩
  intro r hr
  obtain ⟨hint, hval⟩ := inversePower_ball n hr
  have hdom : ∀ᵐ x ∂volume.restrict (ball (0 : Space (n+1)) r), ‖K x‖ ≤ C*(‖x‖^n)⁻¹ := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space (n+1)))] with x hx
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) n)).2 (hsize x (norm_pos_iff.mpr hx))
  have hnorm := hint.const_mul C
  have hki : IntegrableOn K (ball 0 r) :=
    hnorm.mono' hm.aestronglyMeasurable.restrict hdom
  refine ⟨hki, ?_⟩
  calc
    _ ≤ ∫ x in ball (0 : Space (n+1)) r, C*(‖x‖^n)⁻¹ := integral_mono_ae hki.norm hnorm hdom
    _ = _ := by rw [integral_const_mul, hval]; ring

theorem Mollifier.measurable_force {d : ℕ} (χ : Mollifier d) {K : Space d → Space d}
    (hK : Measurable K) (η : ℝ) : Measurable (χ.force K η) := by
  have h : Measurable (fun z : Space d × Space d => χ.weight z.2 • K (z.1-η • z.2)) :=
    (χ.smooth.continuous.measurable.comp measurable_snd).smul
      (hK.comp (measurable_fst.sub (measurable_snd.const_smul η)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem Mollifier.integrable_weight {d : ℕ} (χ : Mollifier d) : Integrable χ.weight := by
  by_contra hn
  have h := χ.mass
  rw [integral_undef hn] at h
  norm_num at h

private theorem mollifier_L1 {d : ℕ} (χ : Mollifier d) {F : Space d → Space d}
    (hF : Integrable F) (hmF : Measurable F) (η : ℝ) :
    Integrable (χ.force F η) ∧ (∫ z, ‖χ.force F η z‖) ≤ ∫ z, ‖F z‖ := by
  let g (z : Space d × Space d) := χ.weight z.1 • F (z.2-η • z.1)
  have hχ := χ.integrable_weight
  have hm : Measurable g := (χ.smooth.continuous.measurable.comp measurable_fst).smul
    (hmF.comp (measurable_snd.sub (measurable_fst.const_smul η)))
  have hinner (w : Space d) : (∫ z, ‖g (w,z)‖) = χ.weight w * ∫ z, ‖F z‖ := by
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg w), integral_const_mul]
    rw [integral_sub_right_eq_self (fun z => ‖F z‖)]
  have hprod : Integrable g (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun w => (hF.comp_sub_right (η • w)).smul (χ.weight w)), ?_⟩
    simp_rw [hinner]
    exact hχ.mul_const _
  refine ⟨hprod.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ z, ∫ w, ‖g (w,z)‖ :=
      integral_mono hprod.integral_prod_right.norm hprod.norm.integral_prod_right
        (fun z => norm_integral_le_integral_norm _)
    _ = ∫ w, ∫ z, ‖g (w,z)‖ := (integral_integral_swap (f := fun w z => ‖g (w,z)‖) hprod.norm).symm
    _ = _ := by simp only [hinner, integral_mul_const, χ.mass, one_mul]

def Mollifier.nearForce {d : ℕ} (χ : Mollifier d) (K : Space d → Space d)
    (η : ℝ) (θ : Space d → ℝ) (z : Space d) := θ z • χ.force K η z

theorem CriticalBounds.nearForce_mass {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (χ : Mollifier (n+1)) (R η : ℝ), 0 < R → 0 ≤ η → η ≤ R →
      ∀ θ : Space (n+1) → ℝ, Measurable θ → (∀ z, ‖θ z‖ ≤ 1) → (∀ z, 2*R < ‖z‖ → θ z = 0) →
      Measurable (χ.nearForce K η θ) ∧ Integrable (χ.nearForce K η θ) ∧
      (∫ z, ‖χ.nearForce K η θ z‖) ≤ B*R := by
  obtain ⟨C,hC,hball⟩ := hK.ball_mass
  refine ⟨4*C, by positivity, ?_⟩
  intro χ R η hR hη hηR θ hmθ hθ hcut
  let F := (ball 0 (4*R)).indicator K
  obtain ⟨hFi,hFM⟩ := hball (4*R) (by positivity)
  have hF : Integrable F := (integrable_indicator_iff measurableSet_ball).2 hFi
  obtain ⟨hint,hcontract⟩ := mollifier_L1 χ hF (hK.measurable.indicator measurableSet_ball) η
  have heq : χ.nearForce K η θ = θ • χ.force F η := by
    funext z
    by_cases hz : 2*R < ‖z‖
    · simp [Mollifier.nearForce, hcut z hz]
    change θ z • (∫ w, χ.weight w • K (z-η • w)) = θ z • (∫ w, χ.weight w • F (z-η • w))
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    by_cases hw : 1 < ‖w‖
    · simp [χ.outside_ball w hw]
    have hb : z-η • w ∈ ball 0 (4*R) := by
      rw [mem_ball_zero_iff]
      have h := norm_sub_le z (η • w)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη] at h
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hw) hη, le_of_not_gt hz]
    simp [F, hb]
  have hθF := hint.bdd_smul 1 hmθ.aestronglyMeasurable (ae_of_all _ hθ)
  refine ⟨hmθ.smul (χ.measurable_force hK.measurable η), heq ▸ hθF, ?_⟩
  rw [heq]
  calc
    _ ≤ ∫ z, ‖χ.force F η z‖ := integral_mono hθF.norm hint.norm (fun z => by
      change ‖θ z • χ.force F η z‖ ≤ _
      simpa only [norm_smul, one_mul] using
        mul_le_mul_of_nonneg_right (hθ z) (norm_nonneg (χ.force F η z)))
    _ ≤ ∫ z, ‖F z‖ := hcontract
    _ = ∫ z in ball 0 (4*R), ‖K z‖ := by simp only [F, norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_ball]
    _ ≤ C*(4*R) := hFM
    _ = _ := by ring

end RBMProof
