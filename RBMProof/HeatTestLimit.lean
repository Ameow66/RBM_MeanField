module

public import RBMProof.TransitionDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
namespace RBMProof

variable {d : ℕ}

def heatSmear (μ : Measure (Space d)) (σ e : ℝ) (y : Space d) : ℝ :=
  ∫ z, heat d σ e (y-z) ∂μ

private theorem smear_test (μ : Measure (Space d)) [IsProbabilityMeasure μ] {σ r M : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) {φ : Space d → ℝ} (hm : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ M) :
    let P := Measure.pi fun _ : Fin d => gaussianReal 0 (NNReal.mk (2*σ) (by positivity))
    (∫ y, φ y*heatSmear μ σ (r^2) y) = ∫ q : Space d × (Fin d → ℝ), φ (q.1+r • WithLp.toLp 2 q.2) ∂μ.prod P := by
  let e := r^2
  have he : 0 < e := sq_pos_of_pos hr
  let P := Measure.pi fun _ : Fin d => gaussianReal 0 (NNReal.mk (2*σ) (by positivity))
  let Z (z : Fin d → ℝ) : Space d := r • WithLp.toLp 2 z
  have hmZ : Measurable Z := (PiLp.volume_preserving_toLp (Fin d)).measurable.const_smul r
  have hl := scaled_heat_law d hσ hr
  let Q : Measure (Space d) := densityLaw (heat d σ e)
  let _ : IsProbabilityMeasure Q := (gaussian_heat_law d hσ he).isProbabilityMeasure_iff.1 inferInstance
  have hheat := (heat_smooth d σ e).continuous.measurable
  let F (q : Space d × Space d) := φ q.2*heat d σ e (q.2-q.1)
  have hF : Measurable F := (hm.comp measurable_snd).mul (hheat.comp (measurable_snd.sub measurable_fst))
  have hInt : Integrable F (μ.prod volume) := by
    let D (q : Space d × Space d) := M*heat d σ e (q.2-q.1)
    have hMe : Measurable D := (hheat.comp (measurable_snd.sub measurable_fst)).const_mul _
    have hH : Integrable (heat d σ e) := by
      by_contra hbad
      have h := heat_mass d hσ he
      rw [integral_undef hbad] at h
      norm_num at h
    have hD : Integrable D (μ.prod volume) := by
      apply (integrable_prod_iff hMe.aestronglyMeasurable).2
      constructor
      · exact ae_of_all _ fun z => (hH.comp_sub_right z).const_mul M
      · have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
        have hnorm (x y : Space d) : ‖D (x,y)‖ = M*heat d σ e (y-x) :=
          abs_of_nonneg (mul_nonneg hM (heat_positive d hσ he _).le)
        simp_rw [hnorm,integral_const_mul,integral_sub_right_eq_self,heat_mass d hσ he,mul_one]
        exact integrable_const _
    exact hD.mono' hF.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [show ‖F q‖ = ‖φ q.2‖*heat d σ e (q.2-q.1) by
        dsimp only [F]
        rw [norm_mul,Real.norm_eq_abs (heat _ _ _ _),abs_of_pos (heat_positive d hσ he _)]]
      exact mul_le_mul_of_nonneg_right (hb _) (heat_positive d hσ he _).le)
  let G (q : Space d × (Fin d → ℝ)) := φ (q.1+Z q.2)
  have hG : Integrable G (μ.prod P) := (integrable_const M).mono'
    (hm.comp (measurable_fst.add (hmZ.comp measurable_snd))).aestronglyMeasurable (ae_of_all _ fun q => hb _)
  change (∫ y, φ y*∫ z, heat d σ e (y-z) ∂μ) = ∫ q, G q ∂μ.prod P
  simp_rw [← integral_const_mul]
  change (∫ y, ∫ z, F (z,y) ∂μ) = _
  rw [← integral_prod_symm F hInt,integral_prod F hInt,integral_prod G hG]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hshift := integral_add_left_eq_self (μ := (volume : Measure (Space d))) (fun y => F (x,y)) x
  have hfree := hl.integral_comp (f := fun z => φ (x+z)) (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hheat.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hfree
  change (∫ z, φ (x+Z z) ∂P) = _ at hfree
  change (∫ y, F (x,y)) = (∫ z, φ (x+Z z) ∂P)
  rw [← hshift,hfree]
  simp only [F,add_sub_cancel_left,ENNReal.toReal_ofReal (heat_positive d hσ he _).le,smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

theorem heat_test_limit (μ : Measure (Space d)) [IsProbabilityMeasure μ] {σ M : ℝ}
    (hσ : 0 < σ) {φ : Space d → ℝ} (hc : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun k : ℕ => ∫ y, φ y*heatSmear μ σ ((1/((k:ℝ)+1))^2) y) atTop (𝓝 (∫ y, φ y ∂μ)) := by
  let P := Measure.pi fun _ : Fin d => gaussianReal 0 (NNReal.mk (2*σ) (by positivity))
  let r (k : ℕ) := 1/((k:ℝ)+1)
  let f (k : ℕ) (q : Space d × (Fin d → ℝ)) := φ (q.1+r k • WithLp.toLp 2 q.2)
  have hme (k : ℕ) : Measurable (f k) := hc.measurable.comp (measurable_fst.add
    (((PiLp.volume_preserving_toLp (Fin d)).measurable.comp measurable_snd).const_smul (r k)))
  have hlim : ∀ q : Space d × (Fin d → ℝ), Tendsto (fun k => f k q) atTop (𝓝 (φ q.1)) := by
    intro q
    have he := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (WithLp.toLp 2 q.2)).const_add q.1
    simp only [zero_smul,add_zero] at he
    exact hc.continuousAt.tendsto.comp he
  have h := tendsto_integral_of_dominated_convergence (μ := μ.prod P) (F := f) (f := fun q => φ q.1)
    (fun _ => M) (fun k => (hme k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun q => hb _) (ae_of_all _ hlim)
  have hinit := (measurePreserving_fst (μ := μ) (ν := P)).hasLaw.integral_comp hc.aestronglyMeasurable
  change (∫ q, φ q.1 ∂μ.prod P) = _ at hinit
  rw [hinit] at h
  exact h.congr (fun k => (smear_test μ hσ (r := r k) (by dsimp [r]; positivity) hc.measurable hb).symm)

theorem test_difference_of_heat_bound (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ A M : ℝ} (hσ : 0 < σ) {φ : Space d → ℝ} (hm : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ M)
    (hI : Integrable φ) (hs : ∀ e > 0, ∀ y, |heatSmear μ σ e y-heatSmear ν σ e y| ≤ A) :
    |(∫ y, φ y ∂μ)-(∫ y, φ y ∂ν)| ≤ A*∫ y, |φ y| := by
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hlim := ((heat_test_limit μ hσ hm hb).sub (heat_test_limit ν hσ hm hb)).abs
  apply le_of_tendsto' hlim
  intro k
  let e := (r k)^2
  have he : 0 < e := by dsimp [e,r]; positivity
  have hInt (P : Measure (Space d)) [IsProbabilityMeasure P] :
      Integrable (fun y => φ y*heatSmear P σ e y) := by
    have hme : Measurable (heatSmear P σ e) :=
      (((heat_smooth d σ e).continuous.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    apply (hI.norm.mul_const ((4*Real.pi*σ*e)^(-(d:ℝ)/2))).mono' (hm.measurable.mul hme).aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    change ‖φ y*heatSmear P σ e y‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hi := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => heat d σ e (y-x))
      (ae_of_all _ fun z => (abs_of_pos (heat_positive d hσ he _)).le.trans (heat_size d hσ he _))
    simpa only [heatSmear,probReal_univ,mul_one] using hi
  change |(∫ y, φ y*heatSmear μ σ e y)-(∫ y, φ y*heatSmear ν σ e y)| ≤ _
  rw [← integral_sub (hInt μ) (hInt ν),← integral_const_mul]
  change ‖∫ y, φ y*heatSmear μ σ e y-φ y*heatSmear ν σ e y‖ ≤ ∫ y, A*‖φ y‖
  apply norm_integral_le_of_norm_le (hI.norm.const_mul A)
  refine ae_of_all _ fun y => ?_
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_comm A]
  exact mul_le_mul_of_nonneg_left (hs e he y) (abs_nonneg _)

end RBMProof
