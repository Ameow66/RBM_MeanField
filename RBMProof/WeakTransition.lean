module

public import RBMProof.TransitionLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

theorem SequenceData.transition_duhamel {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
    (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k))
    (x : Space (n+1)) {s t : ℝ≥0} (hst : s < t) (hσ : 0 < σ)
    (φ : Space (n+1) → ℝ) (hd : ContDiff ℝ 1 φ) {L : ℝ≥0} (hL : LipschitzWith L φ)
    {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M) :
    (∫ y, φ y ∂S.transition k i s t x) =
      (∫ z, φ (x+z) ∂densityLaw (heat (n+1) σ ((t:ℝ)-s))) +
      ∫ v in Ioc (s:ℝ) t, ∫ yz, fderiv ℝ φ (yz.1+yz.2) (S.referenceField k v yz.1)
        ∂(S.transition k i s v x).prod (densityLaw (heat (n+1) σ ((t:ℝ)-v))) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let D := (S.system k).inputs
  let h := (S.system k).law
  let Q := (S.P k).map (D.futureNoise s i)
  let _ : IsProbabilityMeasure Q := (hasLaw_map (h.futureNoise_aemeasurable s i)).isProbabilityMeasure_iff.1 inferInstance
  let Y (v : ℝ) (z : Fin (n+1) → NoiseSamples) := S.referenceMap k s v (x,z)
  let W (v : ℝ) (z : Fin (n+1) → NoiseSamples) := referenceSignal σ s v (x,z)
  let ν := (volume : Measure ℝ).restrict (Ioc (s:ℝ) t)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let E := Fin (n+1) → NoiseSamples
  obtain ⟨B,L',hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  have hY : Measurable (Function.uncurry Y) := (S.measurable_referenceMap hK k s).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hW : Measurable (Function.uncurry W) := (measurable_referenceSignal _ _ _).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hreq (r : ℝ) : HasLaw (Y r) (S.transition k i s r x) Q :=
    hasLaw_map ((hY.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  let F (q : ℝ × E) := fderiv ℝ φ (Y q.1 q.2+(W t q.2-W q.1 q.2)) (S.referenceField k q.1 (Y q.1 q.2))
  have hWt : Measurable (fun q : ℝ × E => W t q.2) := hW.comp (measurable_const.prodMk measurable_snd)
  have hmF : Measurable F := (hd.continuous_fderiv_apply one_ne_zero).measurable.comp
    ((hY.add (hWt.sub hW)).prodMk
      (hb.measurable.comp ((measurable_fst.prodMk (measurable_const (a := (x,(0:E))))).prodMk hY)))
  have hIF : Integrable F (ν.prod Q) := (integrable_const ((L:ℝ)*B)).mono' hmF.aestronglyMeasurable
    (ae_of_all _ fun q => ((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hL) (hb.size q.1 (x,(0:E)) _) (norm_nonneg _) L.coe_nonneg))
  have hstart : Integrable (fun z => φ (W t z)) Q := (integrable_const M).mono'
    (hd.continuous.measurable.comp (hW.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z => hφ _)
  have hsum : (∫ z, φ (Y t z) ∂Q) = (∫ z, φ (W t z) ∂Q) + ∫ v, ∫ z, F (v,z) ∂Q ∂ν := by
    calc
      _ = ∫ z, φ (W t z) + ∫ v, F (v,z) ∂ν ∂Q := integral_congr_ae (ae_of_all _ fun z =>
        S.transported_reference hK k (show (s:ℝ) ≤ t from hst.le) (x,z) φ (hd.differentiable one_ne_zero) hL)
      _ = _ := by
        rw [integral_add hstart hIF.integral_prod_right,← integral_prod_symm F hIF,integral_prod F hIF]
  have hΔ : 0 < t-s := tsub_pos_of_lt hst
  have hfree := h.sampled_heat_law i s (t-s) hΔ hσ
  rw [NNReal.coe_sub hst.le] at hfree
  have hinit := hfree.integral_comp (f := fun z => φ (x+z))
    (hd.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  rw [← (hreq t).integral_comp hd.continuous.aestronglyMeasurable]
  change (∫ z, φ (Y t z) ∂Q) = _
  rw [hsum]
  refine congrArg₂ (·+·) hinit (integral_congr_ae ?_)
  have hno := (volume : Measure ℝ).ae_ne (t:ℝ)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (s:ℝ)) (b := (t:ℝ))),
    ae_restrict_of_ae hno] with v hv hne
  let v' := v.toNNReal
  have he : (v':ℝ) = v := by simp [v',Real.toNNReal_of_nonneg (s.coe_nonneg.trans hv.1.le)]
  have hsv' : s ≤ v' := by change (s:ℝ) ≤ (v':ℝ); rw [he]; exact hv.1.le
  have hvt' : v' < t := by change (v':ℝ) < (t:ℝ); rw [he]; exact lt_of_le_of_ne hv.2 hne
  have hlaw := S.intermediate_heat_law hK k i x hsv' hvt' hσ
  rw [he] at hlaw
  have hbg : Measurable (fun q : Space (n+1) × Space (n+1) => S.referenceField k v q.1) :=
    hb.measurable.comp ((measurable_const.prodMk (measurable_const (a := (x,(0:E))))).prodMk measurable_fst)
  have hg := (hd.continuous_fderiv_apply one_ne_zero).measurable.comp
    ((measurable_fst.add measurable_snd).prodMk hbg)
  exact hlaw.integral_comp hg.aestronglyMeasurable

end RBMProof
