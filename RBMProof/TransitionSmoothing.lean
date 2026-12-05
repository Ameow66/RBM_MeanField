module

public import RBMProof.WeakTransition
public import RBMProof.HeatConvolution
public import RBMProof.DriftSlope

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.smoothedTransition (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    (i : Fin (S.N k)) (s : ℝ≥0) (t ε : ℝ) (x y : Space (n+1)) : ℝ :=
  ∫ z, heat (n+1) σ ε (y-z) ∂S.transition k i s t x

theorem SequenceData.transition_probability (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (s : ℝ≥0) (t : ℝ) (x : Space (n+1)) :
    IsProbabilityMeasure (S.transition k i s t x) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  have h := (S.system k).law.futureNoise_aemeasurable s i
  let _ := (hasLaw_map h).isProbabilityMeasure_iff.1 (S.probability k)
  have hm := (S.measurable_referenceMap hK k s).comp ((measurable_const (a := t)).prodMk
    ((measurable_const (a := x)).prodMk measurable_id))
  exact (hasLaw_map (P := (S.P k).map _) hm.aemeasurable).isProbabilityMeasure_iff.1 inferInstance

private theorem reflected_heat_derivative (d : ℕ) (σ ε : ℝ) (y z : Space d) :
    fderiv ℝ (fun w => heat d σ ε (y-w)) z = -fderiv ℝ (heat d σ ε) (y-z) := by
  have h := ((heat_smooth d σ ε).differentiable (by simp) (y-z)).hasFDerivAt.comp z
    ((hasFDerivAt_const y z).sub (hasFDerivAt_id z))
  simpa [Function.comp_def] using h.fderiv

theorem SequenceData.smoothed_transition_identity (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (x y : Space (n+1))
    {s t : ℝ≥0} (hst : s < t) (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    S.smoothedTransition k i s t ε x y = heat (n+1) σ (ε+((t:ℝ)-s)) (y-x) -
      ∫ v in Ioc (s:ℝ) t, ∫ z, fderiv ℝ (heat (n+1) σ (ε+((t:ℝ)-v))) (y-z) (S.referenceField k v z)
        ∂S.transition k i s v x := by
  let d := n+1
  let φ (z : Space d) := heat d σ ε (y-z)
  have hdiff : ContDiff ℝ 1 φ := (heat_smooth d σ ε).of_le (by simp) |>.comp (contDiff_const.sub contDiff_id)
  obtain ⟨C,hC,hgrad⟩ := heat_derivative_gaussian d hσ
  let B := C/sqrt ε*(4*Real.pi*σ*(2*ε))^(-(d:ℝ)/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg (z : Space d) : ‖fderiv ℝ (heat d σ ε) z‖ ≤ B :=
    (hgrad ε hε z).trans (mul_le_mul_of_nonneg_left (heat_size d hσ (by positivity) z) (by positivity))
  have hL : LipschitzWith (NNReal.mk B hB) φ := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hdiff.differentiable one_ne_zero)
    intro z
    change ‖fderiv ℝ (fun z => heat d σ ε (y-z)) z‖ ≤ B
    rw [reflected_heat_derivative,norm_neg]
    exact hg _
  have hc := S.transition_duhamel hK k i x hst hσ φ hdiff hL (fun z =>
    (abs_of_pos (heat_positive d hσ hε (y-z))).le.trans (heat_size d hσ hε (y-z)))
  change S.smoothedTransition k i s t ε x y = _ at hc
  have hst' : 0 < (t:ℝ)-s := sub_pos.mpr hst
  have hfree : (∫ z, φ (x+z) ∂densityLaw (heat d σ ((t:ℝ)-s))) = heat d σ (ε+((t:ℝ)-s)) (y-x) := by
    simpa [φ,sub_add_eq_sub_sub] using heat_convolution_law d hσ hε hst' (y-x)
  rw [hc,hfree]
  conv_rhs => rw [sub_eq_add_neg,← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (s:ℝ)) (b := (t:ℝ))),
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (t:ℝ))] with v hv hne
  let v' := (t:ℝ)-v
  have hh : 0 < v' := sub_pos.mpr (lt_of_le_of_ne hv.2 hne)
  let μ := S.transition k i s v x
  let free := densityLaw (heat d σ v')
  let _ : IsProbabilityMeasure μ := S.transition_probability hK k i s v x
  let _ : IsProbabilityMeasure free := (gaussian_heat_law d hσ hh).isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨B',_,hb⟩ := S.reference_fixedDrift hK k (SingleDriver d)
  let g (q : Space d × Space d) := fderiv ℝ φ (q.1+q.2) (S.referenceField k v q.1)
  have hmg : Measurable g := (hdiff.continuous_fderiv_apply one_ne_zero).measurable.comp
    ((measurable_fst.add measurable_snd).prodMk (hb.measurable.comp
      ((measurable_const.prodMk (measurable_const (a := (0:SingleDriver d)))).prodMk measurable_fst)))
  have hi : Integrable g (μ.prod free) := (integrable_const (B*B')).mono' hmg.aestronglyMeasurable
    (ae_of_all _ fun q => ((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hL) (hb.size v (0:SingleDriver d) _) (norm_nonneg _) hB))
  change (∫ q, g q ∂μ.prod free) = -(∫ z, _ ∂μ)
  rw [integral_prod g hi,← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [g,φ]
  simp only [reflected_heat_derivative,neg_apply, integral_neg,sub_add_eq_sub_sub]
  exact congrArg Neg.neg (heat_derivative_convolution d hσ hε hh (y-z) _)

end RBMProof
