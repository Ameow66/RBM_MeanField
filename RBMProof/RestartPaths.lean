module

public import RBMProof.BatchMap

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

def pastSamples (s : ℝ≥0) (w : ℝ≥0 → ℝ) : NoiseSamples := samplePath (fun t => w (min t s))
def futureSamples (s : ℝ≥0) (w : ℝ≥0 → ℝ) : NoiseSamples := samplePath (fun t => w (s+t)-w s)

theorem measurable_pastSamples (s : ℝ≥0) : Measurable (pastSamples s) :=
  .of_eval fun nk => measurable_pi_apply (min (sampleTime nk) s)
theorem measurable_futureSamples (s : ℝ≥0) : Measurable (futureSamples s) :=
  .of_eval fun nk => (measurable_pi_apply (s+sampleTime nk)).sub (measurable_pi_apply s)

variable {d N : ℕ} {Ω : Type*}

def DrivingData.pastDriver (D : DrivingData d N Ω) (s : ℝ≥0) (i : Fin N) (w : Ω) : SingleDriver d :=
  (D.initial i w,fun k => pastSamples s (fun t => D.noise i k t w))

def DrivingData.pastBatchDriver (D : DrivingData d N Ω) (s : ℝ≥0) (w : Ω) : BatchDriver d N :=
  (fun i => D.pastDriver s i w, fun k => D.shuffle k w)

def DrivingData.futureNoise (D : DrivingData d N Ω) (s : ℝ≥0) (i : Fin N) (w : Ω) (k : Fin d) : NoiseSamples :=
  futureSamples s (fun t => D.noise i k t w)

theorem DrivingData.signal_before (D : DrivingData d N Ω) (σ : ℝ) (s : ℝ≥0) (i : Fin N) (w : Ω)
    {t : ℝ} (ht : t ≤ s) : referenceSignal σ 0 t (D.singleDriver i w) = referenceSignal σ 0 t (D.pastDriver s i w) := by
  have hts : t.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe).2 ht
  have he (k : Fin d) : sampleEval t.toNNReal (D.sampledNoise i w k) =
      sampleEval t.toNNReal ((D.pastDriver s i w).2 k) :=
    sampleEval_causal (w := fun r => D.noise i k r w) (w' := fun r => D.noise i k (min r s) w)
      (fun r hr => by rw [min_eq_left hr]) t.toNNReal hts
  have hb : sampledBrownian (D.sampledNoise i w) t = sampledBrownian (D.pastDriver s i w).2 t :=
    congrArg (WithLp.toLp 2) (funext he)
  simpa only [referenceSignal,DrivingData.singleDriver,DrivingData.pastDriver,sub_zero] using
    congrArg (fun a => D.initial i w+Real.sqrt (2*σ) • a) hb

theorem DrivingLaw.sampled_future_eq [MeasurableSpace Ω] {D : DrivingData d N Ω}
    {P : Measure Ω} {u : Measure (Space d)} (h : DrivingLaw D P u) (s : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ i t, (s:ℝ) ≤ t → sampledBrownian (D.futureNoise s i w) (t-s) =
      D.brownian i t w-D.brownian i s w := by
  have hcont : ∀ᵐ w ∂P, ∀ i k, Continuous (fun t => D.noise i k t w) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (h.brownian_coordinates i k).cont
  filter_upwards [hcont] with w hw
  intro i t ht
  have he : s+(t-(s:ℝ)).toNNReal = t.toNNReal := by
    apply NNReal.coe_injective
    simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr ht), Real.toNNReal_of_nonneg (s.coe_nonneg.trans ht)]
  apply WithLp.ofLp_injective
  funext k
  change sampleEval _ (futureSamples s (fun r => D.noise i k r w)) = D.noise i k t.toNNReal w - D.noise i k (s:ℝ).toNNReal w
  have hshift : Continuous (fun r => D.noise i k (s+r) w-D.noise i k s w) :=
    ((hw i k).comp (continuous_const.add continuous_id)).sub continuous_const
  rw [futureSamples,sampleEval_eq hshift]
  simp [he]

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.past_realizations (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T) :
    letI := S.measurableSpace k
    let S₀ := S.system k
    let F := S.χ.force K ((S.N k : ℝ)^(-β))
    ∀ᵐ w ∂S.P k, (∀ i, S₀.reference s w i = S.referenceMap k 0 s (S₀.inputs.pastDriver s i w)) ∧
      S₀.particle s w = batchSolution S₀.layout F σ (S.τ k) s (S₀.inputs.pastBatchDriver s w) := by
  let _ := S.measurableSpace k
  let S₀ := S.system k
  filter_upwards [S.reference_realization hK k,(S.particle_realization hK k).2] with w href hpart
  have hsI : (s:ℝ) ∈ Icc 0 T := ⟨s.coe_nonneg,hs⟩
  have hss : (s:ℝ) ∈ Icc (0:ℝ) s := ⟨s.coe_nonneg,le_rfl⟩
  constructor
  · intro i
    rw [href i s hsI]
    exact additiveSolution_causal (fun v hv => S₀.inputs.signal_before σ s i w hv.2)
      (fun _ _ _ => rfl) s hss
  · rw [hpart s hsI]
    apply additiveSolution_causal (t := (s:ℝ)) _ _ s hss
    · exact fun v hv => funext (fun i => S₀.inputs.signal_before σ s i w hv.2)
    · exact fun _ _ _ => rfl

theorem SequenceData.reference_after_restart (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T) :
    letI := S.measurableSpace k
    let S₀ := S.system k
    ∀ᵐ w ∂S.P k, ∀ i t, t ∈ Icc (s:ℝ) T → S₀.reference t w i =
      S.referenceMap k s t (S₀.reference s w i, S₀.inputs.futureNoise s i w) := by
  let _ := S.measurableSpace k
  let S₀ := S.system k
  obtain ⟨B,L,hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  filter_upwards [S₀.equations,S₀.drift_integrable,S₀.law.sampled_future_eq s] with w he hI hw
  intro i
  let z : SingleDriver (n+1) := (S₀.reference s w i,S₀.inputs.futureNoise s i w)
  let Y := fun t => S₀.reference t w i
  let Y' := fun t => S.referenceMap k s t z
  let f := fun u => meanForce (S.χ.force K ((S.N k : ℝ)^(-β))) S₀.density u (Y u)
  let b := S.referenceField k
  have hfield (t : ℝ) (ht : t ∈ Ioc (s:ℝ) T) : b t (Y t) = f t := by
    simp [b,f,SequenceData.referenceField,show t ∈ Icc 0 T from ⟨s.coe_nonneg.trans ht.1.le,ht.2⟩,S₀]
  have hi : IntegrableOn f (Ioc 0 T) := (hI i).2
  have hIs : IntegrableOn (fun u => b u (Y u)) (Ioc (s:ℝ) T) :=
    (integrableOn_congr_fun hfield measurableSet_Ioc).2 (hi.mono_set fun _ hu => ⟨s.coe_nonneg.trans_lt hu.1,hu.2⟩)
  have hm := (S.measurable_referenceMap hK k s).comp (measurable_id.prodMk (measurable_const (a := z)))
  have hIs' : IntegrableOn (fun u => b u (Y' u)) (Ioc (s:ℝ) T) :=
    (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hb.measurable.comp ((measurable_id.prodMk (measurable_const (a := z))).prodMk hm)).aestronglyMeasurable
      (ae_of_all _ fun u => hb.size u z _)
  apply additive_unique_on hs hb.size_nonneg hb.slope_nonneg (W := fun t => referenceSignal σ s t z)
    (fun t _ x => hb.size t z x) (fun t _ x y => hb.slope t z x y) hIs hIs'
  · intro t ht
    have hsplit : (∫ u in Ioc 0 (s:ℝ), f u)+(∫ u in Ioc (s:ℝ) t, f u) = ∫ u in Ioc 0 t, f u := by
      have hdis : Disjoint (Ioc 0 (s:ℝ)) (Ioc (s:ℝ) t) := disjoint_left.2 fun _ h h' => h'.1.not_ge h.2
      rw [← setIntegral_union hdis measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc s.coe_nonneg ht.1]
      · exact hi.mono_set fun _ hu => ⟨hu.1,hu.2.trans hs⟩
      · exact hi.mono_set fun _ hu => ⟨s.coe_nonneg.trans_lt hu.1,hu.2.trans ht.2⟩
    have hj : (∫ u in Ioc (s:ℝ) t, b u (Y u)) = ∫ u in Ioc (s:ℝ) t, f u :=
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => hfield u ⟨hu.1,hu.2.trans ht.2⟩)
    rw [hj]
    change S₀.reference t w i = (S₀.reference s w i + Real.sqrt (2*σ) • sampledBrownian (S₀.inputs.futureNoise s i w) (t-s))+_
    rw [hw i t ht.1,smul_sub,(he i t ⟨s.coe_nonneg.trans ht.1,ht.2⟩).2,
      (he i s ⟨s.coe_nonneg,hs⟩).2]
    change (S₀.inputs.initial i w+∫ u in Ioc 0 t, f u)+_ = ((S₀.inputs.initial i w+∫ u in Ioc 0 (s:ℝ), f u)+_+_)+_
    rw [← hsplit]
    abel
  · exact fun t _ => hb.solution_equation (measurable_referenceSignal _ _ _) s t z

end RBMProof
