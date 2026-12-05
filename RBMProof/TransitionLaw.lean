module

public import RBMProof.TransitionIdentity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

private def shiftedSamples {d : ℕ} (s : ℝ≥0) (a : Fin d → NoiseSamples) (j : Fin d) : NoiseSamples :=
  fun nk => sampleEval (s+sampleTime nk) (a j)-sampleEval s (a j)

private theorem measurable_shiftedSamples (d : ℕ) (s : ℝ≥0) :
    Measurable (shiftedSamples (d := d) s) :=
  .of_eval fun j => .of_eval fun nk =>
    (measurable_sampleEval.comp ((measurable_const (a := s+sampleTime nk)).prodMk (measurable_pi_apply j))).sub
      (measurable_sampleEval.comp ((measurable_const (a := s)).prodMk (measurable_pi_apply j)))

theorem DrivingLaw.futureNoise_aemeasurable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (s : ℝ≥0) (i : Fin N) : AEMeasurable (D.futureNoise s i) P :=
  .of_eval fun j => .of_eval fun nk => ((h.brownian_coordinates i j).aemeasurable (s+sampleTime nk)).sub
    ((h.brownian_coordinates i j).aemeasurable s)

private theorem DrivingLaw.shifted_past_agrees {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) {s v : ℝ≥0} (hsv : s ≤ v) (i : Fin N) :
    ∀ᵐ w ∂P, ∀ r ∈ Icc (s:ℝ) (v:ℝ),
      sampledBrownian (D.futureNoise s i w) (r-s) =
        sampledBrownian (shiftedSamples s (D.pastDriver v i w).2) (r-s) := by
  have hcont : ∀ᵐ w ∂P, ∀ j, Continuous (fun t => D.noise i j t w) :=
    ae_all_iff.2 fun j => (h.brownian_coordinates i j).cont
  filter_upwards [hcont] with w hw
  intro r hr
  apply WithLp.ofLp_injective
  funext j
  let W := fun u => D.noise i j u w
  let V := fun u : ℝ≥0 => W (min u v)
  have hV : Continuous V := (hw j).comp (continuous_id.min continuous_const)
  have he : shiftedSamples s (D.pastDriver v i w).2 j = samplePath (fun u => V (s+u)-V s) := by
    funext nk
    change sampleEval _ (samplePath V)-sampleEval _ (samplePath V) = _
    rw [sampleEval_eq hV,sampleEval_eq hV]
    rfl
  change sampleEval _ (samplePath (fun u => W (s+u)-W s)) = sampleEval _ (shiftedSamples s _ j)
  rw [he]
  apply sampleEval_causal (s := (r-(s:ℝ)).toNNReal) _ _ le_rfl
  intro u hu
  have hh : (s:ℝ)+(u:ℝ) ≤ v := by
    have hu' : (u:ℝ) ≤ r-s := by exact (Real.le_toNNReal_iff_coe_le (sub_nonneg.mpr hr.1)).mp hu
    linarith [hr.2]
  change _ = W (min (s+u) v)-W (min s v)
  rw [min_eq_left (show s+u ≤ v from hh),min_eq_left hsv]

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.intermediate_independent (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (x : Space (n+1))
    {s v : ℝ≥0} (hsv : s ≤ v) (Δ : ℝ≥0) :
    letI := S.measurableSpace k
    let D := (S.system k).inputs
    IndepFun (fun w => S.referenceMap k s v (x,D.futureNoise s i w))
      (fun w => Real.sqrt (2*σ) • (D.brownian i (v+Δ : ℝ≥0) w-D.brownian i v w)) (S.P k) := by
  let _ := S.measurableSpace k
  let _ : MeasurableSpace (Equiv.Perm (Fin (S.N k))) := ⊤
  let D := (S.system k).inputs
  let h := (S.system k).law
  let F (a : BatchDriver (n+1) (S.N k)) := S.referenceMap k s v (x,shiftedSamples s (a.1 i).2)
  let G (z : Fin (S.N k) → Fin (n+1) → NoiseSamples) := Real.sqrt (2*σ) • sampledBrownian (z i) Δ
  have hF : Measurable F := (S.measurable_referenceMap hK k s).comp
    (measurable_const.prodMk (measurable_const.prodMk ((measurable_shiftedSamples _ s).comp
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))))
  have hG : Measurable G := ((measurable_sampledBrownian _).comp
    ((measurable_const (a := (Δ:ℝ))).prodMk (measurable_pi_apply i))).const_smul (Real.sqrt (2*σ))
  apply ((h.fresh_increments v).1.comp hF hG).congr
  · filter_upwards [h.shifted_past_agrees hsv i] with w hw
    symm
    apply additiveSolution_causal (t := (v:ℝ)) _ _ _ ⟨hsv,le_rfl⟩
    · intro r hr
      exact congrArg (fun a => x+Real.sqrt (2*σ) • a) (hw r hr)
    · exact fun _ _ _ => rfl
  · filter_upwards [h.sampled_future_eq v] with w hw
    have he := hw i (v+Δ : ℝ≥0) (by simp)
    change Real.sqrt (2*σ) • sampledBrownian (D.futureNoise v i w) Δ = _
    simpa only [NNReal.coe_add,add_sub_cancel_left] using congrArg (fun z : Space (n+1) => Real.sqrt (2*σ) • z) he

def SequenceData.transition (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k))
    (s : ℝ≥0) (v : ℝ) (x : Space (n+1)) : Measure (Space (n+1)) :=
  letI := S.measurableSpace k
  let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
  Q.map (fun z => S.referenceMap k s v (x,z))

theorem SequenceData.intermediate_heat_law (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (x : Space (n+1))
    {s v t : ℝ≥0} (hsv : s ≤ v) (hvt : v < t) (hσ : 0 < σ) :
    letI := S.measurableSpace k
    let D := (S.system k).inputs
    HasLaw (fun z => (S.referenceMap k s v (x,z),
      referenceSignal σ s t (x,z)-referenceSignal σ s v (x,z)))
      ((S.transition k i s v x).prod (densityLaw (heat (n+1) σ ((t:ℝ)-v)))) ((S.P k).map (D.futureNoise s i)) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let D := (S.system k).inputs
  let h := (S.system k).law
  let Δ := t-v
  have hΔ : 0 < Δ := tsub_pos_of_lt hvt
  have hsum : v+Δ = t := add_tsub_cancel_of_le hvt.le
  have hΔ' : (Δ:ℝ) = (t:ℝ)-v := NNReal.coe_sub hvt.le
  have hY : Measurable (fun z => S.referenceMap k s v (x,z)) :=
    (S.measurable_referenceMap hK k s).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hW (r : ℝ) : Measurable (fun z => referenceSignal σ s r (x,z)) :=
    (measurable_referenceSignal _ _ _).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hQ := hasLaw_map (h.futureNoise_aemeasurable s i)
  have hstate := (hasLaw_map (P := (S.P k).map (D.futureNoise s i)) hY.aemeasurable).comp hQ
  have hp := (S.intermediate_independent hK k i x hsv Δ).hasLaw_prod hstate (h.free_increment_law i v Δ hΔ hσ)
  rw [hΔ'] at hp
  apply HasLaw.comp_of_hasLaw_comp (hY.prodMk ((hW t).sub (hW v))).aemeasurable hQ HasLaw.id
  apply hp.congr
  filter_upwards [h.sampled_future_eq s] with w hw
  refine Prod.ext ?_ ?_
  · rfl
  change referenceSignal σ s t (x,D.futureNoise s i w)-referenceSignal σ s v (x,D.futureNoise s i w) = _
  simp only [D,referenceSignal,hw i t (hsv.trans hvt.le),hw i v hsv,hsum,add_sub_add_left_eq_sub,
    ← smul_sub,sub_sub_sub_cancel_right]

end RBMProof
