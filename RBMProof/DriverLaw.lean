module

public import RBMProof.ReferenceMap
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem independent_rows {ι κ F : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace F]
    {X : ι × κ → Ω → F} (hi : iIndepFun X P) (hm : ∀ j, AEMeasurable (X j) P) :
    iIndepFun (fun i w k => X (i,k) w) P := by
  let _ := hi.isProbabilityMeasure
  let Q (i : ι) (k : κ) := P.map (X (i,k))
  let _ (i : ι) (k : κ) : IsProbabilityMeasure (Q i k) := (hasLaw_map (hm (i,k))).isProbabilityMeasure_iff.1 inferInstance
  have hX (j : ι × κ) : HasLaw (X j) (Q j.1 j.2) P := ⟨hm _,rfl⟩
  have hfull := hi.hasLaw_pi hX
  have hr : HasLaw (fun w i k => X (i,k) w) (Measure.pi fun i => Measure.pi (Q i)) P := by
    have he : HasLaw (MeasurableEquiv.curry ι κ F) (Measure.pi fun i => Measure.pi (Q i))
        (Measure.pi fun j : ι × κ => Q j.1 j.2) := by
      refine ⟨(MeasurableEquiv.curry ι κ F).measurable.aemeasurable,?_⟩
      simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry Q
    exact he.comp hfull
  apply (iIndepFun_iff_hasLaw_pi_pi (μ := fun i => Measure.pi (Q i)) ?_).2 hr
  intro i
  exact (measurePreserving_eval (fun i => Measure.pi (Q i)) i).hasLaw.comp hr

theorem independent_paired_inputs {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {X : ι → Ω → A} {Y : ι → Ω → B} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hmX : ∀ i, AEMeasurable (X i) P) (hmY : ∀ i, AEMeasurable (Y i) P)
    (hXY : IndepFun (fun w i => X i w) (fun w i => Y i w) P) :
    iIndepFun (fun i w => (X i w,Y i w)) P := by
  let _ := hX.isProbabilityMeasure
  let μ (i : ι) := P.map (X i)
  let ν (i : ι) := P.map (Y i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := (hasLaw_map (hmX i)).isProbabilityMeasure_iff.1 inferInstance
  let _ (i : ι) : IsProbabilityMeasure (ν i) := (hasLaw_map (hmY i)).isProbabilityMeasure_iff.1 inferInstance
  have h₁ := hX.hasLaw_pi (μ := μ) fun i => ⟨hmX i,rfl⟩
  have h₂ := hY.hasLaw_pi (μ := ν) fun i => ⟨hmY i,rfl⟩
  have hprod := hXY.hasLaw_prod h₁ h₂
  have he := (measurePreserving_arrowProdEquivProdArrow A B ι μ ν).symm.hasLaw
  have hall : HasLaw (fun w i => (X i w,Y i w)) (Measure.pi fun i => (μ i).prod (ν i)) P :=
    he.comp hprod
  apply (iIndepFun_iff_hasLaw_pi_pi (μ := fun i => (μ i).prod (ν i)) ?_).2 hall
  intro i
  exact (measurePreserving_eval (fun i => (μ i).prod (ν i)) i).hasLaw.comp hall

theorem DrivingLaw.independent_singleDrivers {d N : ℕ} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) : iIndepFun D.singleDriver P := by
  let X (j : Fin N × Fin d) (w : Ω) := samplePath (fun t => D.noise j.1 j.2 t w)
  have hi : iIndepFun X P := h.noises_independent.comp (fun _ => samplePath) (fun _ => measurable_samplePath)
  have hm (j : Fin N × Fin d) : AEMeasurable (X j) P :=
    .of_eval fun nk => (h.brownian_coordinates j.1 j.2).aemeasurable (sampleTime nk)
  have hrows := independent_rows hi hm
  let g (a : (Fin N × Fin d) → ℝ≥0 → ℝ) (i : Fin N) (k : Fin d) := samplePath (a (i,k))
  have hg : Measurable g := .of_eval fun i => .of_eval fun k => measurable_samplePath.comp (measurable_pi_apply (i,k))
  exact independent_paired_inputs h.initial_independent hrows (fun i => (h.initial_law i).aemeasurable)
    h.sampledNoise_aemeasurable (h.initial_noise_independent.comp measurable_id hg)

theorem DrivingLaw.singleDrivers_indep_refresh {d N : ℕ} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) :
    letI : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    IndepFun (fun w i => D.singleDriver i w) (fun w k => D.shuffle k w) P := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let g (a : (Fin N → Space d) × ((Fin N × Fin d) → ℝ≥0 → ℝ)) (i : Fin N) : SingleDriver d :=
    (a.1 i, fun k => samplePath (a.2 (i,k)))
  have hg : Measurable g := .of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    (.of_eval fun k => measurable_samplePath.comp ((measurable_pi_apply (i,k)).comp measurable_snd))
  exact h.batch_independent.comp hg measurable_id

theorem SequenceData.independent_reference_paths {n : ℕ} {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    iIndepFun (fun i w (t : Icc 0 T) => (S.system k).reference t w i) (S.P k) := by
  let _ := S.measurableSpace k
  let F (z : SingleDriver (n+1)) (t : Icc 0 T) := S.referenceMap k 0 t z
  have hF : Measurable F := .of_eval fun t =>
    (S.measurable_referenceMap hK k 0).comp (measurable_const.prodMk measurable_id)
  have hi := (S.system k).law.independent_singleDrivers.comp (fun _ => F) (fun _ => hF)
  apply hi.congr
  intro i
  filter_upwards [S.reference_realization hK k] with w hw
  exact funext fun t => (hw i t t.property).symm

end RBMProof
