module

public import RBMProof.Statement

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RBMProof

theorem SequenceData.hitEvent_nullMeasurable {d : ℕ} {K : Space d → Space d}
    {ρ ν β σ T : ℝ} (S : SequenceData d K ρ ν β σ T) (α : ℝ) (k : ℕ) :
    letI := S.measurableSpace k
    NullMeasurableSet (hitEvent S α k) (S.P k) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  have hT := (S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2
  let _ : Nonempty (Icc 0 T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (Icc 0 T)
  let η := (S.N k:ℝ)^(-α)
  let Q := {q : ℚ // (q:ℝ) < η}
  let f (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) := ‖sys.particle t w i-sys.reference t w i‖
  have hm i t : Measurable (f i t) := (((sys.particle_measurable i).comp
    (measurable_const.prodMk measurable_id)).sub ((sys.reference_measurable i).comp
      (measurable_const.prodMk measurable_id))).norm
  let B := ⋃ i : Fin (S.N k), ⋂ q : Q, ⋃ j : ℕ, {w | (q.val:ℝ) < f i (s j) w}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun i => MeasurableSet.iInter fun q =>
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hm i (s j))
  refine ⟨B,hB,?_⟩
  filter_upwards [sys.continuous_paths] with w hw
  have hc i : ContinuousOn (fun t => f i t w) (Icc 0 T) := ((hw i).1.sub (hw i).2).norm
  change (∃ t ∈ Icc 0 T, ∃ i, η ≤ f i t w) ↔ w ∈ B
  simp only [B,mem_iUnion,mem_iInter,mem_ofPred_eq]
  constructor
  · rintro ⟨t,ht,i,hi⟩
    refine ⟨i,fun q => ?_⟩
    exact hs.exists_mem_open (isOpen_lt continuous_const (hc i).domRestrict)
      ⟨⟨t,ht⟩,q.property.trans_le hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) (hc i)
    refine ⟨t,ht,i,?_⟩
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    obtain ⟨j,hj⟩ := hi ⟨q,hq'⟩
    exact (not_lt_of_ge (hmax (s j).property)) (hq.trans hj)

end RBMProof
