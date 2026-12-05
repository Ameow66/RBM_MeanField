module

public import RBMProof.DriverLaw
public import RBMProof.RestartPaths

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem independent_arrays {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {X : ι → Ω → A} {Y : ι → Ω → B} (hi : iIndepFun (fun i w => (X i w,Y i w)) P)
    (hmX : ∀ i, AEMeasurable (X i) P) (hmY : ∀ i, AEMeasurable (Y i) P)
    (hXY : ∀ i, IndepFun (X i) (Y i) P) : IndepFun (fun w i => X i w) (fun w i => Y i w) P := by
  let _ := hi.isProbabilityMeasure
  let μ (i : ι) := P.map (X i)
  let ν (i : ι) := P.map (Y i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := (hasLaw_map (hmX i)).isProbabilityMeasure_iff.1 inferInstance
  let _ (i : ι) : IsProbabilityMeasure (ν i) := (hasLaw_map (hmY i)).isProbabilityMeasure_iff.1 inferInstance
  have h₁ : iIndepFun X P := hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have h₂ : iIndepFun Y P := hi.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hgrid := hi.hasLaw_pi (μ := fun i => (μ i).prod (ν i)) fun i =>
    (hXY i).hasLaw_prod (hasLaw_map (hmX i)) (hasLaw_map (hmY i))
  apply (indepFun_iff_hasLaw_prodMk_prod (h₁.hasLaw_pi (fun i => hasLaw_map (hmX i)))
    (h₂.hasLaw_pi (fun i => hasLaw_map (hmY i)))).2
  exact (measurePreserving_arrowProdEquivProdArrow A B ι μ ν).hasLaw.comp hgrid

private theorem adjoin_independent {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY : IndepFun X (fun w => (Y w,Z w)) P) (hYZ : IndepFun Y Z P) :
    IndepFun (fun w => (X w,Y w)) Z P := by
  let μ := P.map X
  let ν := P.map Y
  let κ := P.map Z
  let _ : IsProbabilityMeasure μ := (hasLaw_map hX).isProbabilityMeasure_iff.1 inferInstance
  let _ : IsProbabilityMeasure ν := (hasLaw_map hY).isProbabilityMeasure_iff.1 inferInstance
  let _ : IsProbabilityMeasure κ := (hasLaw_map hZ).isProbabilityMeasure_iff.1 inferInstance
  have h₁ : IndepFun X Y P := hXY.comp measurable_id measurable_fst
  apply (indepFun_iff_hasLaw_prodMk_prod (h₁.hasLaw_prod (hasLaw_map hX) (hasLaw_map hY)) (hasLaw_map hZ)).2
  exact (measurePreserving_prodAssoc μ ν κ).symm.hasLaw.comp
    (hXY.hasLaw_prod (hasLaw_map hX) (hYZ.hasLaw_prod (hasLaw_map hY) (hasLaw_map hZ)))

theorem DrivingLaw.fresh_increments {d N : ℕ} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (s : ℝ≥0) :
    letI : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    IndepFun (D.pastBatchDriver s) (fun w i => D.futureNoise s i w) P ∧ iIndepFun (D.futureNoise s) P := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let _ := h.independent_refresh.isProbabilityMeasure
  let past (j : Fin N × Fin d) (w : Ω) := pastSamples s (fun t => D.noise j.1 j.2 t w)
  let future (j : Fin N × Fin d) (w : Ω) := futureSamples s (fun t => D.noise j.1 j.2 t w)
  have hp (j) : AEMeasurable (past j) P := .of_eval fun nk =>
    (h.brownian_coordinates j.1 j.2).aemeasurable (min (sampleTime nk) s)
  have hf (j) : AEMeasurable (future j) P := .of_eval fun nk =>
    ((h.brownian_coordinates j.1 j.2).aemeasurable (s+sampleTime nk)).sub
      ((h.brownian_coordinates j.1 j.2).aemeasurable s)
  have hpair : iIndepFun (fun j w => (past j w,future j w)) P :=
    h.noises_independent.comp (fun _ a => (pastSamples s a,futureSamples s a))
      (fun _ => (measurable_pastSamples s).prodMk (measurable_futureSamples s))
  have hpf (j) : IndepFun (past j) (future j) P := by
    let g (a : Iic s → ℝ) (nk : ℕ × ℕ) := a ⟨min (sampleTime nk) s,min_le_right ..⟩
    have hg : Measurable g := .of_eval fun nk => measurable_pi_apply _
    exact ((h.brownian_coordinates j.1 j.2).indepFun_shift s).symm.comp hg measurable_samplePath
  have hPF := independent_arrays hpair hp hf hpf
  let pack (a : (Fin N × Fin d) → ℝ≥0 → ℝ) :=
    (fun j => pastSamples s (a j),fun j => futureSamples s (a j))
  have hpack : Measurable pack := (Measurable.of_eval (fun j => (measurable_pastSamples s).comp (measurable_pi_apply j))).prodMk
    (.of_eval fun j => (measurable_futureSamples s).comp (measurable_pi_apply j))
  let X (w : Ω) (i : Fin N) := D.initial i w
  let Y (w : Ω) (j : Fin N × Fin d) := past j w
  let Z (w : Ω) (j : Fin N × Fin d) := future j w
  let π (w : Ω) (r : ℕ) := D.shuffle r w
  have hmX : AEMeasurable X P := .of_eval fun i => (h.initial_law i).aemeasurable
  have hmY : AEMeasurable Y P := .of_eval hp
  have hmZ : AEMeasurable Z P := .of_eval hf
  have hmπ : AEMeasurable π P := .of_eval fun r => (h.uniform_refresh r).aemeasurable
  have h1 : IndepFun (fun w => (X w,Y w)) Z P := adjoin_independent hmX hmY hmZ
    (h.initial_noise_independent.comp measurable_id hpack) hPF
  let g (a : (Fin N → Space d) × ((Fin N × Fin d) → ℝ≥0 → ℝ)) := ((a.1,(pack a.2).1),(pack a.2).2)
  have hg : Measurable g := (measurable_fst.prodMk (measurable_fst.comp (hpack.comp measurable_snd))).prodMk
    (measurable_snd.comp (hpack.comp measurable_snd))
  have h2 : IndepFun (fun w => (π w,(X w,Y w))) Z P :=
    adjoin_independent hmπ (hmX.prodMk hmY) hmZ (h.batch_independent.symm.comp measurable_id hg) h1
  let g' (a : (ℕ → Equiv.Perm (Fin N)) × ((Fin N → Space d) × ((Fin N × Fin d) → NoiseSamples))) :
      BatchDriver d N := (fun i => (a.2.1 i, fun k => a.2.2 (i,k)), a.1)
  have hg' : Measurable g' := (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      (.of_eval fun k => (measurable_pi_apply (i,k)).comp (measurable_snd.comp measurable_snd))).prodMk measurable_fst
  exact ⟨h2.comp hg' (MeasurableEquiv.curry (Fin N) (Fin d) NoiseSamples).measurable,
    independent_rows (hpair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)) hf⟩

theorem tagged_driver_product {ι A E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace A] [MeasurableSpace E] {H : Ω → A} {Z : ι → Ω → E}
    (hm : AEMeasurable H P) (hZ : ∀ j, AEMeasurable (Z j) P)
    (hH : IndepFun H (fun w j => Z j w) P) (hi : iIndepFun Z P) (i : ι) :
    HasLaw (fun w => ((H w,Z i w), fun j : ↥(Finset.univ.erase i) => Z j w))
      ((P.map (fun w => (H w,Z i w))).prod
        (Measure.pi fun j : ↥(Finset.univ.erase i) => P.map (Z j))) P := by
  let _ := hi.isProbabilityMeasure
  let I := Finset.univ.erase i
  let Y (w : Ω) (j : ↥I) := Z j w
  have hY : AEMeasurable Y P := .of_eval fun j => hZ j
  have hrest : iIndepFun (fun j : ↥I => Z j.val) P :=
    iIndepFun.precomp Subtype.val_injective hi
  have hind : IndepFun (Z i) Y P := by
    have hd : Disjoint ({i} : Finset ι) I := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
    exact (hi.indepFun_finset₀ {i} I hd hZ).comp
      (measurable_pi_apply (⟨i,Finset.mem_singleton_self i⟩ : ↥({i} : Finset ι))) measurable_id
  have hpack : Measurable (fun z : ι → E => (z i, fun j : ↥I => z j.val)) :=
    (measurable_pi_apply i).prodMk (.of_eval fun j => measurable_pi_apply j.val)
  have hall := adjoin_independent hm (hZ i) hY (hH.comp measurable_id hpack) hind
  exact hall.hasLaw_prod (hasLaw_map (hm.prodMk (hZ i))) (hrest.hasLaw_pi fun j => hasLaw_map (hZ j))

theorem DrivingLaw.tagged_restart_law {d N : ℕ} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (s : ℝ≥0) (i : Fin N) :
    letI : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    HasLaw (fun w => ((D.pastBatchDriver s w, D.futureNoise s i w),
      fun j : ↥(Finset.univ.erase i) => D.futureNoise s j w))
      ((P.map (fun w => (D.pastBatchDriver s w,D.futureNoise s i w))).prod
        (Measure.pi fun j : ↥(Finset.univ.erase i) => P.map (D.futureNoise s j))) P := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have hm : AEMeasurable (D.pastBatchDriver s) P :=
    (AEMeasurable.of_eval fun j => (h.initial_law j).aemeasurable.prodMk
      (.of_eval fun k => .of_eval fun nk =>
        (h.brownian_coordinates j k).aemeasurable (min (sampleTime nk) s))).prodMk
      (.of_eval fun r => (h.uniform_refresh r).aemeasurable)
  have hf (j : Fin N) : AEMeasurable (D.futureNoise s j) P :=
    .of_eval fun k => .of_eval fun nk =>
      ((h.brownian_coordinates j k).aemeasurable (s+sampleTime nk)).sub
        ((h.brownian_coordinates j k).aemeasurable s)
  exact tagged_driver_product hm hf (h.fresh_increments s).1 (h.fresh_increments s).2 i

theorem DrivingLaw.tagged_reference_law {d N : ℕ} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (i : Fin N) :
    letI : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    HasLaw (fun w => (((fun r => D.shuffle r w),D.singleDriver i w),
      fun j : ↥(Finset.univ.erase i) => D.singleDriver j w))
      ((P.map (fun w => ((fun r => D.shuffle r w),D.singleDriver i w))).prod
        (Measure.pi fun j : ↥(Finset.univ.erase i) => P.map (D.singleDriver j))) P := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  exact tagged_driver_product (.of_eval fun r => (h.uniform_refresh r).aemeasurable)
    (fun j => (h.initial_law j).aemeasurable.prodMk (h.sampledNoise_aemeasurable j))
    h.singleDrivers_indep_refresh.symm h.independent_singleDrivers i

end RBMProof
