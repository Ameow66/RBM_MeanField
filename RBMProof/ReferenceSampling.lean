module

public import RBMProof.EndpointSampling

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RBMProof

variable {d n N p : ℕ} {Ω : Type*}
local instance referencePermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

def sampledIntegral (b : Batches N p) (D : DrivingData d N Ω) (T τ : ℝ)
    (Y : Paths d N Ω) (i : Fin N) (J : Set ℝ)
    (g : ℝ × (Space d × Space d) → ℝ) (w : Ω) : ℝ :=
  ∑ j : ↥(Finset.univ.erase i), ((↑(p-1 : ℕ) : ℝ)⁻¹) * ∫ t in Ioc 0 T,
    J.indicator (fun t => b.partnerIndicator i j (D.shuffle ⌊t/τ⌋₊ w) *
      g (t,Y t w i,Y t w j)) t

variable {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.referenceMap_law (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    letI := S.measurableSpace k
    let sys := S.system k
    HasLaw (S.referenceMap k 0 t) (densityLaw (sys.density t)) ((S.P k).map (sys.inputs.singleDriver i)) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  have hD := (sys.law.initial_law i).aemeasurable.prodMk (sys.law.sampledNoise_aemeasurable i)
  have hD' : AEMeasurable (sys.inputs.singleDriver i) (S.P k) := hD
  have hm : Measurable (S.referenceMap k 0 t) :=
    (S.measurable_referenceMap hK k 0).comp (measurable_const.prodMk measurable_id)
  apply HasLaw.comp_of_hasLaw_comp hm.aemeasurable (hasLaw_map hD') HasLaw.id
  exact (sys.marginal i t ht).congr ((S.reference_realization hK k).mono (fun w hw => (hw i t ht).symm))

theorem SequenceData.reference_endpoint_tail (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) {J : Set ℝ} (hJ : MeasurableSet J)
    (g : ℝ × (Space (n+1) × Space (n+1)) → ℝ) (hm : Measurable g)
    {B v bound x : ℝ} (hB : 0 < B) (hv : 0 < v) (ha : 0 < bound) (hx : 0 < x)
    (hb : ∀ t a z, |g (t,a,z)| ≤ B)
    (hc : letI := S.measurableSpace k
      ∀ t ∈ Ioc 0 T ∩ J, ∀ a, ∫ z, g (t,a,z) ∂densityLaw ((S.system k).density t) = 0)
    (hs : letI := S.measurableSpace k
      ∀ t ∈ Ioc 0 T ∩ J, ∀ a, ∫ z, (g (t,a,z))^2 ∂densityLaw ((S.system k).density t) ≤ v) :
    letI := S.measurableSpace k
    let sys := S.system k
    (S.P k).real {w | (∀ j : ↥(Finset.univ.erase i), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ bound) ∧
      2*Real.sqrt ((v*bound*T)*x)+(B*bound)*x ≤ |sampledIntegral sys.layout sys.inputs T (S.τ k)
        sys.reference i J g w|} ≤ 2*Real.exp (-x) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let D := sys.inputs
  let E := SingleDriver (n+1)
  let A := (ℕ → Equiv.Perm (Fin (S.N k))) × E
  let I := ↥(Finset.univ.erase i)
  let H (w : S.Ω k) : A := (fun r => D.shuffle r w,D.singleDriver i w)
  let Q (j : I) := (S.P k).map (D.singleDriver j)
  let Z (j : I) := D.singleDriver j
  have hmD (j : Fin (S.N k)) : AEMeasurable (D.singleDriver j) (S.P k) :=
    (sys.law.initial_law j).aemeasurable.prodMk (sys.law.sampledNoise_aemeasurable j)
  have hmH : AEMeasurable H (S.P k) :=
    (AEMeasurable.of_eval (fun r => (sys.law.uniform_refresh r).aemeasurable)).prodMk (hmD i)
  let _ : IsProbabilityMeasure ((S.P k).map H) := (hasLaw_map hmH).isProbabilityMeasure_iff.1 inferInstance
  let _ (j : I) : IsProbabilityMeasure (Q j) := (hasLaw_map (hmD j)).isProbabilityMeasure_iff.1 inferInstance
  let Y := S.referenceMap k 0
  let f (_ : I) (q : ℝ × (A × E)) := g (q.1,Y q.1 q.2.1.2,Y q.1 q.2.2)
  have hY := S.measurable_referenceMap hK k 0
  have hf (j : I) : Measurable (f j) := hm.comp (measurable_fst.prodMk
    ((hY.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk
     (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  have hmSlice (t : ℝ) (a : Space (n+1)) : Measurable (fun z => g (t,a,z)) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hr := endpoint_tail sys.layout (S.admissible k).1
    ((S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2) (S.admissible k).2.2.2.1 i hJ
    (H := H) (Z := Z) (μ := (S.P k).map H) (Q := Q) (sys.law.tagged_reference_law i)
    (schedule := Prod.fst) measurable_fst hf hB hv ha hx (fun _ t a z => hb t _ _)
    (fun j t ht a => ((S.referenceMap_law hK k j ⟨ht.1.1.le,ht.1.2⟩).integral_comp
      (hmSlice t (Y t a.2)).aestronglyMeasurable).trans (hc t ht _))
    (fun j t ht a => ((S.referenceMap_law hK k j ⟨ht.1.1.le,ht.1.2⟩).integral_comp
      (((hmSlice t (Y t a.2)).pow_const 2).aestronglyMeasurable)).le.trans (hs t ht _))
  apply le_trans _ hr
  apply le_of_eq
  apply measureReal_congr
  filter_upwards [S.reference_realization hK k] with w hw
  have he : sampledIntegral sys.layout D T (S.τ k) sys.reference i J g w =
      endpointSum sys.layout Prod.fst T (S.τ k) i J f (H w,fun j => Z j w) := by
    unfold sampledIntegral endpointSum
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    by_cases hj : t ∈ J
    · simp only [Set.indicator_of_mem hj]
      change _ * g (t,(S.system k).reference t w i,(S.system k).reference t w j) = _
      rw [hw i t ⟨ht.1.le,ht.2⟩,hw j t ⟨ht.1.le,ht.2⟩]
      rfl
    · simp [Set.indicator_of_notMem hj]
  change (_ ∧ _ ≤ |sampledIntegral sys.layout D T (S.τ k) sys.reference i J g w|) ↔ _
  rw [he]
  rfl

end RBMProof
