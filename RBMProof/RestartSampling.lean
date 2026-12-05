module

public import RBMProof.ReferenceSampling
public import RBMProof.TransitionLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RBMProof

local instance restartPermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

abbrev RestartStarts (d N : ℕ) := (Configuration d N × Configuration d N) × (ℕ → Equiv.Perm (Fin N))
abbrev TaggedStarts (d N : ℕ) := RestartStarts d N × (Fin d → NoiseSamples)

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.restartStarts (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (w : S.Ω k) : RestartStarts (n+1) (S.N k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  ((sys.particle s w,sys.reference s w),fun r => sys.inputs.shuffle r w)

theorem SequenceData.restart_starts_law (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T) (i : Fin (S.N k)) :
    letI := S.measurableSpace k
    let Z := (S.system k).inputs.futureNoise s
    let H := fun w => (S.restartStarts k s w,Z i w)
    HasLaw (fun w => (H w,fun j : ↥(Finset.univ.erase i) => Z j w))
      (((S.P k).map H).prod (Measure.pi fun j : ↥(Finset.univ.erase i) => (S.P k).map (Z j))) (S.P k) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  let D := sys.inputs
  let F := S.χ.force K ((S.N k:ℝ)^(-β))
  let init (w : BatchDriver (n+1) (S.N k)) : RestartStarts (n+1) (S.N k) :=
    ((batchSolution sys.layout F σ (S.τ k) s w,fun j => S.referenceMap k 0 s (w.1 j)),w.2)
  have hInit : Measurable init := (((S.particle_realization hK k).1.comp (measurable_const.prodMk measurable_id)).prodMk
    (.of_eval fun j => (S.measurable_referenceMap hK k 0).comp
      (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst)))).prodMk measurable_snd
  have hsame : init ∘ D.pastBatchDriver s =ᵐ[S.P k] S.restartStarts k s := by
    filter_upwards [S.past_realizations hK k hs] with w hw
    exact Prod.ext (Prod.ext hw.2.symm (funext fun j => (hw.1 j).symm)) rfl
  have hPast : AEMeasurable (D.pastBatchDriver s) (S.P k) :=
    (AEMeasurable.of_eval fun j => (sys.law.initial_law j).aemeasurable.prodMk
      (.of_eval fun c => .of_eval fun r => (sys.law.brownian_coordinates j c).aemeasurable (min (sampleTime r) s))).prodMk
      (.of_eval fun r => (sys.law.uniform_refresh r).aemeasurable)
  have hme := (hInit.comp_aemeasurable hPast).congr hsame
  have h := sys.law.fresh_increments s
  exact tagged_driver_product hme (sys.law.futureNoise_aemeasurable s)
    ((h.1.comp hInit measurable_id).congr hsame (Filter.EventuallyEq.rfl)) h.2 i

def centeredPartner {A E : Type*} [MeasurableSpace E] (Q : Measure E)
    (f : ℝ × (A × E) → ℝ) (q : ℝ × (A × E)) :=
  f q-∫ z, f (q.1,q.2.1,z) ∂Q

theorem measurable_centeredPartner {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (Q : Measure E) [IsProbabilityMeasure Q] {f : ℝ × (A × E) → ℝ} (hf : Measurable f) :
    Measurable (centeredPartner Q f) := by
  have hm : Measurable (fun q : (ℝ × A) × E => f (q.1.1,q.1.2,q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hf.sub (hm.stronglyMeasurable.integral_prod_right'.measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem centered_moments {E : Type*} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]
    {f : E → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ B) :
    let m := ∫ z, f z ∂Q
    (∀ z, |f z-m| ≤ 2*B) ∧ (∫ z, f z-m ∂Q) = 0 ∧
      (∫ z, (f z-m)^2 ∂Q) ≤ ∫ z, (f z)^2 ∂Q := by
  let m := ∫ z, f z ∂Q
  have hi : Integrable f Q := (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hm : ‖m‖ ≤ B := (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ hb)).trans_eq (by simp)
  have hi₂ : Integrable (fun z => (f z)^2) Q := (integrable_const (B^2)).mono'
    (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _)
  refine ⟨fun z => (norm_sub_le (f z) m).trans (by linarith only [hb z,hm,Real.norm_eq_abs (f z)]),
    by rw [integral_sub hi (integrable_const _ )]; simp,?_⟩
  change (∫ z, (f z-m)^2 ∂Q) ≤ _
  simp_rw [show ∀ z, (f z-m)^2 = (f z)^2-f z*(2*m)+m^2 by intro z; ring]
  have his : Integrable (fun z => (f z)^2-f z*(2*m)) Q := hi₂.sub (hi.mul_const _)
  rw [integral_add his (integrable_const (m^2)),integral_sub hi₂ (hi.mul_const (2*m)),
    integral_mul_const,integral_const,probReal_univ,one_smul]
  change _ - m*(2*m)+m^2 ≤ _
  nlinarith only [sq_nonneg m]

theorem SequenceData.restart_endpoint_tail (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T)
    (i : Fin (S.N k)) {J : Set ℝ} (hJ : MeasurableSet J)
    (f : ↥(Finset.univ.erase i) → ℝ × (TaggedStarts (n+1) (S.N k) × (Fin (n+1) → NoiseSamples)) → ℝ)
    (hf : ∀ j, Measurable (f j)) {B V bound x : ℝ} (hB : 0 < B) (hV : 0 < V) (ha : 0 < bound) (hx : 0 < x)
    (hb : ∀ j t a z, |f j (t,a,z)| ≤ B)
    (hv : letI := S.measurableSpace k
      ∀ (j : ↥(Finset.univ.erase i)) t, t ∈ Ioc 0 T ∩ J → ∀ a, (∫ z, (f j (t,a,z))^2 ∂(S.P k).map ((S.system k).inputs.futureNoise s j)) ≤ V) :
    letI := S.measurableSpace k
    let sys := S.system k
    let Z := sys.inputs.futureNoise s
    let H := fun w => (S.restartStarts k s w,Z i w)
    let Q := fun j : ↥(Finset.univ.erase i) => (S.P k).map (Z j)
    let g := fun j => centeredPartner (Q j) (f j)
    (S.P k).real {w | (∀ j : ↥(Finset.univ.erase i), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ bound) ∧
      2*Real.sqrt ((V*bound*T)*x)+(2*B*bound)*x ≤ |endpointSum sys.layout (fun a => a.1.2) T (S.τ k) i J g
        (H w,fun j => Z j w)|} ≤ 2*Real.exp (-x) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let Z := sys.inputs.futureNoise s
  let H := fun w => (S.restartStarts k s w,Z i w)
  let Q := fun j : ↥(Finset.univ.erase i) => (S.P k).map (Z j)
  let _ (j : ↥(Finset.univ.erase i)) : IsProbabilityMeasure (Q j) :=
    (hasLaw_map (sys.law.futureNoise_aemeasurable s j)).isProbabilityMeasure_iff.1 inferInstance
  have law := S.restart_starts_law hK k hs i
  have hμ : IsProbabilityMeasure ((S.P k).map H) := (hasLaw_map
    (measurable_fst.comp_aemeasurable law.aemeasurable)).isProbabilityMeasure_iff.1 inferInstance
  let _ := hμ
  have hm j t (a : TaggedStarts (n+1) (S.N k)) := centered_moments (Q j)
    ((hf j).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (hb j t a)
  exact endpoint_tail sys.layout (S.admissible k).1 ((S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2)
    (S.admissible k).2.2.2.1 i hJ law (schedule := fun a => a.1.2) (measurable_snd.comp measurable_fst)
    (fun j => measurable_centeredPartner (Q j) (hf j)) (mul_pos (by norm_num) hB) hV ha hx
    (fun j t a z => (hm j t a).1 z) (fun j t _ a => (hm j t a).2.1)
    (fun j t ht a => (hm j t a).2.2.trans (hv j t ht a))

end RBMProof
