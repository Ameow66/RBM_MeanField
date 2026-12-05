module

public import RBMProof.ReferenceObservable
public import RBMProof.BatchIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.occupationGood (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (bound : ℝ) : Set (S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  {w | ∀ i (j : ↥(Finset.univ.erase i)), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ bound}

def SequenceData.referenceBatchError (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    (g : Space (n+1) → ℝ) (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  batchScalar sys.layout (sys.inputs.shuffle ⌊t/S.τ k⌋₊ w) i
    (fun j => S.referenceCentered k g (t,sys.reference t w i,sys.reference t w j))

theorem SequenceData.referenceCentered_bound (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) (i : Fin (S.N k)) {g : Space (n+1) → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, |g z| ≤ B) (t : ℝ) (a z : Space (n+1)) : |S.referenceCentered k g (t,a,z)| ≤ 2*B := by
  let _ := S.measurableSpace k
  by_cases ht : t ∈ Icc 0 T
  · let sys := S.system k
    let _ := (sys.marginal i t ht).isProbabilityMeasure_iff.1 (S.probability k)
    obtain ⟨_,_,hu⟩ := S.bounded_marginals
    have h := (centered_moments (densityLaw (sys.density t)) (hg.comp (measurable_const.sub measurable_id))
      (fun y => hb (a-y))).1 z
    rw [(hu k t ht).law_integral] at h
    simpa [SequenceData.referenceCentered,ht,sys,Function.comp_def,smul_eq_mul] using h
  · simpa [SequenceData.referenceCentered,ht] using (hb (a-z)).trans (by linarith : B ≤ 2*B)

theorem SequenceData.reference_block_tail (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {g : Space (n+1) → ℝ} (hg : Measurable g)
    {a b m B V bound x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hm : 0 < m) (hB : 0 < B) (hV : 0 < V) (hbound : 0 < bound) (hx : 0 < x)
    (hb : ∀ z, |g z| ≤ B)
    (hv : letI := S.measurableSpace k
      ∀ t ∈ Ioc a b, ∀ z, (∫ y, (S.system k).density t y*(g (z-y))^2) ≤ V) :
    letI := S.measurableSpace k
    let θ := 2*sqrt ((V*bound*T)*x)+(2*B*bound)*x
    (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ∃ i t, t ∈ Icc a b ∧
      θ+2*B/m ≤ |∫ v in Ioc a t, S.referenceBatchError k g i v w|} ≤
      ((S.N k:ℝ)*(⌊(b-a)*m⌋₊+1:ℕ))*(2*exp (-x)) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let F (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) := ∫ v in Ioc a t, S.referenceBatchError k g i v w
  have hY (w : S.Ω k) (j : Fin (S.N k)) : Measurable (fun t => sys.reference t w j) :=
    (sys.reference_measurable j).comp (measurable_id.prodMk measurable_const)
  have hs (i : Fin (S.N k)) := S.referenceCentered_bound k i hg hB.le hb
  have hmE (i : Fin (S.N k)) (w : S.Ω k) : Measurable (fun t => S.referenceBatchError k g i t w) :=
    measurable_batchScalar_schedule sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) i
      (fun j => (S.measurable_referenceCentered k hg).comp (measurable_id.prodMk ((hY w i).prodMk (hY w j))))
  have hsize (i : Fin (S.N k)) (w : S.Ω k) (t : ℝ) : |S.referenceBatchError k g i t w| ≤ 2*B :=
    batchScalar_bound sys.layout (S.admissible k).1 _ i (fun j _ => hs i t _ _)
  have hI i w : IntegrableOn (fun t => S.referenceBatchError k g i t w) (Ioc a b) :=
    (integrableOn_const (C := 2*B) measure_Ioc_lt_top.ne).mono' (hmE i w).aestronglyMeasurable (ae_of_all _ (hsize i w))
  have hinc (w : S.Ω k) (i : Fin (S.N k)) u (hu : u ∈ Icc a b) v (hv : v ∈ Icc u b) :
      ‖F i v w-F i u w‖ ≤ 2*B*(v-u) := primitive_increment hu.1 hv.1 hv.2 (hI i w) (fun t _ => hsize i w t)
  have hh := all_times_of_grid_tail (P := S.P k) hm (show 0 ≤ 2*B by positivity) (S.occupationGood k bound)
    F (ae_of_all _ hinc) (θ := 2*sqrt ((V*bound*T)*x)+(2*B*bound)*x) (q := 2*exp (-x))
  simp only [Fintype.card_fin] at hh
  apply hh
  intro i j
  let t := a+(j.val:ℝ)/m
  have hle : (j.val:ℝ) ≤ (b-a)*m := (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans
    (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hm.le))
  have ht : t ≤ b := by dsimp [t]; linarith only [(div_le_iff₀ hm).2 hle]
  have hsub : Ioc a t ⊆ Ioc 0 T := fun _ h => ⟨ha.trans_lt h.1,h.2.trans (ht.trans hbT)⟩
  have htail := S.centered_reference_tail hK k i (J := Ioc a t) measurableSet_Ioc hg hB hV hbound hx hb
    (fun v h => hv v ⟨h.2.1,h.2.2.trans ht⟩)
  apply le_trans _ htail
  apply measureReal_mono _ (measure_ne_top (S.P k) _)
  rintro w ⟨hw,hw'⟩
  refine ⟨hw i,?_⟩
  rw [sampledIntegral_eq_batch _ _ _ _ _ i measurableSet_Ioc hsub (S.measurable_referenceCentered k hg)
    (hs i) w (hY w)]
  exact hw'

end RBMProof
