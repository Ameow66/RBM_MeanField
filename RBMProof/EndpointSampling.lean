module

public import RBMProof.RestartLaw
public import RBMProof.PartnerSampling

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RBMProof

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
variable {N p : ℕ}
local instance endpointPermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

private theorem product_slice_tail {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure Ω} {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → U × V} (h : HasLaw X (μ.prod ν) P) {S : Set (U × V)} (hm : MeasurableSet S)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ a, ν.real (Prod.mk a ⁻¹' S) ≤ c) :
    P.real (X ⁻¹' S) ≤ c := by
  have he : P.real (X ⁻¹' S) = (μ.prod ν).real S := h.measureReal_eq (p := fun z => z ∈ S) hm
  rw [he,measureReal_def]
  apply (ENNReal.toReal_le_of_le_ofReal hc)
  rw [Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal c ∂μ := lintegral_mono fun a => by
      rw [← ofReal_measureReal (measure_ne_top ν (Prod.mk a ⁻¹' S))]
      exact ENNReal.ofReal_le_ofReal (hb a)
    _ = _ := by simp

def partnerWindow (b : Batches N p) (schedule : A → ℕ → Equiv.Perm (Fin N)) (τ : ℝ)
    (i j : Fin N) (t : ℝ) (a : A) : ℝ :=
  b.partnerIndicator i j (schedule a ⌊t/τ⌋₊)

theorem measurable_partnerWindow (b : Batches N p) {schedule : A → ℕ → Equiv.Perm (Fin N)}
    (hπ : Measurable schedule) (τ : ℝ) (i j : Fin N) :
    Measurable (Function.uncurry (partnerWindow b schedule τ i j)) := by
  have hm : Measurable (fun z : ℕ × (ℕ → Equiv.Perm (Fin N)) => z.2 z.1) :=
    measurable_from_prod_countable_right (fun k => measurable_pi_apply k)
  exact Measurable.of_discrete.comp (hm.comp
    ((Nat.measurable_floor.comp (measurable_fst.div_const τ)).prodMk (hπ.comp measurable_snd)))

def endpointSum (b : Batches N p) (schedule : A → ℕ → Equiv.Perm (Fin N))
    (T τ : ℝ) (i : Fin N) (J : Set ℝ)
    (f : ↥(Finset.univ.erase i) → ℝ × (A × E) → ℝ)
    (z : A × (↥(Finset.univ.erase i) → E)) : ℝ :=
  ∑ j : ↥(Finset.univ.erase i), ((↑(p-1 : ℕ) : ℝ)⁻¹) *
    ∫ t in Ioc 0 T, J.indicator (fun t =>
      partnerWindow b schedule τ i j t z.1 * f j (t,z.1,z.2 j)) t

theorem measurable_endpointSum (b : Batches N p) {schedule : A → ℕ → Equiv.Perm (Fin N)}
    (hπ : Measurable schedule) (T τ : ℝ) (i : Fin N) {J : Set ℝ} (hJ : MeasurableSet J)
    {f : ↥(Finset.univ.erase i) → ℝ × (A × E) → ℝ} (hf : ∀ j, Measurable (f j)) :
    Measurable (endpointSum b schedule T τ i J f) := by
  unfold endpointSum
  apply Finset.measurable_sum
  intro j _
  apply Measurable.const_mul
  let Z := A × (↥(Finset.univ.erase i) → E)
  have h₁ : Measurable (fun q : ℝ × Z => partnerWindow b schedule τ i j q.1 q.2.1) :=
    (measurable_partnerWindow b hπ τ i j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun q : ℝ × Z => f j (q.1,q.2.1,q.2.2 j)) :=
    (hf j).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
  have hi := (h₁.mul h₂).indicator (hJ.preimage (measurable_fst (β := Z)))
  exact hi.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 T)) |>.measurable

private theorem measurable_tail_event {ι Z : Type*} [Countable ι] [MeasurableSpace Z]
    {g : ι → Z → ℝ} (hg : ∀ j, Measurable (g j)) {F : Z → ℝ} (hF : Measurable F) (a c : ℝ) :
    MeasurableSet {z | (∀ j, g j z ≤ a) ∧ c ≤ |F z|} := by
  have hg' : MeasurableSet {z | ∀ j, g j z ≤ a} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hg j) measurable_const
  exact hg'.inter (measurableSet_le measurable_const (continuous_abs.measurable.comp hF))

def partnerTime (b : Batches N p) (schedule : A → ℕ → Equiv.Perm (Fin N))
    (T τ : ℝ) (i j : Fin N) (a : A) : ℝ :=
  (∫ t in Ioc 0 T, partnerWindow b schedule τ i j t a) / ((p-1 : ℕ) : ℝ)

theorem endpoint_tail {P : Measure Ω} (b : Batches N p) (hp : 2 ≤ p) {T τ : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (i : Fin N) {J : Set ℝ} (hJ : MeasurableSet J)
    {H : Ω → A} {Z : ↥(Finset.univ.erase i) → Ω → E}
    {μ : Measure A} [IsProbabilityMeasure μ]
    {Q : ↥(Finset.univ.erase i) → Measure E} [∀ j, IsProbabilityMeasure (Q j)]
    (law : HasLaw (fun w => (H w,fun j => Z j w)) (μ.prod (Measure.pi Q)) P)
    {schedule : A → ℕ → Equiv.Perm (Fin N)} (hπ : Measurable schedule)
    {f : ↥(Finset.univ.erase i) → ℝ × (A × E) → ℝ} (hf : ∀ j, Measurable (f j))
    {B v bound x : ℝ} (hB : 0 < B) (hv : 0 < v) (ha : 0 < bound) (hx : 0 < x)
    (hb : ∀ j t a z, |f j (t,a,z)| ≤ B)
    (hc : ∀ j t, t ∈ Ioc 0 T ∩ J → ∀ a, ∫ z, f j (t,a,z) ∂Q j = 0)
    (hs : ∀ j t, t ∈ Ioc 0 T ∩ J → ∀ a, ∫ z, (f j (t,a,z))^2 ∂Q j ≤ v) :
    P.real {w | (∀ j : ↥(Finset.univ.erase i), partnerTime b schedule T τ i j (H w) ≤ bound) ∧
      2*Real.sqrt ((v*bound*T)*x)+(B*bound)*x ≤ |endpointSum b schedule T τ i J f (H w,fun j => Z j w)|}
      ≤ 2*Real.exp (-x) := by
  let I := ↥(Finset.univ.erase i)
  let S : Set (A × (I → E)) := {z | (∀ j : I, partnerTime b schedule T τ i j z.1 ≤ bound) ∧
    2*Real.sqrt ((v*bound*T)*x)+(B*bound)*x ≤ |endpointSum b schedule T τ i J f z|}
  have htime (j : I) : Measurable (partnerTime b schedule T τ i j) :=
    ((measurable_partnerWindow b hπ τ i j).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 T))).measurable.div_const _
  have hm : MeasurableSet S := measurable_tail_event
    (g := fun (j : I) (z : A × (I → E)) => partnerTime b schedule T τ i j z.1)
    (fun j => (htime j).comp measurable_fst) (measurable_endpointSum b hπ T τ i hJ hf) _ _
  change P.real ((fun w => (H w,fun j => Z j w)) ⁻¹' S) ≤ 2*Real.exp (-x)
  apply product_slice_tail (S := S) law hm (by positivity)
  intro a
  by_cases hg : ∀ j : I, partnerTime b schedule T τ i j a ≤ bound
  · let D : DrivingData 0 N A := ⟨fun _ _ => 0,fun _ _ _ _ => 0,fun r a => schedule a r⟩
    have hsub (j : I) : ∀ᵐ t ∂partnerMeasure b D T τ i j a J, t ∈ Ioc 0 T ∩ J := by
      unfold partnerMeasure
      apply Measure.ae_smul_measure
      have hact : MeasurableSet (activeTimes b D τ i j a) :=
        (Nat.measurable_floor.comp (measurable_id.div_const τ))
          (MeasurableSet.of_discrete (s := {r : ℕ | j.val ∈ b.partners (schedule a r) i}))
      rw [Measure.restrict_restrict (hJ.inter hact)]
      filter_upwards [ae_restrict_mem ((hJ.inter hact).inter measurableSet_Ioc)] with t ht
      exact ⟨ht.2,ht.1.1⟩
    have hprob := sampled_batch_endpoint b D hT hτ hp i a J hJ Q
      (Z := fun j (z : I → E) => z j) (iIndepFun_pi (fun j => (measurable_id (α := E)).aemeasurable))
      (fun j => (measurePreserving_eval Q j).hasLaw)
      (fun j z => f j (z.1,a,z.2))
      (fun j => (hf j).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      hB hv ha (fun j t z => hb j t a z)
      (fun j => (hsub j).mono (fun t ht => hc j t ht a))
      (fun j => (hsub j).mono (fun t ht => hs j t ht a))
      (fun j hj => hg ⟨j,hj⟩) hx
    apply le_trans _ hprob
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    exact hz.2
  · have he : Prod.mk a ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ hz => hg hz.1
    simp [he,(Real.exp_pos (-x)).le]

end RBMProof
