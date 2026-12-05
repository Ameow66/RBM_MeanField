module

public import RBMProof.TransitionFlux

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem split_Ioc_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) {f : ℝ → V} (hi : IntegrableOn f (Ioc s v)) :
    (∫ t in Ioc s v, f t) = (∫ t in Ioc s u, f t)+(∫ t in Ioc u v, f t) := by
  have hd : Disjoint (Ioc s u) (Ioc u v) := disjoint_left.2 fun _ h h' => h'.1.not_ge h.2
  rw [← Ioc_union_Ioc_eq_Ioc hsu huv,setIntegral_union hd measurableSet_Ioc]
  · exact hi.mono_set fun _ h => ⟨h.1,h.2.trans huv⟩
  · exact hi.mono_set fun _ h => ⟨hsu.trans_lt h.1,h.2⟩

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.physicalRestart (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0) : Paths (n+1) (S.N k) (S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  fun t w i => S.referenceMap k s t (sys.particle s w i,sys.inputs.futureNoise s i w)

theorem SequenceData.reference_map_drift_integrable (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s a b : ℝ) (z : SingleDriver (n+1)) :
    IntegrableOn (fun v => S.referenceField k v (S.referenceMap k s v z)) (Ioc a b) := by
  obtain ⟨B,hB,hb⟩ := S.referenceField_bounded hK
  have hY := (S.measurable_referenceMap hK k s).comp (measurable_id.prodMk (measurable_const (a := z)))
  exact (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
    ((S.referenceField_measurable hK k).comp (measurable_id.prodMk hY)).aestronglyMeasurable
    (ae_of_all _ fun v => hb k v _)

theorem SequenceData.restart_increments (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0) :
    letI := S.measurableSpace k
    let sys := S.system k
    ∀ᵐ w ∂S.P k, ∀ i (x : Space (n+1)),
      let Y := fun t => S.referenceMap k s t (x,sys.inputs.futureNoise s i w)
      Y s = x ∧ ∀ u v : ℝ, (s:ℝ) ≤ u → u ≤ v →
      Y v = Y u+(∫ t in Ioc u v, S.referenceField k t (Y t))+
        sqrt (2*σ) • (sys.inputs.brownian i v w-sys.inputs.brownian i u w) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  obtain ⟨B,L,hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  filter_upwards [sys.law.sampled_future_eq s] with w hw
  intro i x
  let z := (x,sys.inputs.futureNoise s i w)
  let Y := fun t => S.referenceMap k s t z
  let g := fun t => S.referenceField k t (Y t)
  have he (t : ℝ) (ht : (s:ℝ) ≤ t) : Y t = x+sqrt (2*σ) • (sys.inputs.brownian i t w-
      sys.inputs.brownian i s w)+∫ v in Ioc (s:ℝ) t, g v := by
    have h := hb.solution_equation (measurable_referenceSignal (n+1) σ s) (s:ℝ) t z
    change Y t = x+sqrt (2*σ) • sampledBrownian (sys.inputs.futureNoise s i w) (t-s)+_ at h
    rwa [hw i t ht] at h
  refine ⟨by simpa using he s le_rfl,?_⟩
  intro u v hsu huv
  change Y v = Y u+(∫ t in Ioc u v, g t)+_
  rw [he v (hsu.trans huv),he u hsu,split_Ioc_integral hsu huv (S.reference_map_drift_integrable hK k s s v z)]
  simp only [smul_sub]
  abel

theorem SequenceData.particle_increments (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    let sys := S.system k
    let G := S.χ.force K ((S.N k:ℝ)^(-β))
    ∀ᵐ w ∂S.P k, ∀ i (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ T →
      sys.particle v w i = sys.particle u w i+
        (∫ t in Ioc u v, batchForce sys.layout sys.inputs (S.τ k) G sys.particle t w i)+
        sqrt (2*σ) • (sys.inputs.brownian i v w-sys.inputs.brownian i u w) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  filter_upwards [sys.equations,sys.drift_integrable] with w he hi
  intro i u v hu huv hv
  rw [(he i v ⟨hu.trans huv,hv⟩).1,(he i u ⟨hu,huv.trans hv⟩).1,
    split_Ioc_integral hu huv ((hi i).1.mono_set (fun _ h => ⟨h.1,h.2.trans hv⟩)),smul_sub]
  abel

theorem SequenceData.particle_restart_error (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (_hs : (s:ℝ) ≤ T) :
    letI := S.measurableSpace k
    let sys := S.system k
    let G := S.χ.force K ((S.N k:ℝ)^(-β))
    let Z := S.physicalRestart k s
    ∀ᵐ w ∂S.P k, ∀ i (t : ℝ), t ∈ Icc (s:ℝ) T →
      sys.particle t w i-Z t w i = ∫ v in Ioc (s:ℝ) t,
        batchForce sys.layout sys.inputs (S.τ k) G sys.particle v w i - S.referenceField k v (Z v w i) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  filter_upwards [S.restart_increments hK k s,S.particle_increments k,sys.drift_integrable] with w hZ hX hI
  intro i t ht
  have h := hZ i (sys.particle s w i)
  have hz := h.2 s t le_rfl ht.1
  rw [h.1] at hz
  have hsub : Ioc (s:ℝ) t ⊆ Ioc 0 T := fun _ hv => ⟨s.coe_nonneg.trans_lt hv.1,hv.2.trans ht.2⟩
  unfold SequenceData.physicalRestart
  rw [integral_sub ((hI i).1.mono_set hsub)
    (S.reference_map_drift_integrable hK k s s t (sys.particle s w i,sys.inputs.futureNoise s i w)),hX i s t s.coe_nonneg ht.1 ht.2]
  change _ - S.referenceMap k s t _ = _
  dsimp only [sys] at hz ⊢
  rw [hz]
  abel

theorem SequenceData.restart_cocycle (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s u : ℝ≥0} (hsu : s ≤ u) (hu : (u:ℝ) ≤ T) :
    letI := S.measurableSpace k
    let Z := (S.system k).inputs.futureNoise
    ∀ᵐ w ∂S.P k, ∀ i x v, v ∈ Icc (u:ℝ) T →
      S.referenceMap k s v (x,Z s i w) = S.referenceMap k u v (S.referenceMap k s u (x,Z s i w),Z u i w) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  obtain ⟨B,L,hb⟩ := S.reference_fixedDrift hK k Unit
  filter_upwards [S.restart_increments hK k s,S.restart_increments hK k u] with w hs' hu'
  intro i x
  let z := (x,sys.inputs.futureNoise s i w)
  let Y := fun v => S.referenceMap k s v z
  let z' := (Y u,sys.inputs.futureNoise u i w)
  let Y' := fun v => S.referenceMap k u v z'
  let W := fun v => Y u+sqrt (2*σ) • (sys.inputs.brownian i v w-sys.inputs.brownian i u w)
  apply additive_unique_on (B := B) (L := L) (W := W) (Y := Y) (Y' := Y') (b := S.referenceField k) hu
    hb.size_nonneg hb.slope_nonneg (fun v _ x => hb.size v () x) (fun v _ x y => hb.slope v () x y)
    (S.reference_map_drift_integrable hK k s u T z) (S.reference_map_drift_integrable hK k u u T z')
  · intro v hv
    exact ((hs' i x).2 u v hsu hv.1).trans (add_right_comm ..)
  · intro v hv
    have h := hu' i (Y u)
    have h' := h.2 u v le_rfl hv.1
    rw [h.1] at h'
    exact h'.trans (add_right_comm ..)

theorem SequenceData.short_flow_control (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ (l : ℝ → ℝ) (H : ℝ), 0 < H ∧ IntegrableOn l (Ioc 0 T) ∧ (∀ t ∈ Ioc 0 T, 0 ≤ l t) ∧
      (∀ k t, t ∈ Ioc 0 T → ∀ x y, ‖S.referenceField k t x-S.referenceField k t y‖ ≤ l t*‖x-y‖) ∧
      ∀ k (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → t-s ≤ H →
      (∫ v in Ioc s t, l v) ≤ 1/2 ∧ ∀ x y z v, v ∈ Icc s t →
        ‖S.referenceMap k s v (x,z)-S.referenceMap k s v (y,z)‖ ≤ (1+2*∫ r in Ioc s t, l r)*‖x-y‖ := by
  obtain ⟨C,hC,hli,hl,hf⟩ := S.integrable_drift_slope hK hσ hT
  let l (v : ℝ) := C*(1+v^(-(1/4:ℝ)))
  obtain ⟨h,hh,hsmall⟩ := small_lipschitz_integral hT.le hli
  have hfield k v (hv : v ∈ Ioc 0 T) x y : ‖S.referenceField k v x-S.referenceField k v y‖ ≤ l v*‖x-y‖ := by
    simpa [SequenceData.referenceField,show v ∈ Icc 0 T from ⟨hv.1.le,hv.2⟩,l] using hf k v hv x y
  refine ⟨l,h/2,half_pos hh,hli,hl,hfield,?_⟩
  intro k s t hs hst ht hlen
  have hhalf := hsmall s t hs hst ht (hlen.trans_lt (half_lt_self hh))
  have hsub : Ioc s t ⊆ Ioc 0 T := fun _ hv => ⟨hs.trans_lt hv.1,hv.2.trans ht⟩
  have hI : IntegrableOn l (Ioc s t) := hli.mono_set hsub
  refine ⟨hhalf,?_⟩
  intro x y z v hv
  apply (S.synchronous_reference hK k hst hI (fun v hv => hl v (hsub hv))
    (fun v hv => hfield k v (hsub hv)) hhalf x y z v hv).2.trans
  have hle : (∫ r in Ioc s v, l r) ≤ ∫ r in Ioc s t, l r := setIntegral_mono_set hI
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => hl r (hsub hr)))
    (Filter.Eventually.of_forall (fun r hr => ⟨hr.1,hr.2.trans hv.2⟩))
  gcongr

end RBMProof
