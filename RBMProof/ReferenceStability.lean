module

public import RBMProof.TransitionSmoothing
public import RBMProof.RestartFlow

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped NNReal Topology
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.synchronous_reference (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s t : ℝ} (hst : s ≤ t)
    {l : ℝ → ℝ} (hli : IntegrableOn l (Ioc s t)) (hl : ∀ v ∈ Ioc s t, 0 ≤ l v)
    (hf : ∀ v ∈ Ioc s t, ∀ x y, ‖S.referenceField k v x-S.referenceField k v y‖ ≤ l v*‖x-y‖)
    (hsmall : (∫ v in Ioc s t, l v) ≤ 1/2)
    (x y : Space (n+1)) (z : Fin (n+1) → NoiseSamples) :
    ∀ v ∈ Icc s t, ‖S.referenceMap k s v (x,z)-S.referenceMap k s v (y,z)‖ ≤ 2*‖x-y‖ ∧
      ‖S.referenceMap k s v (x,z)-S.referenceMap k s v (y,z)‖ ≤ (1+2*∫ r in Ioc s v, l r)*‖x-y‖ := by
  let Y (x : Space (n+1)) (v : ℝ) := S.referenceMap k s v (x,z)
  let b (x : Space (n+1)) (v : ℝ) := S.referenceField k v (Y x v)
  obtain ⟨B,L,hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  have hI (x : Space (n+1)) (v : ℝ) : IntegrableOn (b x) (Ioc s v) := by
    have hY := (S.measurable_referenceMap hK k s).comp (measurable_id.prodMk (measurable_const (a := (x,z))))
    exact (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hb.measurable.comp ((measurable_id.prodMk (measurable_const (a := (x,z)))).prodMk hY)).aestronglyMeasurable
      (ae_of_all _ fun r => hb.size r (x,z) _)
  have he (v : ℝ) : Y x v-Y y v = x-y + ∫ r in Ioc s v, b x r-b y r := by
    rw [integral_sub (hI x v) (hI y v)]
    dsimp only [Y]
    rw [show S.referenceMap k s v (x,z) = _ from hb.solution_equation (measurable_referenceSignal _ _ _) s v (x,z),
      show S.referenceMap k s v (y,z) = _ from hb.solution_equation (measurable_referenceSignal _ _ _) s v (y,z)]
    dsimp only [referenceSignal,b,Y,SequenceData.referenceMap]
    abel
  let D := ‖x-y‖
  have hi {v : ℝ} (hv : v ∈ Icc s t) : Ioc s v ⊆ Ioc s t := fun _ h => ⟨h.1,h.2.trans hv.2⟩
  have bound {M : ℝ} (hM : 0 ≤ M) (hprev : ∀ v ∈ Icc s t, ‖Y x v-Y y v‖ ≤ M)
      (v : ℝ) (hv : v ∈ Icc s t) : ‖Y x v-Y y v‖ ≤ D+(∫ r in Ioc s v, l r)*M := by
    rw [he]
    apply (norm_add_le ..).trans
    apply add_le_add le_rfl
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hli.mono_set (hi hv)).mul_const M)
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ fun r hr => (hf r (hi hv hr) _ _).trans (mul_le_mul_of_nonneg_left
      (hprev r ⟨hr.1.le,hr.2.trans hv.2⟩) (hl r (hi hv hr)))
  have half (v : ℝ) (hv : v ∈ Icc s t) : (∫ r in Ioc s v, l r) ≤ 1/2 :=
    (setIntegral_mono_set hli ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hl))
      (Filter.Eventually.of_forall (hi hv))).trans hsmall
  let A := 2*B*(t-s)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hb.size_nonneg) (sub_nonneg.mpr hst)
  have hD : 0 ≤ D := norm_nonneg _
  have iter : ∀ j : ℕ, ∀ v ∈ Icc s t, ‖Y x v-Y y v‖ ≤ 2*D+A*(1/2:ℝ)^j := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have h := norm_integral_le_of_norm_le_const (C := 2*B) (μ := volume.restrict (Ioc s v))
        (f := fun r => b x r-b y r) (ae_of_all _ fun r => (norm_sub_le ..).trans
          (by linarith [hb.size r (x,z) (Y x r),hb.size r (y,z) (Y y r)] : ‖b x r‖+‖b y r‖ ≤ 2*B))
      rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hv.1] at h
      rw [he,pow_zero,mul_one]
      apply (norm_add_le ..).trans
      have hB := hb.size_nonneg
      have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 s) (show 0 ≤ 2*B by positivity)
      change ‖x-y‖+_ ≤ 2*D+2*B*(t-s)
      linarith only [h,h',hD,show ‖x-y‖ = D from rfl]
    | succ j ih =>
      intro v hv
      have hp : 0 ≤ 2*D+A*(1/2:ℝ)^j := by positivity
      have h := bound hp ih v hv
      rw [pow_succ]
      linarith only [h,mul_le_mul_of_nonneg_right (half v hv) hp]
  have htwo (v : ℝ) (hv : v ∈ Icc s t) : ‖Y x v-Y y v‖ ≤ 2*D := by
    have htend := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul A).const_add (2*D)
    simp only [mul_zero,add_zero] at htend
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend (fun j => iter j v hv)
  intro v hv
  refine ⟨htwo v hv,(bound (by positivity) htwo v hv).trans_eq ?_⟩
  dsimp only [D]
  ring

end RBMProof
