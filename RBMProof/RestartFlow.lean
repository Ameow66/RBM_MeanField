module

public import RBMProof.System
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RBMProof

theorem small_lipschitz_integral {T : ℝ} (hT : 0 ≤ T) {l : ℝ → ℝ}
    (hl : IntegrableOn l (Ioc 0 T)) :
    ∃ h > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t-s < h →
      (∫ v in Ioc s t, l v) ≤ 1/2 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hl
  have hprim := intervalIntegral.continuousOn_primitive_interval' hi
    (show (0:ℝ) ∈ uIcc 0 T by simp [hT])
  rw [uIcc_of_le hT] at hprim
  obtain ⟨h,hh,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hprim) (1/2:ℝ) (by norm_num)
  refine ⟨h,hh,?_⟩
  intro s t hs hst ht hlen
  have hi' (b : ℝ) (hb : b ∈ Icc 0 T) : IntervalIntegrable l volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2
      (hl.mono_set (fun _ hw => ⟨hw.1, hw.2.trans hb.2⟩))
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have hts := hu t ht' s hs' (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)])
  rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left (hi' _ ht') (hi' _ hs'),
    intervalIntegral.integral_of_le hst] at hts
  exact (le_abs_self _).trans hts.le

theorem synchronous_short_block {d : ℕ} {s b D : ℝ} (hsb : s ≤ b)
    {a a' : ℝ → Space d} (ha : ContinuousOn a (Icc s b)) (ha' : ContinuousOn a' (Icc s b))
    (hstart : ‖a s-a' s‖ ≤ D) {l : ℝ → ℝ} (hl : IntegrableOn l (Ioc s b))
    (hnonneg : ∀ v ∈ Ioc s b, 0 ≤ l v) (hsmall : (∫ v in Ioc s b, l v) ≤ 1/2)
    (drift : ℝ → Space d → Space d)
    (hlip : ∀ v ∈ Ioc s b, ∀ x y, ‖drift v x-drift v y‖ ≤ l v*‖x-y‖)
    (heq : ∀ t ∈ Icc s b, a t-a' t = a s-a' s + ∫ v in Ioc s t, drift v (a v)-drift v (a' v)) :
    ∀ t ∈ Icc s b, ‖a t-a' t‖ ≤ 2*D := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hsb) (ha.sub ha').norm
  have hm (t : ℝ) (ht : t ∈ Icc s b) : ‖a t-a' t‖ ≤ ‖a u-a' u‖ := isMaxOn_iff.mp hmax t ht
  have hsub : Ioc s u ⊆ Ioc s b := fun v hv => ⟨hv.1, hv.2.trans hu.2⟩
  have hcoeff : (∫ v in Ioc s u, l v) ≤ 1/2 := by
    refine (setIntegral_mono_set hl ?_ (Filter.Eventually.of_forall hsub)).trans hsmall
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnonneg)
  have hbound : ‖∫ v in Ioc s u, drift v (a v)-drift v (a' v)‖ ≤
      (∫ v in Ioc s u, l v)*‖a u-a' u‖ := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hl.mono_set hsub).mul_const _)
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    refine ae_of_all _ fun v hv => ?_
    exact (hlip v (hsub hv) _ _).trans (mul_le_mul_of_nonneg_left
      (hm v ⟨hv.1.le, (hsub hv).2⟩) (hnonneg v (hsub hv)))
  have hpeak := calc
    ‖a u-a' u‖ = _ := congrArg norm (heq u hu)
    _ ≤ _ := norm_add_le _ _
    _ ≤ D+(1/2)*‖a u-a' u‖ := add_le_add hstart
      (hbound.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)))
  intro t ht
  exact (hm t ht).trans (by linarith)

end RBMProof
