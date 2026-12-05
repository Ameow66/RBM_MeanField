module

public import RBMProof.FreeTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace RBMProof

theorem transported_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {s t : ℝ} (hst : s ≤ t) (W Y b : ℝ → E) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ v, ‖b v‖ ≤ B) (hi : Measurable b)
    (heq : ∀ v ∈ Icc s t, Y v = W v + ∫ r in Ioc s v, b r)
    (φ : E → ℝ) (hd : Differentiable ℝ φ) {L : ℝ≥0} (hL : LipschitzWith L φ) :
    φ (Y t) = φ (W t) + ∫ v in Ioc s t, fderiv ℝ φ (Y v + (W t-W v)) (b v) := by
  let F (v : ℝ) := W t+∫ r in s..v, b r
  have hI (u v : ℝ) : IntervalIntegrable b volume u v := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := B) (by simp)).mono' hi.aestronglyMeasurable (ae_of_all _ hb)
  have hLip : LipschitzOnWith (NNReal.mk B hB) F (uIcc s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [dist_eq_norm,Real.dist_eq]
    change ‖(W t+∫ r in s..x, b r)-(W t+∫ r in s..y, b r)‖ ≤ B*|x-y|
    rw [add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left (hI s x) (hI s y)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hb v)
  have hAC := hL.comp_absolutelyContinuousOnInterval hLip.absolutelyContinuousOnInterval
  have hF (v : ℝ) (hv : v ∈ Icc s t) : F v = Y v+(W t-W v) := by
    rw [heq v hv]
    dsimp [F]
    rw [intervalIntegral.integral_of_le hv.1]
    abel
  have hD : ∀ᵐ v ∂volume.restrict (Ioc s t),
      deriv (φ ∘ F) v = fderiv ℝ φ (Y v+(W t-W v)) (b v) := by
    filter_upwards [ae_restrict_of_ae ((hI s t).ae_hasDerivAt_integral),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with v hv hvm
    have hvC : v ∈ Icc s t := ⟨hvm.1.le,hvm.2⟩
    have hp := hv (uIcc_of_le hst ▸ hvC) s (left_mem_uIcc)
    have hdF : HasDerivAt F (b v) v := by simpa [F] using hp.const_add (W t)
    rw [← hF v hvC]
    exact ((hd (F v)).hasFDerivAt.comp_hasDerivAt v hdF).deriv
  have h := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst,integral_congr_ae hD] at h
  have hstart : F s = W t := by simp [F]
  have hend : F t = Y t := by simp [hF t ⟨hst,le_rfl⟩]
  simp only [Function.comp_apply,hstart,hend] at h
  linarith

theorem SequenceData.transported_reference {n : ℕ} {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) {s t : ℝ} (hst : s ≤ t) (z : SingleDriver (n+1)) (φ : Space (n+1) → ℝ)
    (hd : Differentiable ℝ φ) {L : ℝ≥0} (hL : LipschitzWith L φ) :
    let Y := fun v => S.referenceMap k s v z
    let W := fun v => referenceSignal σ s v z
    φ (Y t) = φ (W t) + ∫ v in Ioc s t,
      fderiv ℝ φ (Y v+(W t-W v)) (S.referenceField k v (Y v)) := by
  obtain ⟨B,L',hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  have hY := (S.measurable_referenceMap hK k s).comp (measurable_id.prodMk (measurable_const (a := z)))
  exact transported_test hst (fun v => referenceSignal σ s v z) (fun v => S.referenceMap k s v z)
    (fun v => S.referenceField k v (S.referenceMap k s v z)) hb.size_nonneg (fun v => hb.size v z _)
    (hb.measurable.comp ((measurable_id.prodMk (measurable_const (a := z))).prodMk hY))
    (fun v _ => hb.solution_equation (measurable_referenceSignal _ _ _) s v z) φ hd hL

end RBMProof
