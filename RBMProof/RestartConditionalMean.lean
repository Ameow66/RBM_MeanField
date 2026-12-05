module

public import RBMProof.TransitionComparison
public import RBMProof.RestartMoments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem vector_test_of_heat_bound {d : ℕ} (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {σ A B : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A)
    {f : Space d → Space d} (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ B) (hi : Integrable f)
    (hs : ∀ e > 0, ∀ z, |heatSmear μ σ e z-heatSmear ν σ e z| ≤ A) :
    ‖(∫ z, f z ∂μ)-(∫ z, f z ∂ν)‖ ≤ A*∫ z, ‖f z‖ := by
  let v := (∫ z, f z ∂μ)-(∫ z, f z ∂ν)
  let L := innerSL ℝ v
  let g (z : Space d) := L (f z)
  have hg : Continuous g := L.continuous.comp hc
  have hsize (z : Space d) : ‖g z‖ ≤ ‖v‖*‖f z‖ := norm_inner_le_norm v (f z)
  have hd := hi.norm.const_mul ‖v‖
  have hgi : Integrable g := hd.mono' hg.aestronglyMeasurable (ae_of_all _ hsize)
  have h := test_difference_of_heat_bound μ ν hσ hg (fun z => (hsize z).trans (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _))) hgi hs
  have hmass := integral_mono hgi.norm hd hsize
  rw [integral_const_mul] at hmass
  have hiQ (Q : Measure (Space d)) [IsProbabilityMeasure Q] : Integrable f Q :=
    (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  change |(∫ z, L (f z) ∂μ)-(∫ z, L (f z) ∂ν)| ≤ _ at h
  rw [L.integral_comp_comm (hiQ μ),L.integral_comp_comm (hiQ ν),← map_sub] at h
  change |inner ℝ v v| ≤ _ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  have hp := h.trans (mul_le_mul_of_nonneg_left hmass hA)
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hz | hpos
  · rw [← hz]; exact mul_nonneg hA (integral_nonneg (fun _ => norm_nonneg _))
  · apply (le_of_mul_le_mul_left (a := ‖v‖) _ hpos)
    linarith only [hp]

theorem SequenceData.restart_mean_shift {n : ℕ} {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (i : Fin (S.N k)) (s t : ℝ≥0),
      s < t → (t:ℝ) ≤ T → (t:ℝ)-s ≤ H → ∀ {R η : ℝ}, 0 < η → η ≤ R → ∀ x x' a a' : Space (n+1),
      letI := S.measurableSpace k
      let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
      let F := S.χ.nearForce K η (forceCutoff R)
      ‖(∫ z, F (a-S.referenceMap k s t (x,z)) ∂Q)-
        (∫ z, F (a'-S.referenceMap k s t (x',z)) ∂Q)‖ ≤
      C*R*((t:ℝ)-s)^(-(((n+1:ℕ):ℝ)+1)/2)*(‖x-x'‖+‖a-a'‖) := by
  obtain ⟨H,hH,C,hC,hinc⟩ := S.short_transition_increment hK hσ hT
  obtain ⟨A,hA,hMass⟩ := hK.nearForce_mass
  refine ⟨H,hH,C*A,mul_nonneg hC.le hA,?_⟩
  intro k i s t hst ht hlen R η hη hR x x' a a'
  let _ := S.measurableSpace k
  let F := S.χ.nearForce K η (forceCutoff R)
  let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
  let μ := S.transition k i s t x
  let ν' := S.transition k i s t x'
  let _ : IsProbabilityMeasure μ := S.transition_probability hK k i s t x
  let _ : IsProbabilityMeasure ν' := S.transition_probability hK k i s t x'
  let b := a-a'
  let G (z : Space (n+1)) := F (a-z)
  obtain ⟨hm,hcut,_,hout⟩ := forceCutoff_properties (d := n+1) (hη.trans_le hR)
  obtain ⟨_,hFI,hFM⟩ := hMass S.χ R η (hη.trans_le hR) hη.le hR (forceCutoff R) hm hcut (fun z hz => hout z hz.le)
  obtain ⟨B,hB,L,hL,hb,hl⟩ := hK.fixed_scale S.χ hη
  have hLip : LipschitzWith (NNReal.mk L hL) (S.χ.force K η) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm,NNReal.coe_mk] using hl x y
  have hθ : Continuous (forceCutoff (d := n+1) R) := by unfold forceCutoff unitCutoff; fun_prop
  have hF : Continuous F := hθ.smul hLip.continuous
  have hG : Continuous G := hF.comp (continuous_const.sub continuous_id)
  have hb' (z : Space (n+1)) : ‖G z‖ ≤ B := by
    dsimp only [G,F,Mollifier.nearForce]
    rw [norm_smul]
    simpa using mul_le_mul (hcut (a-z)) (hb (a-z)) (norm_nonneg _) zero_le_one
  let M := C*(‖x-x'‖+‖b‖)*((t:ℝ)-s)^(-(((n+1:ℕ):ℝ)+1)/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity [sub_pos.mpr (show (s:ℝ) < t from hst)]
  have h := vector_test_of_heat_bound μ (shiftMeasure ν' b) hσ hM hG hb' (hFI.comp_sub_left a)
    (fun e he z => by rw [heatSmear_shift]; exact hinc k i s t hst ht hlen e he x x' b z)
  have he (z : Space (n+1)) : G (b+z) = F (a'-z) := by dsimp only [G,b]; congr 1; abel
  rw [← (shift_law ν' b).integral_comp hG.aestronglyMeasurable] at h
  simp only [Function.comp_apply,he] at h
  have hm' : (∫ z, ‖G z‖) ≤ A*R := by
    change (∫ z, ‖F (a-z)‖) ≤ _
    exact (integral_sub_left_eq_self (fun z => ‖F z‖) volume a).le.trans hFM
  have h₁ := (S.reference_transition_law hK k i s t x).integral_comp hG.aestronglyMeasurable
  have h₂ := (S.reference_transition_law hK k i s t x').integral_comp
    (f := fun z => F (a'-z)) (hF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  change ‖(∫ z, (G ∘ (fun z => S.referenceMap k s t (x,z))) z ∂Q)-
    (∫ z, ((fun u => F (a'-u)) ∘ (fun z => S.referenceMap k s t (x',z))) z ∂Q)‖ ≤ _
  rw [h₁,h₂]
  exact (h.trans (mul_le_mul_of_nonneg_left hm' hM)).trans_eq (by dsimp only [M,b]; ring)

theorem SequenceData.restart_mean_after_lag {n : ℕ} {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (j : Fin (S.N k)) (s t : ℝ≥0),
      (t:ℝ) ≤ T → (t:ℝ)-s ≤ H → ∀ {δ η : ℝ}, 0 < δ → δ ≤ (t:ℝ)-s →
      0 < η → η ≤ δ^((((n+1:ℕ):ℝ)+1)/2) → ∀ x x' a a' : Space (n+1), ∀ w : Fin (n+1) → NoiseSamples,
      letI := S.measurableSpace k
      let Q := (S.P k).map ((S.system k).inputs.futureNoise s j)
      let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
      let Y := S.referenceMap k s t
      ‖(∫ z, F (Y (a,w)-Y (x,z)) ∂Q)-(∫ z, F (Y (a',w)-Y (x',z)) ∂Q)‖ ≤
        C*(‖x-x'‖+2*‖a-a'‖) := by
  obtain ⟨H,hH,C,hC,hmean⟩ := S.restart_mean_shift hK hσ hT
  obtain ⟨L,hL,hli,hl,hf⟩ := S.integrable_drift_slope hK hσ hT
  obtain ⟨h,hh,hh'⟩ := small_lipschitz_integral hT.le hli
  refine ⟨min H (h/2),lt_min hH (half_pos hh),C,hC,?_⟩
  intro k j s t ht hlen δ η hδ hlag hη hR x x' a a' w
  have hst' : (s:ℝ) < t := sub_pos.mp (hδ.trans_le hlag)
  let l (v : ℝ) := L*(1+v^(-(1/4:ℝ)))
  have hsub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 T := fun _ hv => ⟨s.coe_nonneg.trans_lt hv.1,hv.2.trans ht⟩
  have hs := S.synchronous_reference hK k hst'.le (hli.mono_set hsub) (fun v hv => hl v (hsub hv))
    (fun v hv b b' => by
      simpa [SequenceData.referenceField,show v ∈ Icc 0 T from ⟨(hsub hv).1.le,(hsub hv).2⟩] using hf k v (hsub hv) b b')
    (hh' s t s.coe_nonneg hst'.le ht ((hlen.trans (min_le_right ..)).trans_lt (half_lt_self hh))) a a' w t ⟨hst'.le,le_rfl⟩
  let Y := S.referenceMap k s t
  have h := hmean k j s t hst' ht (hlen.trans (min_le_left ..)) hη hR x x' (Y (a,w)) (Y (a',w))
  apply h.trans
  let q := (((n+1:ℕ):ℝ)+1)/2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hw := sub_pos.mpr hst'
  have hfactor : δ^q*((t:ℝ)-s)^(-q) ≤ 1 := by
    rw [Real.rpow_neg hw.le,← div_eq_mul_inv]
    exact (div_le_one (rpow_pos_of_pos hw _)).2 (rpow_le_rpow hδ.le hlag hq)
  rw [show -(((n+1:ℕ):ℝ)+1)/2 = -q by dsimp [q]; ring,mul_assoc C]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left hfactor hC).trans_eq (mul_one C))
    (add_le_add le_rfl hs.1) (by positivity) hC

end RBMProof
