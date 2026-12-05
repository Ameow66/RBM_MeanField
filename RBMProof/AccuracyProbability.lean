module

public import RBMProof.AccuracyEvent
public import RBMProof.RestartMean

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
namespace RBMProof

theorem SequenceData.critical_accuracy_probability {n : ℕ} (hn : 1 ≤ n) {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (hσ : 0 < σ) (hT : 0 < T) (hβ : 0 < β) (hcut : β < min 1 (ρ+ν)/((n:ℝ)+1))
    {q γ : ℝ} (hq : q < (min 1 (ρ+ν)-((n:ℝ)-1)*β)/2) (hγ : 0 < γ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop,
      letI := S.measurableSpace k
      let N := S.N k
      (S.P k).real {w | ¬S.criticalAccuracy k (proofStep N) ((N:ℝ)^(-β))
        (proofRadius (n+1) N) ((N:ℝ)^(-q)) w} ≤ C*(N:ℝ)^(-γ) := by
  obtain ⟨A,hA,hocc⟩ := S.occupation_scale hγ
  obtain ⟨H,hH,Br,hBr,Vr,hVr,hr⟩ := S.all_restart_blocks hn hK hσ
  obtain ⟨Bf,hBf,Vf,hVf,hf⟩ := S.reference_force_bounds hn hK
  obtain ⟨Cs,hCs,hsl⟩ := S.reference_slope_bounds
  let C := 2+2*Bf+Vf+Cs+Br+Vr
  have hC : 0 < C := by dsimp [C]; positivity
  let ω := min 1 (ρ+ν)
  let J := γ+4
  have hJ : 0 < J := by dsimp [J]; linarith
  have hbudget := critical_thresholds hn (min_le_left (1:ℝ) (ρ+ν)) hβ hcut hq hC hA hT hJ
  let d := n+1
  let M := (2*(d:ℝ)+2)*(2*(T+1)^2)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨1+M,by positivity,?_⟩
  filter_upwards [hocc,S.grows.eventually hbudget,S.grows.eventually (block_tail_polynomial hT hγ),
    S.grows.eventually (restart_scales d hβ (half_pos hH)),S.grows.eventually (eventually_ge_atTop (1:ℕ))]
    with k hocc hbudget hfactor hrad hN
  let _ := S.measurableSpace k
  let _ := S.probability k
  let z := (S.N k:ℝ)
  let l := proofLog (S.N k)
  let δ := proofStep (S.N k)
  let η := z^(-β)
  let R := proofRadius d (S.N k)
  let bound := A*l*z^(-ω)
  let x := J*l
  let ε := z^(-q)
  let good := S.occupationGood k bound
  let factor := blockTailFactor (S.N k) T δ (z^2) x
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' := zero_lt_one.trans_le hz
  have hl : 1 ≤ l := by dsimp [l,proofLog]; rw [log_mul (exp_pos _).ne' hz'.ne',log_exp]; linarith [log_nonneg hz]
  have hδ : 0 < δ := hrad.1
  have hηR : η ≤ R := hrad.2.2
  have hlen : 2*δ ≤ H := by have hh : δ < H/2 := hrad.2.1; linarith
  have hδ₁ : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  have hR : 0 < R := rpow_pos_of_pos hδ _
  have hR₁ : R ≤ 1 := rpow_le_one hδ.le hδ₁ (by dsimp only [d]; positivity)
  have hη : 0 < η := rpow_pos_of_pos hz' _
  have hη₁ := hηR.trans hR₁
  have hbound : 0 < bound := by dsimp [bound]; positivity [zero_lt_one.trans_le hl]
  have hx : 0 < x := mul_pos hJ (zero_lt_one.trans_le hl)
  have hm : 0 < z^2 := sq_pos_of_pos hz'
  let fs := forceSecondScale n η
  let drift := δ^(-(d:ℝ)/2)
  have hfs : 0 ≤ fs := forceSecondScale_nonneg n hη hη₁
  have hdrift : 1 ≤ drift := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ₁
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hfmax : concentrationThreshold (C*(1+drift*fs)) (C/η^n) bound T x (z^2) ≤ ε := hbudget.1
  have hsmax : concentrationThreshold (C*(1+(η^d)⁻¹)) (C/η^d) bound T x (z^2) ≤ δ := hbudget.2
  have hF (c : Fin d) : (S.P k).real {w | w ∈ good ∧ ¬S.referenceAccurate k (fun y => S.χ.force K η y c) δ ε w} ≤ factor := by
    let g (y : Space d) := S.χ.force K η y c
    have hmg : Measurable g := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp (S.χ.measurable_force hK.measurable η)
    obtain ⟨hb,hv⟩ := hf η hη hη₁ g (fun y => PiLp.norm_apply_le (S.χ.force K η y) c)
    apply S.all_reference_blocks hK k hmg hδ hm (div_pos hBf (pow_pos hη _)) (mul_pos hVf (by positivity)) hbound hx hb (hv k)
    apply (concentrationThreshold_mono (V' := C*(1+drift*fs)) (B' := C/η^n) ?_ ?_ hbound.le hT.le hx.le hm.le).trans hfmax
    · apply mul_le_mul (by dsimp [C]; linarith) (add_le_add le_rfl (le_mul_of_one_le_left hfs hdrift)) (by positivity) hC.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hη.le _)
  obtain ⟨hmθ,hθ,_,_⟩ := forceCutoff_properties (d := d) hR
  have hG (c : Fin d) : (S.P k).real {w | w ∈ good ∧ ¬S.restartAccurate k
      (fun y => S.χ.nearForce K η (forceCutoff R) y c) δ ε w} ≤ factor := by
    have hmg := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp
      (hmθ.smul (S.χ.measurable_force hK.measurable η))
    apply hr k hδ hlen hη hη₁ hm (forceCutoff R) hmθ hθ _ hmg
      (fun y => PiLp.norm_apply_le (S.χ.nearForce K η (forceCutoff R) y) c) hbound hx
    exact (concentrationThreshold_mono (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : Vr ≤ C) (by positivity))
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith : Br ≤ C) (pow_nonneg hη.le n)) hbound.le hT.le hx.le hm.le).trans hfmax
  have hS (a : ℝ) (ha : a ∈ ({η,R} : Set ℝ)) :
      (S.P k).real {w | w ∈ good ∧ ¬S.referenceAccurate k (cappedPower a d) δ δ w} ≤ factor := by
    have ha' : η ≤ a ∧ a ≤ 1 := by
      rcases (show a = η ∨ a = R by simpa using ha) with rfl | rfl
      · exact ⟨le_rfl,hη₁⟩
      · exact ⟨hηR,hR₁⟩
    have hap := hη.trans_le ha'.1
    obtain ⟨hb,hv⟩ := hsl a hap ha'.2
    have hmg : Measurable (cappedPower (d := d) a d) := by unfold cappedPower; fun_prop
    have hv' : 0 < Cs*(1+(a^d)⁻¹) := by positivity
    apply S.all_reference_blocks hK k hmg hδ hm (inv_pos.mpr (pow_pos hap d)) hv' hbound hx hb
      (fun t ht z => (hv k t ht z).2)
    have hinv := inv_anti₀ (pow_pos hη d) (pow_le_pow_left₀ hη.le ha'.1 d)
    apply (concentrationThreshold_mono (V' := C*(1+(η^d)⁻¹)) (B' := C/η^d) ?_ ?_ hbound.le hT.le hx.le hm.le).trans hsmax
    · exact mul_le_mul (by dsimp [C]; linarith) (add_le_add le_rfl hinv) (by positivity) hC.le
    · rw [div_eq_mul_inv]
      exact mul_le_mul (by dsimp [C]; linarith) hinv (by positivity) hC.le
  have hu := S.accuracy_union k good hF hG hS
  apply hu.trans
  change (S.P k).real goodᶜ+(2*(d:ℝ)+2)*factor ≤ (1+M)*z^(-γ)
  have hbudget' := add_le_add hocc (mul_le_mul_of_nonneg_left hfactor (show 0 ≤ 2*(d:ℝ)+2 by positivity))
  exact hbudget'.trans_eq (by dsimp only [M,z]; ring)

end RBMProof
