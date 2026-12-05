module

public import RBMProof.LocalError
public import RBMProof.RestartDisplacements

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.spatial_rows (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ C > (0:ℝ), ∀ k (s : ℝ≥0) (w : S.Ω k) (i : Fin (S.N k)) {η R δ u t D M : ℝ},
      0 < η → η ≤ R → R ≤ 1 → 4*η ≤ R/2 → 0 < δ → 0 ≤ u → u ≤ t → t ≤ T → t-u ≤ δ →
      0 ≤ D → 0 ≤ M →
      letI := S.measurableSpace k
      let sys := S.system k
      let X := sys.particle
      let Y := sys.reference
      let Z := S.physicalRestart k s
      let F := S.χ.farForce K η R
      let H := S.χ.nearForce K η (forceCutoff R)
      let Q := fun f A v => batchForce sys.layout sys.inputs (S.τ k) f A v w i
      (∀ v ∈ Ioc u t, ∀ j, ‖X v w j-Y v w j‖ ≤ η ∧ ‖Z v w j-Y v w j‖ ≤ 2*η ∧
        ‖X v w j-Y v w j‖ ≤ D ∧ ‖X v w j-Z v w j‖ ≤ M) →
      (∀ a ∈ ({η,R} : Set ℝ), |∫ v in Ioc u t, S.referenceBatchError k (cappedPower a (n+1)) i v w| ≤ δ) →
      ‖∫ v in Ioc u t, Q F X v-Q F Y v‖ ≤ 2*(C*δ*(1+log 2-log R))*D ∧
      ‖∫ v in Ioc u t, Q H X v-Q H Z v‖ ≤ 2*(C*δ*(1+log 2-log η))*M := by
  obtain ⟨B,hB,hker⟩ := hK.batch_envelopes S.χ
  obtain ⟨L,hL,hobs⟩ := S.slope_from_centered
  let C := B*(1+L)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k s w i η R δ u t D M hη hR hR' hc hδ hu hut ht hlen hD hM
  dsimp only
  intro hpath hacc
  let _ := S.measurableSpace k
  let sys := S.system k
  let X := sys.particle
  let Y := sys.reference
  let Z := S.physicalRestart k s
  have hbound a (ha : a ∈ ({η,R} : Set ℝ)) {m : ℝ} (hm : 0 ≤ m) :
      (2*B*m)*(∫ v in Ioc u t, S.referenceSlope k a i v w) ≤ 2*(C*δ*(1+log 2-log a))*m := by
    have ha' : 0 < a ∧ a ≤ 1 := by
      rcases (show a = η ∨ a = R by simpa using ha) with rfl | rfl
      · exact ⟨hη,hR.trans hR'⟩
      · exact ⟨hη.trans_le hR,hR'⟩
    let b := 1+log 2-log a
    have hb : 1 ≤ b := by dsimp [b]; linarith [log_le_log ha'.1 (show a ≤ 2 by linarith [ha'.2])]
    have he := (hobs a ha'.1 ha'.2 k i w hu hut ht).trans (add_le_add (hacc a ha)
      (mul_le_mul_of_nonneg_right hlen (show 0 ≤ L*b from mul_nonneg hL.le (zero_le_one.trans hb))))
    have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*B*m by positivity)
    apply hp.trans
    change (2*B*m)*(δ+δ*(L*b)) ≤ 2*(C*δ*b)*m
    have h₁ := le_mul_of_one_le_right hδ.le hb
    have h₂ : (2*B*m)*δ ≤ (2*B*m)*(δ*b) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    dsimp only [C]
    nlinarith only [h₂,mul_nonneg (mul_nonneg hδ.le (zero_le_one.trans hb)) hm]
  have hboth (v : ℝ) (hv : v ∈ Ioc u t) := hker η R hη hR hc sys.layout (sys.inputs.shuffle ⌊v/S.τ k⌋₊ w) i
  have hfar (v : ℝ) (hv : v ∈ Ioc u t) := (hboth v hv (X v w) (Y v w) (Y v w)
    (fun j => (hpath v hv j).1.trans (by linarith)) (fun j => by simp; positivity) (fun j => (hpath v hv j).2.2.1)).1
  have hnear (v : ℝ) (hv : v ∈ Ioc u t) := (hboth v hv (X v w) (Z v w) (Y v w)
    (fun j => (hpath v hv j).1.trans (by linarith)) (fun j => (hpath v hv j).2.1) (fun j => (hpath v hv j).2.2.2)).2
  exact ⟨(norm_integral_slope (S.slope_integrable k (hη.trans_le hR) i w u t) hfar).trans (hbound R (by simp) hD),
    (norm_integral_slope (S.slope_integrable k hη i w u t) hnear).trans (hbound η (by simp) hM)⟩

end RBMProof
