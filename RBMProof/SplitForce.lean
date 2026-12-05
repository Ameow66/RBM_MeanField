module

public import RBMProof.MollifiedForce
public import RBMProof.Localization

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RBMProof

def forceCutoff {d : ℕ} (R : ℝ) (x : Space d) := unitCutoff (R⁻¹ • x)

theorem forceCutoff_properties {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Measurable (forceCutoff (d := d) R) ∧ (∀ x : Space d, ‖forceCutoff R x‖ ≤ 1) ∧
      (∀ x : Space d, ‖x‖ ≤ R → forceCutoff R x = 1) ∧
      (∀ x : Space d, 2*R ≤ ‖x‖ → forceCutoff R x = 0) := by
  have hn (x : Space d) : ‖R⁻¹ • x‖ = ‖x‖/R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  refine ⟨by unfold forceCutoff unitCutoff; fun_prop, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [forceCutoff, Real.norm_eq_abs, abs_of_nonneg (unitCutoff_bounds _).1]
    exact (unitCutoff_bounds _).2
  · unfold forceCutoff unitCutoff
    apply min_eq_left
    exact (by linarith [(div_le_one hR).2 hx, hn x] : 1 ≤ 2-‖R⁻¹ • x‖).trans (le_max_right ..)
  · have h := (le_div_iff₀ hR).2 hx
    simp only [forceCutoff, unitCutoff, hn, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

private theorem cutoff_diff {d : ℕ} {R : ℝ} (hR : 0 < R) (x y : Space d) :
    |forceCutoff R x-forceCutoff R y| ≤ ‖x-y‖/R := by
  simpa only [forceCutoff, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_eq_inv_mul] using unitCutoff_lip (R⁻¹ • x) (R⁻¹ • y)

def Mollifier.farForce {d : ℕ} (χ : Mollifier d) (K : Space d → Space d)
    (η R : ℝ) (x : Space d) := (1-forceCutoff R x) • χ.force K η x

theorem Mollifier.force_split {d : ℕ} (χ : Mollifier d) (K : Space d → Space d) (η R : ℝ)
    (x : Space d) : χ.nearForce K η (forceCutoff R) x + χ.farForce K η R x = χ.force K η x := by
  simp [Mollifier.nearForce, Mollifier.farForce, ← add_smul]

theorem CriticalBounds.split_envelopes {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0:ℝ), ∀ η R : ℝ, 0 < η → η ≤ R → c*η ≤ R/2 →
    ∀ z x y : Space (n+1), ‖x-z‖ ≤ c*η → ‖y-z‖ ≤ c*η →
      ‖χ.farForce K η R x-χ.farForce K η R y‖ * (R+‖z‖)^(n+1) ≤ C*‖x-y‖ ∧
      ‖χ.nearForce K η (forceCutoff R) x-χ.nearForce K η (forceCutoff R) y‖ * (η+‖z‖)^(n+1)
        ≤ C*‖x-y‖ := by
  obtain ⟨C,hC,hfull⟩ := hK.mollified_envelopes χ hc
  let L := C*(3:ℝ)^(n+1) + C*4*3^n
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨C+L,add_nonneg hC hL,?_⟩
  intro η R hη hηR hcR z x y hx hy
  have hR := hη.trans_le hηR
  have hθ := forceCutoff_properties (d := n+1) hR
  let F := χ.farForce K η R
  let G := χ.force K η
  have hs := (hfull η hη z y x hy hx).1
  have hd := (hfull η hη z x y hx hy).2
  have hfar : ‖F x-F y‖*(R+‖z‖)^(n+1) ≤ L*‖x-y‖ := by
    by_cases hz : ‖z‖ ≤ R/2
    · have hnear {a : Space (n+1)} (ha : ‖a-z‖ ≤ c*η) : F a = 0 := by
        have hnorm : ‖a‖ ≤ R := by linarith [norm_sub_norm_le a z]
        simp [F, Mollifier.farForce, hθ.2.2.1 a hnorm]
      simp [hnear hx,hnear hy, mul_nonneg hL (norm_nonneg _)]
    have hrad : R+‖z‖ ≤ 3*(η+‖z‖) := by linarith [lt_of_not_ge hz]
    have hm (a : ℕ) : (R+‖z‖)^a ≤ (η+‖z‖)^a*3^a := by
      rw [mul_comm _ ((3:ℝ)^a), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hrad a
    have hdfull : ‖G x-G y‖*(R+‖z‖)^(n+1) ≤ (C*3^(n+1))*‖x-y‖ := calc
      _ ≤ ‖G x-G y‖*((η+‖z‖)^(n+1)*3^(n+1)) := mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc, mul_right_comm C]; exact mul_le_mul_of_nonneg_right hd (by positivity)
    have hextra : 0 ≤ (C*4*3^n)*‖x-y‖ := by positivity
    by_cases hlarge : 3*R ≤ ‖z‖
    · have hxy {a : Space (n+1)} (ha : ‖a-z‖ ≤ c*η) : F a = G a := by
        have hnorm : 2*R ≤ ‖a‖ := by linarith [norm_sub_norm_le z a, norm_sub_rev z a]
        simp [F,G,Mollifier.farForce,hθ.2.2.2 a hnorm]
      rw [hxy hx,hxy hy]
      dsimp only [L]; rw [add_mul]; linarith
    have hnorm : R+‖z‖ ≤ 4*R := by linarith [lt_of_not_ge hlarge]
    have hsup : ‖G y‖*(R+‖z‖)^n ≤ C*3^n := calc
      _ ≤ ‖G y‖*((η+‖z‖)^n*3^n) := mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)
    have hcoeff : |1-forceCutoff R x| ≤ 1 := by
      have h := unitCutoff_bounds (R⁻¹ • x)
      change |1-unitCutoff _| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr h.2)]; linarith [h.1]
    have hmul := multiplier_difference (b := 1-forceCutoff R y) hcoeff (G x) (G y)
    have hδ : |(1-forceCutoff R x)-(1-forceCutoff R y)| ≤ ‖x-y‖/R := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact cutoff_diff hR x y
    have hdiff : ‖F x-F y‖ ≤ ‖G x-G y‖+ (‖x-y‖/R)*‖G y‖ :=
      hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
    have herror : (‖x-y‖/R*‖G y‖)*(R+‖z‖)^(n+1) ≤ (C*4*3^n)*‖x-y‖ := calc
      _ = (‖x-y‖/R)*(‖G y‖*(R+‖z‖)^n)*(R+‖z‖) := by rw [pow_succ]; ring
      _ ≤ (‖x-y‖/R)*(C*3^n)*(4*R) := by gcongr
      _ = _ := by field_simp
    calc
      _ ≤ (‖G x-G y‖+ (‖x-y‖/R)*‖G y‖)*(R+‖z‖)^(n+1) := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ ≤ _ := by dsimp only [L]; rw [add_mul, add_mul]; exact add_le_add hdfull herror
  have hsum : ‖χ.nearForce K η (forceCutoff R) x-χ.nearForce K η (forceCutoff R) y‖ ≤
      ‖G x-G y‖+‖F x-F y‖ := by
    have he (a : Space (n+1)) : χ.nearForce K η (forceCutoff R) a = G a-F a :=
      eq_sub_of_add_eq (χ.force_split K η R a)
    rw [he,he,sub_sub_sub_comm]
    exact norm_sub_le _ _
  refine ⟨hfar.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),?_⟩
  have hfar' : ‖F x-F y‖*(η+‖z‖)^(n+1) ≤ L*‖x-y‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add hηR (le_refl ‖z‖)) _) (norm_nonneg _)).trans hfar
  calc
    _ ≤ (‖G x-G y‖+‖F x-F y‖)*(η+‖z‖)^(n+1) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ _ := by rw [add_mul,add_mul]; exact add_le_add hd hfar'

end RBMProof
