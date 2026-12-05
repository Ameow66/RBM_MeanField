module

public import RBMProof.System

@[expose] public section
noncomputable section
namespace RBMProof

def unitCutoff {d : ℕ} (z : Space d) : ℝ := min 1 (max 0 (2-‖z‖))

theorem unitCutoff_bounds {d : ℕ} (z : Space d) : 0 ≤ unitCutoff z ∧ unitCutoff z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem unitCutoff_lip {d : ℕ} (y z : Space d) : |unitCutoff y-unitCutoff z| ≤ ‖y-z‖ := by
  have h₁ := abs_min_sub_min_le_max 1 (max 0 (2-‖y‖)) 1 (max 0 (2-‖z‖))
  have h₂ := abs_max_sub_max_le_max 0 (2-‖y‖) 0 (2-‖z‖)
  simp only [sub_self, abs_zero, sub_sub_sub_cancel_left] at h₁ h₂
  rw [max_eq_right (abs_nonneg (_:ℝ))] at h₁ h₂
  exact (h₁.trans h₂).trans (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le y z)

theorem multiplier_difference {d : ℕ} {a b : ℝ} (ha : |a| ≤ 1) (u v : Space d) :
    ‖a • u-b • v‖ ≤ ‖u-v‖+|a-b| * ‖v‖ := by
  have he : a • u - b • v = a • (u-v) + (a-b) • v := by rw [smul_sub,sub_smul]; abel
  rw [he]
  have h := norm_add_le (a • (u-v)) ((a-b) • v)
  simp only [norm_smul, Real.norm_eq_abs] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha) le_rfl)

end RBMProof
