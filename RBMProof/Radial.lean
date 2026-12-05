module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
namespace RBMProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def CriticalBounds (n : ℕ) (K : E → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ x, 0 < ‖x‖ → ‖K x‖ * ‖x‖ ^ n ≤ C) ∧
    (∀ x y, 0 < ‖x‖ → 0 < ‖y‖ →
      ‖K x - K y‖ * (min ‖x‖ ‖y‖) ^ (n + 1) ≤ C * ‖x - y‖)

def radialForce (n : ℕ) (profile : ℝ → ℝ) (x : E) : E :=
  (profile ‖x‖ / ‖x‖ ^ (n + 1)) • x

private theorem one_sub_power (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (d : ℕ) :
    1 - u ^ d ≤ (d : ℝ) * (1 - u) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hu
    have h' := mul_le_mul_of_nonneg_left hu' (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hu'))
    nlinarith

private theorem radial_ordered (n : ℕ) (P : ℝ → ℝ)
    {L : ℝ} (hP : ∀ r > 0, |P r| ≤ 1)
    (hL : ∀ r s, 0 < r → r ≤ s → |P r - P s| * r ≤ L * (s - r))
    (hL0 : 0 ≤ L) (x y : E) (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) :
    ‖radialForce n P x - radialForce n P y‖ * ‖x‖ ^ (n+1) ≤
      (L + (n+1 : ℕ) + 1) * ‖x-y‖ := by
  let r := ‖x‖
  let s := ‖y‖
  have hr : 0 < r := hx
  have hs : 0 < s := lt_of_lt_of_le hx hxy
  let u := r/s
  have hu : 0 ≤ u := (div_pos hr hs).le
  have hu' : u ≤ 1 := (div_le_one hs).mpr hxy
  let v := u ^ (n+1)
  have hv : 0 ≤ v := pow_nonneg hu _
  have hv' : v ≤ 1 := pow_le_one₀ hu hu'
  have hrad : s-r ≤ ‖x-y‖ := by
    simpa [r,s,norm_sub_rev] using norm_sub_norm_le y x
  have hsr : (1-u)*r ≤ s-r := by
    calc
      (1-u)*r ≤ (1-u)*s := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hu')
      _ = s-r := by dsimp [u]; field_simp
  have hpow : (1-v)*r ≤ ((n+1 : ℕ) : ℝ)*(s-r) := by
    calc
      (1-v)*r ≤ (((n+1 : ℕ) : ℝ) * (1-u))*r :=
        mul_le_mul_of_nonneg_right (one_sub_power u hu hu' _) hr.le
      _ = ((n+1 : ℕ) : ℝ)*((1-u)*r) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)
  have hid : (r ^ (n+1)) • (radialForce n P x - radialForce n P y) =
      (P r - P s) • x + P s • ((1-v) • x + v • (x-y)) := by
    rw [smul_sub, radialForce, radialForce, smul_smul, smul_smul]
    change (r ^ (n+1) * (P r / r ^ (n+1))) • x -
       (r ^ (n+1) * (P s / s ^ (n+1))) • y = _
    have h₁ : r ^ (n+1) * (P r / r ^ (n+1)) = P r := by field_simp
    have h₂ : r ^ (n+1) * (P s / s ^ (n+1)) = P s * v := by
      dsimp [v,u]; rw [div_pow]; ring
    rw [h₁,h₂]
    module
  have hit : ‖(1-v) • x + v • (x-y)‖ ≤ ((n+1 : ℕ) : ℝ)*(s-r) + ‖x-y‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv'), abs_of_nonneg hv]
    exact add_le_add hpow (mul_le_of_le_one_left (norm_nonneg _) hv')
  calc
    _ = ‖(r ^ (n+1)) • (radialForce n P x - radialForce n P y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]; exact mul_comm _ _
    _ ≤ |P r - P s| * r + |P s| * ‖(1-v) • x + v • (x-y)‖ := by
      rw [hid]; simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le ((P r - P s) • x) (P s • ((1-v) • x + v • (x-y)))
    _ ≤ L*(s-r) + (((n+1 : ℕ) : ℝ)*(s-r) + ‖x-y‖) :=
      add_le_add (hL r s hr hxy)
        ((mul_le_of_le_one_left (norm_nonneg _) (hP s hs)).trans hit)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hrad (add_nonneg hL0 (Nat.cast_nonneg (n+1)))
      linarith

theorem radial_critical (n : ℕ) (P : ℝ → ℝ) {L : ℝ}
    (hL0 : 0 ≤ L) (hP : ∀ r > 0, |P r| ≤ 1)
    (hL : ∀ r s, 0 < r → r ≤ s → |P r - P s| * r ≤ L * (s-r)) :
    CriticalBounds n (radialForce (E := E) n P) := by
  let C : ℝ := L + (n+1 : ℕ) + 1
  have hc : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) (n+1)]
  refine ⟨C, lt_of_lt_of_le zero_lt_one hc, ?_, ?_⟩
  · intro x hx
    calc
      _ = |P ‖x‖| := by
        rw [radialForce, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx _), pow_succ]
        field_simp
      _ ≤ C := (hP _ hx).trans hc
  · intro x y hx hy
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [min_eq_left h]; exact radial_ordered n P hP hL hL0 x y hx h
    · rw [min_eq_right h, norm_sub_rev (radialForce n P x), norm_sub_rev x]
      exact radial_ordered n P hP hL hL0 y x hy h

def newtonForce (n : ℕ) : E → E := radialForce n (fun _ => 1)

theorem newtonForce_critical (n : ℕ) : CriticalBounds n (newtonForce (E := E) n) :=
  radial_critical n _ (L := 0) le_rfl (by simp) (by simp)

end RBMProof
