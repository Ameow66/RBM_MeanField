module

public import RBMProof.TransitionInterval

@[expose] public section
noncomputable section
open Real
namespace RBMProof

theorem early_comparison_scale {h u q C B D L A : ℝ} (hh : 0 < h) (hu : h/2 ≤ u)
    (hq : 0 ≤ q) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hA₁ : 3*C*B*2^(q+1/2) ≤ A) (hA₂ : 2*C*2^q ≤ A) :
    (3*(C*u^(-(q+1/2)))*B+2*(C*u^(-q))*L)*D ≤
      (D*h^(-q))*(A/sqrt h+A*L) := by
  have hr := half_power_bound hh hu (show 0 ≤ q+1/2 by linarith)
  have hq' := half_power_bound hh hu hq
  have he : h^(-(q+1/2)) = h^(-q)/sqrt h := by
    rw [neg_add,Real.rpow_add hh,Real.rpow_neg hh.le (1/2),← Real.sqrt_eq_rpow,div_eq_mul_inv]
  rw [he] at hr
  have hw := rpow_nonneg hh.le (-q)
  calc
    _ ≤ (3*(C*(2^(q+1/2)*(h^(-q)/sqrt h)))*B+2*(C*(2^q*h^(-q)))*L)*D := by gcongr
    _ = D*h^(-q)*((3*C*B*2^(q+1/2))/sqrt h+(2*C*2^q)*L) := by ring
    _ ≤ _ := by gcongr

theorem late_comparison_scale {h w u r q C B D L A M Z R : ℝ}
    (hh : 0 < h) (hw : h/2 ≤ w) (hr : 0 < r) (hu : r ≤ u)
    (hq : 0 ≤ q) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hM : 0 ≤ M) (_hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (hRD : R ≤ D) (hZL : Z ≤ 2*L*w^(-(1/2:ℝ))) :
    (M*D*w^(-(q+1/2)))*(C*B/sqrt u)+(C*Z*R/sqrt u)*(A*w^(-q)) ≤
      D*h^(-(q+1/2))*(((C*B*M+2*C*L*A)*2^(q+1/2))*r^(-(1/2:ℝ))) := by
  have hw' := (half_pos hh).trans_le hw
  have hu' := hr.trans_le hu
  have hsu : (sqrt u)⁻¹ ≤ r^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg hr.le,← Real.sqrt_eq_rpow]
    exact inv_anti₀ (sqrt_pos.2 hr) (sqrt_le_sqrt hu)
  have hp := half_power_bound hh hw (show 0 ≤ q+1/2 by linarith)
  have he : w^(-(1/2:ℝ))*w^(-q) = w^(-(q+1/2)) := by
    rw [← Real.rpow_add hw']; congr 1; ring
  rw [div_eq_mul_inv (C*B) (sqrt u),div_eq_mul_inv (C*Z*R) (sqrt u)]
  calc
    _ ≤ (M*D*w^(-(q+1/2)))*(C*B*r^(-(1/2:ℝ)))+
        (C*(2*L*w^(-(1/2:ℝ)))*D*r^(-(1/2:ℝ)))*(A*w^(-q)) := by gcongr
    _ = D*((C*B*M+2*C*L*A)*w^(-(q+1/2)))*r^(-(1/2:ℝ)) := by
      simp only [← he]
      ring
    _ ≤ D*((C*B*M+2*C*L*A)*(2^(q+1/2)*h^(-(q+1/2))))*r^(-(1/2:ℝ)) := by gcongr
    _ = _ := by ring

end RBMProof
