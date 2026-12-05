module

public import RBMProof.HeatConvolution

@[expose] public section
noncomputable section
open Real
namespace RBMProof

theorem heat_derivative_times_radius (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    ‖fderiv ℝ (heat d σ t) x‖*‖x‖ ≤ 2*(4*Real.pi*σ*t)^(-(d:ℝ)/2) := by
  let u := ‖x‖^2/(4*σ*t)
  let A := (4*Real.pi*σ*t)^(-(d:ℝ)/2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hu : u ≤ exp u := by linarith [add_one_le_exp u]
  have hbell : exp (-u)*u ≤ 1 := by rw [exp_neg,mul_comm,← div_eq_mul_inv]; exact (div_le_one (exp_pos _)).2 hu
  rw [(hasFDerivAt_heat d σ t x).fderiv,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_pos (heat_positive d hσ ht x),abs_of_pos (by positivity : 0 < 2*σ*t)]
  have he : heat d σ t x = A*exp (-u) := by simp [heat,A,u,neg_div]
  rw [he]
  calc
    _ = (2*A)*(exp (-u)*u) := by dsimp only [u]; ring
    _ ≤ 2*A := mul_le_of_le_one_right (by positivity) hbell

theorem heat_directional_increment (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (a x y : Space d) :
    |fderiv ℝ (heat d σ t) x a-fderiv ℝ (heat d σ t) y a| ≤
      (3*(4*Real.pi*σ*t)^(-(d:ℝ)/2)/(2*σ*t))*‖a‖*‖x-y‖ := by
  let A := (4*Real.pi*σ*t)^(-(d:ℝ)/2)
  let k := -(2*σ*t)⁻¹
  let F (z : Space d) := k*(heat d σ t z*(innerSL ℝ a z))
  have he (z : Space d) : fderiv ℝ (heat d σ t) z a = F z := by
    rw [(hasFDerivAt_heat d σ t z).fderiv]
    simp [F,k,innerSL_apply_apply,real_inner_comm z a]
    ring
  rw [he,he]
  apply (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (x := y) (y := x)
  · intro z _
    exact (((heat_smooth d σ t).differentiable (by simp) z).mul ((innerSL ℝ a).differentiableAt)).const_mul _
  · intro z _
    have hd := (((heat_smooth d σ t).differentiable (by simp) z).hasFDerivAt.mul
      (innerSL ℝ a).hasFDerivAt).const_mul k
    change ‖fderiv ℝ (fun z => k*(heat d σ t * (innerSL ℝ a : Space d → ℝ)) z) z‖ ≤ _
    rw [hd.fderiv,norm_smul,Real.norm_eq_abs,show |k| = (2*σ*t)⁻¹ by
      dsimp [k]; rw [abs_neg,abs_of_pos (by positivity)]]
    have hrad := heat_derivative_times_radius d hσ ht z
    have hx := heat_size d hσ ht z
    change _ ≤ A at hx
    have hpair := (innerSL ℝ a).le_opNorm z
    rw [innerSL_apply_norm] at hpair
    have hadd := norm_add_le ((heat d σ t z) • innerSL ℝ a) ((innerSL ℝ a z) • fderiv ℝ (heat d σ t) z)
    rw [norm_smul,norm_smul,innerSL_apply_norm,Real.norm_eq_abs (heat _ _ _ _),abs_of_pos (heat_positive d hσ ht z)] at hadd
    calc
      _ ≤ (2*σ*t)⁻¹ * (heat d σ t z*‖a‖+‖innerSL ℝ a z‖*‖fderiv ℝ (heat d σ t) z‖) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
      _ ≤ (2*σ*t)⁻¹ * (A*‖a‖+(‖a‖*‖z‖)*‖fderiv ℝ (heat d σ t) z‖) := by gcongr
      _ ≤ (2*σ*t)⁻¹ * (A*‖a‖+‖a‖*(2*A)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add le_rfl
        rw [mul_assoc,mul_comm ‖z‖]
        exact mul_le_mul_of_nonneg_left hrad (norm_nonneg _)
      _ = _ := by dsimp [A]; ring
  · exact Set.mem_univ _
  · exact Set.mem_univ _

theorem heat_spatial_scales (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > (0:ℝ), ∀ u > 0,
      (∀ z : Space d, ‖fderiv ℝ (heat d σ u) z‖ ≤ C/sqrt u*heat d σ (2*u) z) ∧
      (∀ z : Space d, ‖fderiv ℝ (heat d σ u) z‖ ≤ C*u^(-((d:ℝ)+1)/2)) ∧
      (∀ a x y : Space d, |fderiv ℝ (heat d σ u) x a-fderiv ℝ (heat d σ u) y a| ≤
        C*u^(-((d:ℝ)+2)/2)*‖a‖*‖x-y‖) := by
  obtain ⟨B,hB,hgrad⟩ := heat_derivative_gaussian d hσ
  let A := (8*Real.pi*σ)^(-(d:ℝ)/2)
  let D := 3*(4*Real.pi*σ)^(-(d:ℝ)/2)/(2*σ)
  let C := max B (max (B*A) D)
  have hC : B ≤ C := le_max_left .. 
  have hA : B*A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hD : D ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hB.trans_le hC,?_⟩
  intro u hu
  refine ⟨fun z => (hgrad u hu z).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (sqrt_nonneg _)) (heat_positive d hσ (by positivity) z).le),?_,?_⟩
  · intro z
    apply (hgrad u hu z).trans
    calc
      _ ≤ B/sqrt u*(4*Real.pi*σ*(2*u))^(-(d:ℝ)/2) :=
        mul_le_mul_of_nonneg_left (heat_size d hσ (by positivity) z) (by positivity)
      _ = (B*A)*u^(-((d:ℝ)+1)/2) := by
        rw [show 4*Real.pi*σ*(2*u) = (8*Real.pi*σ)*u by ring,Real.mul_rpow (by positivity) hu.le,
          sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg hu.le]
        dsimp only [A]
        rw [mul_mul_mul_comm,← rpow_add hu,show -(1/2:ℝ)+(-(d:ℝ)/2) = -((d:ℝ)+1)/2 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (rpow_nonneg hu.le _)
  · intro a x y
    apply (heat_directional_increment d hσ hu a x y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ = D*(u^(-(d:ℝ)/2)*u^(-(1:ℝ))) := by
        dsimp only [D]
        rw [Real.mul_rpow (by positivity) hu.le,Real.rpow_neg_one]
        ring
      _ = D*u^(-((d:ℝ)+2)/2) := by rw [← rpow_add hu]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (rpow_nonneg hu.le _)

end RBMProof
