module

public import RBMProof.FiveDrifts
public import RBMProof.ShortGrid

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem batch_slope_integral {d N p : ℕ} {Ω : Type*} (layout : Batches N p) (driver : DrivingData d N Ω)
    (τ : ℝ) (F : Space d → Space d) (X Y : Paths d N Ω) (w : Ω) (i : Fin N)
    {u t M A : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hi : IntegrableOn g (Ioc u t))
    (hint : (∫ v in Ioc u t, g v) ≤ A)
    (h : ∀ v ∈ Ioc u t, ‖configurationForce layout F (driver.shuffle ⌊v/τ⌋₊ w) (X v w) i-
      configurationForce layout F (driver.shuffle ⌊v/τ⌋₊ w) (Y v w) i‖ ≤ M*g v) :
    ‖∫ v in Ioc u t, batchForce layout driver τ F X v w i-batchForce layout driver τ F Y v w i‖ ≤ M*A :=
  (norm_integral_slope hi h).trans (mul_le_mul_of_nonneg_left hint hM)

theorem stopped_window_step {d N : ℕ} (X Y U : ℝ → Fin N → Space d) (i₀ : Fin N)
    {u b η ℓ a f ε drift previous : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (_hη : 0 ≤ η)
    (hl : 0 ≤ ℓ) (hf : 0 ≤ f) (hp : 0 ≤ previous) (hd : 0 ≤ drift)
    (hstop : ∀ v ∈ Icc 0 b, ∀ i, ‖X v i-Y v i‖ ≤ η)
    (hflow : ∀ v ∈ Icc u b, ∀ i, ‖U v i-Y v i‖ ≤ exp ℓ*windowSup (fun v j => X v j-Y v j) 0 u)
    (habs : 2*(a+f) ≤ 1/2) (hmem : 4*a*exp ℓ ≤ 1/4)
    (hrow : let D := windowSup (fun v j => X v j-Y v j) 0 u
      let D' := windowSup (fun v j => X v j-Y v j) 0 b
      let V := windowSup (fun v j => X v j-U v j) u b
      ∀ v ∈ Icc u b, ∀ i, ‖X v i-U v i‖ ≤ ε+2*f*D'+2*a*(V+exp ℓ*previous)+(drift*D+ε)+ℓ*exp ℓ*D) :
    let D := windowSup (fun v j => X v j-Y v j) 0 u
    let D' := windowSup (fun v j => X v j-Y v j) 0 b
    let V := windowSup (fun v j => X v j-U v j) u b
    D'+V ≤ (1+(8*f*exp ℓ+4*drift+5*ℓ*exp ℓ))*(D+previous)+8*ε := by
  let D := windowSup (fun v j => X v j-Y v j) 0 u
  let D' := windowSup (fun v j => X v j-Y v j) 0 b
  let V := windowSup (fun v j => X v j-U v j) u b
  have hD := windowSup_bounds (fun v j => X v j-Y v j) hu i₀
    (fun v hv => hstop v ⟨hv.1,hv.2.trans hub⟩)
  have hD' := windowSup_bounds (fun v j => X v j-Y v j) (hu.trans hub) i₀ hstop
  have hV := windowSup_bounds (fun v j => X v j-U v j) hub i₀ (M := η+exp ℓ*D) (fun v hv i =>
    (norm_sub_le_norm_sub_add_norm_sub _ (Y v i) _).trans (add_le_add (hstop v ⟨hu.trans hv.1,hv.2⟩ i)
      ((norm_sub_rev (Y v i) (U v i)).le.trans (hflow v hv i))))
  have hflow' : D' ≤ exp ℓ*D+V := by
    apply hD'.2.2
    intro v hv i
    by_cases h : v ≤ u
    · apply (hD.2.1 v ⟨hv.1,h⟩ i).trans
      exact (le_mul_of_one_le_left hD.1 (one_le_exp_iff.2 hl)).trans (le_add_of_nonneg_right hV.1)
    · have h' : v ∈ Icc u b := ⟨(le_of_not_ge h),hv.2⟩
      exact (norm_sub_le_norm_sub_add_norm_sub _ (U v i) _).trans ((add_le_add (hV.2.1 v h' i) (hflow v h' i)).trans_eq (add_comm ..))
  exact critical_block_step hD.1 hV.1 hp hf hl hd habs hmem hflow' (hV.2.2 _ hrow)

end RBMProof
