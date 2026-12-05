module

public import RBMProof.AccuracyProbability

@[expose] public section
noncomputable section
open Real Filter
namespace RBMProof

theorem closing_scales (d : ℕ) {β a q T H C A L : ℝ} (hβ : 0 < β) (ha : a < q)
    (hT : 0 < T) (hH : 0 < H) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      let δ := proofStep N
      let R := proofRadius d N
      let η := (N:ℝ)^(-β)
      let near := C*δ*(1+log 2-log η)
      let far := C*δ*(1+log 2-log R)
      0 < δ ∧ δ ≤ 1 ∧ 2*δ ≤ H ∧ η ≤ R ∧ R ≤ 1 ∧ 4*η ≤ R/2 ∧
      2*(near+far) ≤ 1/2 ∧ 4*near*exp 1 ≤ 1/4 ∧
      (T/δ+1)*(8*sqrt (d:ℝ)*(N:ℝ)^(-q))*
        exp ((8*C*(1+log 2-log R)*exp 1+4*A)*(T+1)+L) < (N:ℝ)^(-a) := by
  let D := C*(1+log 2+β)
  let B := (8*C*(1+log 2)*exp 1+4*A)*(T+1)+L
  let p := 8*C*exp 1*(T+1)*((d:ℝ)+1)
  let M := (T+1)*(8*(sqrt (d:ℝ)+1))*exp B
  have hM : 0 < M := by dsimp [M]; positivity
  have hlog : Tendsto proofLog atTop atTop :=
    tendsto_log_atTop.comp (Tendsto.const_mul_atTop (exp_pos 1) tendsto_natCast_atTop_atTop)
  have hrad := eventual_polylog_threshold (a := 0) hβ ((d:ℝ)+1) 8 (by norm_num)
  have hfinal := eventual_polylog_threshold ha (2+p) M hM
  filter_upwards [hlog.eventually_ge_atTop (8*D),hlog.eventually_ge_atTop (16*exp 1*D),
    restart_scales d hβ (half_pos hH),hrad,hfinal,eventually_ge_atTop (1:ℕ)]
    with N hn₁ hn₂ hsmall hrad hfinal hN
  let z := (N:ℝ)
  let l := proofLog N
  let δ := proofStep N
  let R := proofRadius d N
  let η := z^(-β)
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' := zero_lt_one.trans_le hz
  have hl : l = 1+log z := by dsimp [l,proofLog,z]; rw [log_mul (exp_pos _).ne' hz'.ne',log_exp]
  have hl₁ : 1 ≤ l := by linarith [log_nonneg hz]
  have hl' := zero_lt_one.trans_le hl₁
  have hδ : 0 < δ := hsmall.1
  have hlen : 2*δ ≤ H := by have h : δ < H/2 := hsmall.2.1; linarith
  have hδ₁ : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl₁ (by norm_num)
  have hηR : η ≤ R := hsmall.2.2
  have hη : 0 < η := rpow_pos_of_pos hz' _
  have hR₁ : R ≤ 1 := rpow_le_one hδ.le hδ₁ (by positivity)
  have hR : R = l^(-((d:ℝ)+1)) := (lag_power_scale d hl').2
  have hcut : 4*η ≤ R/2 := by
    change 8*l^((d:ℝ)+1)*η < z^(-(0:ℝ)) at hrad
    simp only [neg_zero,rpow_zero] at hrad
    have h : 8*η ≤ 1/l^((d:ℝ)+1) := (le_div_iff₀ (rpow_pos_of_pos hl' _)).2 (by linarith only [hrad])
    rw [hR,rpow_neg hl'.le,← one_div]; linarith
  let near := C*δ*(1+log 2-log η)
  let far := C*δ*(1+log 2-log R)
  have hcoef : 0 ≤ 1+log 2 := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hδeq : δ = (l^2)⁻¹ := by change l^(-(2:ℝ)) = _; rw [rpow_neg hl'.le,rpow_two]
  have hn : near ≤ D/l := by
    have he : 1+log 2-log η ≤ (1+log 2+β)*l := by
      dsimp only [η]
      rw [log_rpow hz']
      linarith only [mul_le_mul_of_nonneg_left hl₁ hcoef,
        mul_le_mul_of_nonneg_left (show log z ≤ l by linarith) hβ.le]
    apply (mul_le_mul_of_nonneg_left he (mul_nonneg hC.le hδ.le)).trans_eq
    rw [hδeq]; dsimp only [D]; field_simp
  have hf : far ≤ near := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (log_le_log hη hηR) _) (mul_nonneg hC.le hδ.le)
  have h₁ : near ≤ 1/8 := hn.trans ((div_le_iff₀ hl').2 (by change 8*D ≤ l at hn₁; linarith))
  have h₂ : near*exp 1 ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hl']
    change 16*exp 1*D ≤ l at hn₂
    linarith only [hn₂]
  refine ⟨hδ,hδ₁,hlen,hηR,hR₁,hcut,by linarith,by linarith,?_⟩
  have he : (8*C*(1+log 2-log R)*exp 1+4*A)*(T+1)+L = B+log l*p := by
    rw [hR,log_rpow hl']; dsimp only [B,p]; ring
  have htime : T/δ+1 ≤ (T+1)*l^2 := by
    rw [hδeq,div_inv_eq_mul]; linarith only [one_le_pow₀ hl₁ (n := 2)]
  change (T/δ+1)*(8*sqrt (d:ℝ)*z^(-q))*exp ((8*C*(1+log 2-log R)*exp 1+4*A)*(T+1)+L) < _
  rw [he,exp_add,← rpow_def_of_pos hl']
  apply lt_of_le_of_lt _ hfinal
  change _ ≤ M*l^(2+p)*z^(-q)
  rw [rpow_add hl',rpow_two]
  calc
    _ ≤ ((T+1)*l^2)*(8*(sqrt (d:ℝ)+1)*z^(-q))*(exp B*l^p) := by gcongr; linarith
    _ = _ := by dsimp only [M]; ring

end RBMProof
