module

public import RBMProof.OccupationScale

@[expose] public section
noncomputable section
open Real Filter
namespace RBMProof

theorem bernstein_polynomial_threshold {v b ω q r : ℝ} (hv : q < (ω-v)/2)
    (hb : q < ω-b) (hm : q < 2-b) {V B A T J : ℝ}
    (hV : 0 < V) (hB : 0 < B) (hA : 0 < A) (hT : 0 < T) (hJ : 0 < J) :
    ∀ᶠ N : ℕ in atTop, let z := (N:ℝ)
      let l := log (exp 1*z)
      let occupation := A*l*z^(-ω)
      let x := J*l
      2*sqrt (((V*l^r*z^v)*occupation*T)*x)+((B*z^b)*occupation)*x+(B*z^b)/z^2 <
        z^(-q) := by
  let c₁ := 2*sqrt (V*A*T*J)
  let c₂ := B*A*J
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have h₁ := eventual_polylog_threshold hv ((r+2)/2) (3*c₁) (by positivity)
  have h₂ := eventual_polylog_threshold hb 2 (3*c₂) (by positivity)
  have h₃ := eventual_polylog_threshold hm 0 (3*B) (by positivity)
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (1:ℕ)] with N h₁ h₂ h₃ hN
  let z := (N:ℝ)
  let l := log (exp 1*z)
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hl : 0 < l := by
    change 0 < log (exp 1*z)
    rw [log_mul (exp_pos _).ne' hz'.ne',log_exp]
    linarith [log_nonneg hz]
  have e₁ : 2*sqrt (((V*l^r*z^v)*(A*l*z^(-ω))*T)*(J*l)) =
      c₁*l^((r+2)/2)*z^(-((ω-v)/2)) := by
    have he : (((V*l^r*z^v)*(A*l*z^(-ω))*T)*(J*l)) = (V*A*T*J)*(l^(r+2)*z^(v-ω)) := by
      rw [Real.rpow_add hl,Real.rpow_two,sub_eq_add_neg,Real.rpow_add hz']
      ring
    rw [he,sqrt_mul (by positivity),sqrt_mul (rpow_nonneg hl.le _),Real.sqrt_eq_rpow (l^_),Real.sqrt_eq_rpow (z^_),
      ← Real.rpow_mul hl.le,← Real.rpow_mul hz'.le]
    rw [show (r+2)*(1/2) = (r+2)/2 by ring,show (v-ω)*(1/2) = -((ω-v)/2) by ring]
    dsimp [c₁]; ring
  have e₂ : ((B*z^b)*(A*l*z^(-ω)))*(J*l) = c₂*l^(2:ℝ)*z^(-(ω-b)) := by
    rw [show -(ω-b) = b+-ω by ring,Real.rpow_add hz',Real.rpow_two]; dsimp [c₂]; ring
  have e₃ : (B*z^b)/z^2 = B*z^(-(2-b)) := by
    rw [show -(2-b) = b+-(2:ℝ) by ring,Real.rpow_add hz',Real.rpow_neg hz'.le,Real.rpow_two]; ring
  change 2*sqrt (((V*l^r*z^v)*(A*l*z^(-ω))*T)*(J*l))+((B*z^b)*(A*l*z^(-ω)))*(J*l)+(B*z^b)/z^2 < z^(-q)
  rw [e₁,e₂,e₃]
  change 3*c₁*l^((r+2)/2)*z^(-((ω-v)/2)) < z^(-q) at h₁
  change 3*c₂*l^(2:ℝ)*z^(-(ω-b)) < z^(-q) at h₂
  simp only [Real.rpow_zero,mul_one] at h₃
  change 3*B*z^(-(2-b)) < z^(-q) at h₃
  linarith only [h₁,h₂,h₃]

theorem force_second_polynomial (n : ℕ) (hn : 1 ≤ n) {z β : ℝ} (hz : 1 ≤ z) (hβ : 0 < β) :
    forceSecondScale n (z^(-β)) ≤ (1+log 2+β)*log (exp 1*z)*z^(((n:ℝ)-1)*β) := by
  have hz' := zero_lt_one.trans_le hz
  have hl : log (exp 1*z) = 1+log z := by rw [Real.log_mul (exp_pos _).ne' hz'.ne',Real.log_exp]
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hlog := log_nonneg hz
  by_cases hn' : n=1
  · subst n
    simp only [forceSecondScale,ite_true,Nat.cast_one,sub_self,zero_mul,Real.rpow_zero,mul_one,hl,log_rpow hz']
    nlinarith only [hβ,h₂,hlog,mul_nonneg h₂ hlog]
  · rw [forceSecondScale,ite_eq_right hn',← Real.rpow_natCast (z^(-β)),← Real.rpow_mul hz'.le,
      ← Real.rpow_neg hz'.le,Nat.cast_sub hn,Nat.cast_one]
    rw [show -(-β*((n:ℝ)-1)) = ((n:ℝ)-1)*β by ring]
    apply le_mul_of_one_le_left (rpow_nonneg hz'.le _)
    rw [hl]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem lag_power_scale (d : ℕ) {l : ℝ} (hl : 0 < l) :
    (l^(-(2:ℝ)))^(-(d:ℝ)/2) = l^(d:ℝ) ∧
      (l^(-(2:ℝ)))^(((d:ℝ)+1)/2) = l^(-((d:ℝ)+1)) := by
  constructor <;> rw [← Real.rpow_mul hl.le] <;> congr 1 <;> ring

end RBMProof
