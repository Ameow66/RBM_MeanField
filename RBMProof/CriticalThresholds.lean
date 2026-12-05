module

public import RBMProof.BernsteinScale
public import RBMProof.BlockEvents

@[expose] public section
noncomputable section
open Real Filter
namespace RBMProof

def concentrationThreshold (V B A T x m : ℝ) :=
  2*sqrt ((V*A*T)*x)+(B*A)*x+B/m

theorem concentrationThreshold_mono {V V' B B' A T x m : ℝ} (hv : V ≤ V') (hb : B ≤ B')
    (ha : 0 ≤ A) (ht : 0 ≤ T) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    concentrationThreshold V B A T x m ≤ concentrationThreshold V' B' A T x m := by
  unfold concentrationThreshold
  gcongr

theorem power_cutoff_inverse (j : ℕ) {z β : ℝ} (hz : 0 < z) :
    ((z^(-β))^j)⁻¹ = z^((j:ℝ)*β) := by
  rw [← Real.rpow_natCast (z^(-β)),← Real.rpow_mul hz.le,← Real.rpow_neg hz.le]
  congr 1; ring

theorem critical_thresholds {n : ℕ} (hn : 1 ≤ n) {ω β q C A T J : ℝ}
    (hω : ω ≤ 1) (hβ : 0 < β) (hcut : β < ω/((n:ℝ)+1))
    (hq : q < (ω-((n:ℝ)-1)*β)/2) (hC : 0 < C) (hA : 0 < A) (hT : 0 < T) (hJ : 0 < J) :
    ∀ᶠ N : ℕ in atTop, let z := (N:ℝ)
      let l := log (exp 1*z)
      let δ := l^(-(2:ℝ))
      let η := z^(-β)
      let bound := A*l*z^(-ω)
      let x := J*l
      concentrationThreshold (C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)) (C/η^n)
        bound T x (z^2) ≤ z^(-q) ∧
      concentrationThreshold (C*(1+(η^(n+1))⁻¹)) (C/η^(n+1)) bound T x (z^2) ≤ δ := by
  have hv := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hcut
  obtain ⟨_,hlinear⟩ := critical_margins hcut
  let e := (ω-((n:ℝ)+1)*β)/4
  have he : 0 < e := by dsimp [e]; linarith
  let D := 1+log 2+β
  have hD : 0 < D := by dsimp [D]; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  let r := ((n+1:ℕ):ℝ)+1
  let v := ((n:ℝ)-1)*β
  have hf := bernstein_polynomial_threshold (v := v) (b := (n:ℝ)*β) (ω := ω) (q := q) (r := r)
    hq (by linarith) (by linarith) (V := C*(1+D)) (B := C) (by positivity) hC hA hT hJ
  have hs := bernstein_polynomial_threshold (v := ((n:ℝ)+1)*β) (b := ((n:ℝ)+1)*β) (ω := ω) (q := e) (r := 0)
    (by dsimp [e]; linarith) (by dsimp [e]; linarith) (by dsimp [e]; linarith)
    (V := 2*C) (B := C) (by positivity) hC hA hT hJ
  have ht := eventual_polylog_threshold (a := 0) (q := e) he 2 1 zero_lt_one
  filter_upwards [hf,hs,ht,eventually_ge_atTop (1:ℕ)] with N hf hs ht hN
  let z := (N:ℝ)
  let l := log (exp 1*z)
  let δ := l^(-(2:ℝ))
  let η := z^(-β)
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' := zero_lt_one.trans_le hz
  have hl : 1 ≤ l := by dsimp [l]; rw [log_mul (exp_pos _).ne' hz'.ne',log_exp]; linarith [log_nonneg hz]
  have hl' := zero_lt_one.trans_le hl
  have hη : 0 < η := rpow_pos_of_pos hz' _
  have hv₀ : 0 ≤ v := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hβ.le
  have hw : 1 ≤ z^v := one_le_rpow hz hv₀
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hweight : 1 ≤ l^r*z^v := one_le_mul_of_one_le_of_one_le (one_le_rpow hl hr₀) hw
  have hg := force_second_polynomial n hn hz hβ
  have hvar : C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η) ≤ (C*(1+D))*l^r*z^v := by
    change C*(1+(l^(-(2:ℝ)))^(-((n+1:ℕ):ℝ)/2)*_) ≤ _
    rw [(lag_power_scale (n+1) hl').1]
    have hmul := mul_le_mul_of_nonneg_left hg (rpow_nonneg hl'.le ((n+1:ℕ):ℝ))
    have heq : l^((n+1:ℕ):ℝ)*(D*l*z^v) = D*(l^r*z^v) := by
      dsimp only [r]; rw [Real.rpow_add hl',Real.rpow_one]; ring
    change l^((n+1:ℕ):ℝ)*forceSecondScale n η ≤ l^((n+1:ℕ):ℝ)*(D*l*z^v) at hmul
    rw [heq] at hmul
    exact (mul_le_mul_of_nonneg_left (add_le_add hweight hmul) hC.le).trans_eq (by ring)
  let w := ((n:ℝ)+1)*β
  have hw' : 1 ≤ z^w := one_le_rpow hz (by dsimp [w]; positivity)
  have hsvar : C*(1+(η^(n+1))⁻¹) ≤ (2*C)*l^(0:ℝ)*z^w := by
    rw [power_cutoff_inverse (n+1) hz',Nat.cast_succ,Real.rpow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left (add_le_add hw' le_rfl) hC.le).trans_eq (by ring)
  have hB (j : ℕ) : C/η^j = C*z^((j:ℝ)*β) := by rw [div_eq_mul_inv,power_cutoff_inverse j hz']
  have hA' : 0 ≤ A*l*z^(-ω) := by positivity
  have hx : 0 ≤ J*l := by positivity
  have ht' : z^(-e) ≤ δ := by
    simp only [one_mul,neg_zero,Real.rpow_zero] at ht
    change l^(2:ℝ)*z^(-e) < 1 at ht
    change _ ≤ l^(-(2:ℝ))
    rw [Real.rpow_neg hl'.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hl' _),mul_comm]
    exact ht.le
  constructor
  · exact (concentrationThreshold_mono hvar (hB n).le hA' hT.le hx (sq_nonneg z)).trans hf.le
  · exact (concentrationThreshold_mono hsvar (by simpa only [Nat.cast_succ] using (hB (n+1)).le)
      hA' hT.le hx (sq_nonneg z)).trans (hs.le.trans ht')

end RBMProof
