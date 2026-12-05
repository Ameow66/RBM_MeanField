module

public import RBMProof.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Real Filter Finset
namespace RBMProof

theorem critical_block_step {D Dnext Uprev U a f ε drift l : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hp : 0 ≤ Uprev)
    (hf : 0 ≤ f) (hl : 0 ≤ l) (hc : 0 ≤ drift)
    (habsorb : 2*(a+f) ≤ 1/2) (hmemory : 4*a*exp l ≤ 1/4)
    (hflow : Dnext ≤ exp l*D+U)
    (hrows : U ≤ ε + 2*f*Dnext + 2*a*(U+exp l*Uprev) + (drift*D+ε) + l*exp l*D) :
    Dnext+U ≤ (1+(8*f*exp l+4*drift+5*l*exp l))*(D+Uprev)+8*ε := by
  have hr := mul_le_mul_of_nonneg_left hflow (show 0 ≤ 2*f by positivity)
  have hu := mul_le_mul_of_nonneg_right habsorb hU
  have hm := mul_le_mul_of_nonneg_right hmemory hp
  have hrecent : U ≤ Uprev/4+4*ε+(4*f*exp l+2*drift+2*l*exp l)*D := by
    linarith only [hrows,hr,hu,hm]
  have he : exp l ≤ 1+l*exp l := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-l)) (exp_pos l).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_right he hD
  have hcross : 0 ≤ (8*f*exp l+4*drift+5*l*exp l)*Uprev := by positivity
  linarith only [hrecent,hflow,hmul,hcross,hp]

theorem iterate_critical_blocks (m : ℕ) (D U g : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₀ : D 0+U 0 ≤ 0) (hg : ∀ k < m, 0 ≤ g k)
    (hstep : ∀ k < m, D (k+1)+U (k+1) ≤ (1+g k)*(D k+U k)+ε) :
    D m+U m ≤ (m : ℝ)*ε*exp (∑ k ∈ range m, g k) := by
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    have hm := ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hgm := hg m (Nat.lt_succ_self m)
    have hsum : 0 ≤ ∑ k ∈ range m, g k := sum_nonneg fun k hk =>
      hg k (Nat.lt_succ_of_lt (mem_range.mp hk))
    have hpos : 1 ≤ exp (∑ k ∈ range m, g k)*exp (g m) := by
      rw [← exp_add,one_le_exp_iff]
      positivity
    calc
      _ ≤ (1+g m)*(D m+U m)+ε := hstep m (Nat.lt_succ_self m)
      _ ≤ (1+g m)*((m:ℝ)*ε*exp (∑ k ∈ range m, g k))+ε := by gcongr
      _ ≤ exp (g m)*((m:ℝ)*ε*exp (∑ k ∈ range m, g k))+
          (exp (∑ k ∈ range m, g k)*exp (g m))*ε := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa [add_comm] using add_one_le_exp (g m)
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hpos hε
      _ = _ := by rw [sum_range_succ,exp_add,Nat.cast_succ]; ring

theorem far_amplification {m : ℕ} {C δ T H L : ℝ} {d : ℕ} (hc : 0 ≤ C)
    (hL : 1 ≤ L) (hm : (m:ℝ)*δ ≤ T)
    (g l : ℕ → ℝ) (hg : ∀ k < m, g k ≤ C*(δ*(1+((d:ℝ)+1)*log L)+l k))
    (hl : ∑ k ∈ range m, l k ≤ H) :
    exp (∑ k ∈ range m, g k) ≤ exp (C*(T+H))*L^(C*T*((d:ℝ)+1)) := by
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hcoef : 0 ≤ 1+((d:ℝ)+1)*log L := by
    have := Real.log_nonneg hL
    positivity
  rw [Real.rpow_def_of_pos hL',← exp_add,exp_le_exp]
  calc
    _ ≤ ∑ k ∈ range m, C*(δ*(1+((d:ℝ)+1)*log L)+l k) :=
      sum_le_sum fun k hk => hg k (mem_range.mp hk)
    _ = C*(((m:ℝ)*δ)*(1+((d:ℝ)+1)*log L)+∑ k ∈ range m, l k) := by
      rw [← mul_sum, sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ C*(T*(1+((d:ℝ)+1)*log L)+H) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hm hcoef) hl) hc
    _ = _ := by ring

theorem eventual_polylog_threshold {a q : ℝ} (hq : a < q) (L C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C*(log (exp 1*(N:ℝ)))^L*(N:ℝ)^(-q) < (N:ℝ)^(-a) := by
  let c := (exp 1)^(q-a)
  have hc : 0 < c := rpow_pos_of_pos (exp_pos _) _
  have hN : Tendsto (fun N : ℕ => exp 1*(N:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (exp_pos _) tendsto_natCast_atTop_atTop
  have hsmall := hN.eventually ((isLittleO_log_rpow_rpow_atTop L (sub_pos.mpr hq)).bound
    (show 0 < (2*C*c)⁻¹ by positivity))
  filter_upwards [hsmall,eventually_gt_atTop (0:ℕ),(tendsto_log_atTop.comp hN).eventually_gt_atTop 0]
    with N hb hpos hlog
  have hn : 0 < (N:ℝ) := by exact_mod_cast hpos
  change 0 < log (exp 1*(N:ℝ)) at hlog
  change ‖log (exp 1*(N:ℝ))^L‖ ≤ (2*C*c)⁻¹*‖(exp 1*(N:ℝ))^(q-a)‖ at hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.mul_rpow (exp_pos _).le hn.le] at hb
  change _ ≤ (2*C*c)⁻¹*(c*(N:ℝ)^(q-a)) at hb
  have hh : C*(log (exp 1*(N:ℝ)))^L < (N:ℝ)^(q-a) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hC.le)
    have he : C*((2*C*c)⁻¹*(c*(N:ℝ)^(q-a))) = (N:ℝ)^(q-a)/2 := by field_simp
    rw [he]
    linarith [rpow_pos_of_pos hn (q-a)]
  have hh' := mul_lt_mul_of_pos_right hh (rpow_pos_of_pos hn (-q))
  rwa [← rpow_add hn,show q-a+-q = -a by ring] at hh'

end RBMProof
