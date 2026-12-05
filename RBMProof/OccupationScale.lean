module

public import RBMProof.ReferenceBlock
public import RBMProof.BlockIteration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
namespace RBMProof

private theorem inv_pred {p : ℕ} (hp : 2 ≤ p) :
    ((↑(p-1:ℕ):ℝ))⁻¹ ≤ 2/(p:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpred : 0 < (p:ℝ)-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,← one_div,div_le_div_iff₀ hpred (by linarith)]
  linarith

theorem SequenceData.occupation_scale {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
    (S : SequenceData (n+1) K ρ ν β σ T) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop,
      letI := S.measurableSpace k
      let N := (S.N k:ℝ)
      let bound := C*log (exp 1*N)*N^(-min 1 (ρ+ν))
      (S.P k).real (S.occupationGood k bound)ᶜ ≤ N^(-γ) := by
  obtain ⟨a,_,ha,_,hp⟩ := S.batch_scale
  obtain ⟨_,b,_,hb,hτ⟩ := S.refresh_scale
  have hT : 0 < T := (S.admissible 0).2.2.2.1.trans (S.admissible 0).2.2.2.2
  let C₁ := 2*(exp 1-1)*T
  let C₂ := 2*b*(γ+2)/a
  have hc₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity [sub_nonneg.mpr (Real.one_le_exp zero_le_one)]
  have hc₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [hp,hτ] with k hp' hτ'
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let N := (S.N k:ℝ)
  let p := (S.p k:ℝ)
  let l := log (exp 1*N)
  let ω := min 1 (ρ+ν)
  have hp₂ := (S.admissible k).1
  have hN₂ : 2 ≤ S.N k := hp₂.trans (S.admissible k).2.1
  have hN₂' : (2:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN₂
  have hn : 1 ≤ N := by linarith
  have hn' : 0 < N := zero_lt_one.trans_le hn
  have hlog := Real.log_nonneg hn
  have hl : l = 1+log N := by dsimp [l]; rw [Real.log_mul (exp_pos _).ne' hn'.ne',Real.log_exp]
  have hl₁ : 1 ≤ l := by linarith
  have hω : 0 < N^(-ω) := rpow_pos_of_pos hn' _
  have h₁ : N⁻¹ ≤ N^(-ω) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left ..))
  have h₂ : N^(-ν)*((N^ρ)⁻¹) ≤ N^(-ω) := by
    rw [← Real.rpow_neg hn'.le,← Real.rpow_add hn']
    apply rpow_le_rpow_of_exponent_le hn
    dsimp only [ω]
    linarith only [min_le_right (1:ℝ) (ρ+ν)]
  have hpp : 0 < a*N^ρ := mul_pos ha (rpow_pos_of_pos hn' _)
  have hfrac : ((↑(S.p k-1:ℕ):ℝ))⁻¹ ≤ 2/(a*N^ρ) := (inv_pred hp₂).trans
    (div_le_div_of_nonneg_left (by norm_num) hpp hp'.1)
  have hfirst : (exp 1-1)*T/((↑(S.N k-1:ℕ):ℝ)) ≤ C₁*(l*N^(-ω)) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ((exp 1-1)*T)*(2/N) := mul_le_mul_of_nonneg_left (inv_pred hN₂)
        (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) hT.le)
      _ = C₁*N⁻¹ := by dsimp [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_left hω.le hl₁)) hc₁
  have hsecond : S.τ k*((γ+2)*log N)/((↑(S.p k-1:ℕ):ℝ)) ≤ C₂*(l*N^(-ω)) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ((b*N^(-ν))*((γ+2)*log N))*(2/(a*N^ρ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hτ'.2 (by positivity)) hfrac (by positivity) (by positivity)
      _ = C₂*(log N*(N^(-ν)*(N^ρ)⁻¹)) := by dsimp [C₂]; rw [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hl] : log N ≤ l)
        h₂ (by positivity) (zero_le_one.trans hl₁)) hc₂.le
  have hcap := (min_le_right (T/((↑(S.p k-1:ℕ):ℝ))) _).trans (add_le_add hfirst hsecond)
  have hcap' := hcap.trans_eq (show C₁*(l*N^(-ω))+C₂*(l*N^(-ω)) = (C₁+C₂)*l*N^(-ω) by ring)
  apply le_trans _ (sys.law.occupation_tail sys.layout hp₂ hN₂ hT.le (S.admissible k).2.2.2.1 γ)
  apply measureReal_mono _ (measure_ne_top (S.P k) _)
  intro w hw
  change ¬∀ i (j : ↥(Finset.univ.erase i)), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ (C₁+C₂)*l*N^(-ω) at hw
  push Not at hw
  obtain ⟨i,j,hj⟩ := hw
  exact ⟨i,j,(Finset.mem_erase.mp j.property).1,hcap'.trans_lt hj⟩

theorem critical_sampling_margins {n : ℕ} {ω α β : ℝ} (hβ : β < ω/((n:ℝ)+1))
    (hα : α < (ω-((n:ℝ)-1)*β)/2) :
    ∃ q e : ℝ, α < q ∧ β < q ∧ 0 < e ∧
      2*q+((n:ℝ)-1)*β+16*e < ω ∧ q+(n:ℝ)*β+16*e < ω ∧ ((n:ℝ)+1)*β+16*e < ω := by
  obtain ⟨h₁,h₂⟩ := critical_margins hβ
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hα h₁)
  let m := min (ω-2*q-((n:ℝ)-1)*β) (min (ω-q-(n:ℝ)*β) (ω-((n:ℝ)+1)*β))
  have hβ' := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hβ
  have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hm₁ : m ≤ ω-2*q-((n:ℝ)-1)*β := min_le_left ..
  have hm₂ : m ≤ ω-q-(n:ℝ)*β := (min_le_right ..).trans (min_le_left ..)
  have hm₃ : m ≤ ω-((n:ℝ)+1)*β := (min_le_right ..).trans (min_le_right ..)
  exact ⟨q,m/32,(le_max_left ..).trans_lt hq,(le_max_right ..).trans_lt hq,by positivity,by linarith,by linarith,by linarith⟩

end RBMProof
