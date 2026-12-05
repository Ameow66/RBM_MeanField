module

public import RBMProof.BlockWindows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.stopped_iteration (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ (H C A L : ℝ), 0 < H ∧ 0 < C ∧ 0 ≤ A ∧ 0 ≤ L ∧ ∀ k {δ ε : ℝ},
      0 < δ → δ ≤ 1 → 2*δ ≤ H → 0 ≤ ε →
      let η := (S.N k:ℝ)^(-β)
      let R := δ^((((n+1:ℕ):ℝ)+1)/2)
      let a := C*δ*(1+log 2-log η)
      let f := C*δ*(1+log 2-log R)
      η ≤ R → R ≤ 1 → 4*η ≤ R/2 → 2*(a+f) ≤ 1/2 → 4*a*exp 1 ≤ 1/4 →
      letI := S.measurableSpace k
      let sys := S.system k
      ∀ᵐ w ∂S.P k, S.criticalAccuracy k δ η R ε w → ∀ b ∈ Icc 0 T,
        (∀ v ∈ Icc 0 b, ∀ j, ‖sys.particle v w j-sys.reference v w j‖ ≤ η) →
        S.errorUpTo k w b ≤ (T/δ+1)*(8*sqrt ((n+1:ℕ):ℝ)*ε)*
          exp ((8*C*(1+log 2-log R)*exp 1+4*A)*(T+1)+L) := by
  obtain ⟨l,H,C,A,hH,hC,hA,hI,hl,hstep⟩ := S.stopped_step hK hσ hT
  let L := 10*(∫ v in Ioc 0 T, l v)*exp 1
  have hl₀ := setIntegral_nonneg (μ := volume) measurableSet_Ioc hl
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨H,C,A,L,hH,hC,hA,hL,?_⟩
  intro k δ ε hδ hδ₁ hlen hε
  dsimp only
  intro hηR hR₁ hcut habs hmem
  let _ := S.measurableSpace k
  let sys := S.system k
  let η := (S.N k:ℝ)^(-β)
  let R := δ^((((n+1:ℕ):ℝ)+1)/2)
  let f := C*δ*(1+log 2-log R)
  let m := ⌈T/δ⌉₊
  let u (r : ℕ) := (blockTime T δ r).toNNReal
  obtain ⟨hzero,_,_,ht,hgrid,hfull⟩ := block_geometry hT.le hδ
  have hcoe r : (u r:ℝ) = blockTime T δ r := by dsimp only [u]; simp [Real.toNNReal_of_nonneg (ht r).1]
  have hstart r : u (r-1) ≤ u r := by
    change (u (r-1):ℝ) ≤ u r
    rw [hcoe,hcoe]
    cases r with
    | zero => rfl
    | succ r => exact (hgrid r).1
  have hlag (r : Fin m) : (u (r.val-1) = 0 ∧ u r = 0) ∨ δ ≤ (u r:ℝ)-u (r.val-1) := by
    cases r with
    | mk r hr =>
      cases r with
      | zero => left; simp [u,hzero]
      | succ r =>
        right
        change δ ≤ (u (r+1):ℝ)-u r
        rw [hcoe,hcoe,hfull _ hr,hfull _ (by omega),Nat.cast_succ]; linarith
  have hstep' (r : Fin m) := hstep k (u (r.val-1)) (u r) (hstart r) ((hcoe r).le.trans (ht r).2)
    hδ (hlag r) hηR hR₁ hcut habs hmem
  have hwindow (r : ℕ) := S.fresh_window_bounds hK k ((hcoe r).le.trans (ht r).2)
  have hposR := rpow_pos_of_pos hδ ((((n+1:ℕ):ℝ)+1)/2)
  have hlog : 0 ≤ 1+log 2-log R := by linarith [log_le_log hposR ((show R ≤ 1 from hR₁).trans (by norm_num : (1:ℝ) ≤ 2))]
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg hC.le hδ.le) hlog
  filter_upwards [ae_all_iff.2 hstep',ae_all_iff.2 hwindow,S.initial_window hK k] with w hw hwin hinit
  intro hacc b hb hstop
  let M := ⌈b/δ⌉₊
  let t (r : ℕ) := blockTime b δ r
  obtain ⟨hz,hend,hcount,htb,hbgrid,hbefore⟩ := block_geometry hb.1 hδ
  have hMm : M ≤ m := Nat.ceil_mono (div_le_div_of_nonneg_right hb.2 hδ.le)
  have same (r : ℕ) (hr : r < M) : (u r:ℝ) = t r :=
    (hcoe r).trans ((hfull r (hr.trans_le hMm)).trans (hbefore r hr).symm)
  have hle (r : ℕ) : t r ≤ blockTime T δ r := min_le_min_right _ hb.2
  let V (j : ℕ) := if j=0 then 0 else S.freshError k w (u (j-1)) (t j)
  let D (j : ℕ) := S.errorUpTo k w (t j)
  let e (j : ℕ) := ∫ v in Ioc (t j) (t (j+1)), l v
  let g (j : ℕ) := 8*f*exp 1+4*A*δ+5*(2*e j)*exp 1
  have hnon r : 0 ≤ e r := setIntegral_nonneg measurableSet_Ioc
    (fun v hv => hl v ⟨(htb r).1.trans_lt hv.1,hv.2.trans ((htb _).2.trans hb.2)⟩)
  have hvb (j : ℕ) (hj : j ≤ M) : 0 ≤ V j := by
    cases j with
    | zero => simp [V]
    | succ j =>
      have hu' := same j (by omega)
      have h := (hwin j (t (j+1)) ⟨hu'.le.trans (hbgrid j).1,(htb _).2.trans hb.2⟩).1
      simpa only [V,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one] using h
  have hsteps (j : ℕ) (hj : j < M) : D (j+1)+V (j+1) ≤ (1+g j)*(D j+V j)+8*(sqrt ((n+1:ℕ):ℝ)*ε) := by
    let r : Fin m := ⟨j,hj.trans_le hMm⟩
    have hu' := same j hj
    have hs : (u j:ℝ) ≤ t (j+1) := hu'.le.trans (hbgrid j).1
    have hwidth : t (j+1)-(u j:ℝ) ≤ δ := hu' ▸ (hbgrid j).2
    have hpast : (u j:ℝ)-u (j-1) ≤ δ := by
      rw [hcoe,hcoe]
      cases j with
      | zero => simpa using hδ.le
      | succ j => exact (hgrid j).2
    have hold (i : Fin (S.N k)) : ‖sys.particle (u j) w i-S.physicalRestart k (u (j-1)) (u j) w i‖ ≤ V j := by
      cases j with
      | zero =>
        have h : sys.particle 0 w i = S.physicalRestart k 0 0 w i := hinit.2 i
        simp [u,hzero,V,h]
      | succ j =>
        have hle' : (u j:ℝ) ≤ u (j+1) := hstart (j+1)
        have h := (hwin j (u (j+1)) ⟨hle',(hcoe _).le.trans (ht _).2⟩).2 (u (j+1)) ⟨hle',le_rfl⟩ i
        simpa only [V,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,← hu'] using h
    have h := hw r (b := t (j+1)) hs ((htb _).2.trans hb.2) (by change t (j+1)-(u (j-1):ℝ) ≤ H; linarith)
      hwidth (hvb j hj.le) hε (fun v hv => hstop v ⟨hv.1,hv.2.trans (htb _).2⟩) hold
      (S.accuracy_on_block k w hδ hT.le j (hj.trans_le hMm) (hle _) hacc)
    change S.errorUpTo k w (t (j+1))+S.freshError k w (u j) (t (j+1)) ≤
      (1+(8*f*exp 1+4*A*δ+5*(2*∫ v in Ioc (u j:ℝ) (t (j+1)), l v)*exp 1))*(S.errorUpTo k w (u j)+V j)+_ at h
    rw [hu'] at h
    simpa only [D,V,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,g,e] using h
  have h₀ : D 0+V 0 ≤ 0 := by simp [D,V,t,hz,hinit.1]
  have hiter := iterate_critical_blocks M D V g (show 0 ≤ 8*(sqrt ((n+1:ℕ):ℝ)*ε) by positivity)
    h₀ (fun j _ => by dsimp [g]; positivity [hnon j]) hsteps
  have hsum : ∑ j ∈ range M, e j ≤ ∫ v in Ioc 0 T, l v := by
    have hi := hI.mono_set (show Ioc 0 b ⊆ Ioc 0 T from fun _ hv => ⟨hv.1,hv.2.trans hb.2⟩)
    rw [show (∑ j ∈ range M, e j) = ∫ v in Ioc 0 (t M), l v from sum_block_integrals hb.1 hδ hi M,show t M = b from hend]
    exact setIntegral_mono_set hI ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hl))
      (Filter.Eventually.of_forall (fun _ hv => ⟨hv.1,hv.2.trans hb.2⟩))
  have hlen' : (M:ℝ)*δ ≤ T+1 := hcount.trans (add_le_add hb.2 hδ₁)
  let c := 8*C*(1+log 2-log R)*exp 1+4*A
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have heq : (∑ j ∈ range M, g j) = c*((M:ℝ)*δ)+10*(∑ j ∈ range M, e j)*exp 1 := by
    simp only [g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
    dsimp only [c,f]
    ring
  have hg := exp_le_exp.mpr (heq.le.trans (add_le_add (mul_le_mul_of_nonneg_left hlen' hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (10:ℝ))) (exp_pos _).le)))
  have hM : (M:ℝ) ≤ T/δ+1 := (Nat.ceil_lt_add_one (div_nonneg hb.1 hδ.le)).le.trans
    (add_le_add (div_le_div_of_nonneg_right hb.2 hδ.le) le_rfl)
  have hresult : D M ≤ _ := (le_add_of_nonneg_right (hvb M le_rfl)).trans hiter
  rw [show D M = S.errorUpTo k w b by dsimp only [D]; rw [show t M = b from hend]] at hresult
  rw [mul_assoc (8:ℝ) (sqrt ((n+1:ℕ):ℝ)) ε]
  exact hresult.trans (mul_le_mul (mul_le_mul_of_nonneg_right hM (by positivity)) hg (exp_pos _).le
    (by positivity [div_nonneg hT.le hδ.le]))

end RBMProof
