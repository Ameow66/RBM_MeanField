module

public import RBMProof.CriticalThresholds

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
namespace RBMProof

def proofLog (N : ℕ) := log (exp 1*(N:ℝ))
def proofStep (N : ℕ) := (proofLog N)^(-(2:ℝ))
def proofRadius (d N : ℕ) := (proofStep N)^(((d:ℝ)+1)/2)

theorem block_tail_polynomial {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, blockTailFactor N T (proofStep N) ((N:ℝ)^2) ((γ+4)*proofLog N) ≤
      (2*(T+1)^2)*(N:ℝ)^(-γ) := by
  have hg := eventual_polylog_threshold (a := -1) (q := 0) (by norm_num) 2 1 zero_lt_one
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with N hlog hN
  let z := (N:ℝ)
  let l := proofLog N
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' := zero_lt_one.trans_le hz
  have hl : l = 1+log z := by dsimp [l,proofLog,z]; rw [log_mul (exp_pos _).ne' hz'.ne',log_exp]
  have hl' : 0 < l := by linarith [log_nonneg hz]
  have hg' : l^2 ≤ z := by
    change 1*l^(2:ℝ)*z^(-(0:ℝ)) < z^(-(-1:ℝ)) at hlog
    simpa using hlog.le
  have he : T/proofStep N = T*l^2 := by change T/l^(-(2:ℝ)) = _; rw [Real.rpow_neg hl'.le,Real.rpow_two,div_inv_eq_mul]
  have hcount : (⌈T/proofStep N⌉₊:ℝ) ≤ (T+1)*z := by
    rw [he]
    have h := (Nat.ceil_lt_add_one (mul_nonneg hT.le (sq_nonneg l))).le
    linarith only [h,mul_le_mul_of_nonneg_left hg' hT.le,hz]
  have hmesh : ((⌊T*z^2⌋₊+1:ℕ):ℝ) ≤ (T+1)*z^2 := by
    rw [Nat.cast_succ]; linarith only [Nat.floor_le (mul_nonneg hT.le (sq_nonneg z)),one_le_pow₀ hz (n := 2)]
  have htail : exp (-((γ+4)*l)) ≤ z^(-(γ+4)) := by
    rw [rpow_def_of_pos hz']
    apply exp_le_exp.mpr
    rw [hl]; linarith
  unfold blockTailFactor
  change _*(z*_*(2*exp (-((γ+4)*l)))) ≤ _
  calc
    _ ≤ ((T+1)*z)*(z*((T+1)*z^2)*(2*z^(-(γ+4)))) := by gcongr
    _ = (2*(T+1)^2)*(z^(4:ℝ)*z^(-(γ+4))) := by norm_num; ring
    _ = _ := by rw [← Real.rpow_add hz',show (4:ℝ)+-(γ+4) = -γ by ring]

theorem joint_failure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (good : Set Ω) (A B : Ω → Prop) : P.real {w | w ∈ good ∧ ¬(A w ∧ B w)} ≤
      P.real {w | w ∈ good ∧ ¬A w}+P.real {w | w ∈ good ∧ ¬B w} := by
  classical
  apply (measureReal_mono (s₂ := {w | w ∈ good ∧ ¬A w} ∪ {w | w ∈ good ∧ ¬B w}) ?_ (measure_ne_top P _)).trans (measureReal_union_le ..)
  rintro w ⟨hw,hn⟩
  by_cases h : A w
  · exact Or.inr ⟨hw,fun hb => hn ⟨h,hb⟩⟩
  · exact Or.inl ⟨hw,h⟩

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.criticalAccuracy (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) (δ η R ε : ℝ) (w : S.Ω k) : Prop :=
  let G := S.χ.force K η
  let H := S.χ.nearForce K η (forceCutoff R)
  ((∀ c : Fin (n+1), S.referenceAccurate k (fun z => G z c) δ ε w) ∧
   (∀ c : Fin (n+1), S.restartAccurate k (fun z => H z c) δ ε w)) ∧
  (S.referenceAccurate k (cappedPower η (n+1)) δ δ w ∧
   S.referenceAccurate k (cappedPower R (n+1)) δ δ w)

theorem SequenceData.accuracy_union (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    {δ η R ε q : ℝ} (good : Set (S.Ω k)) :
    letI := S.measurableSpace k
    let G := S.χ.force K η
    let H := S.χ.nearForce K η (forceCutoff R)
    (∀ c : Fin (n+1), (S.P k).real {w | w ∈ good ∧ ¬S.referenceAccurate k (fun z => G z c) δ ε w} ≤ q) →
    (∀ c : Fin (n+1), (S.P k).real {w | w ∈ good ∧ ¬S.restartAccurate k (fun z => H z c) δ ε w} ≤ q) →
    (∀ a ∈ ({η,R} : Set ℝ), (S.P k).real {w | w ∈ good ∧ ¬S.referenceAccurate k (cappedPower a (n+1)) δ δ w} ≤ q) →
    (S.P k).real {w | ¬S.criticalAccuracy k δ η R ε w} ≤ (S.P k).real goodᶜ+(2*((n+1:ℕ):ℝ)+2)*q := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  dsimp only
  intro hf hh hs
  let A (w : S.Ω k) := ∀ c : Fin (n+1), S.referenceAccurate k (fun z => S.χ.force K η z c) δ ε w
  let B (w : S.Ω k) := ∀ c : Fin (n+1), S.restartAccurate k (fun z => S.χ.nearForce K η (forceCutoff R) z c) δ ε w
  let D (a : ℝ) (w : S.Ω k) := S.referenceAccurate k (cappedPower a (n+1)) δ δ w
  have h₁ := finite_failure _ hf
  have h₂ := finite_failure _ hh
  simp only [Fintype.card_fin] at h₁ h₂
  have h₃ := (joint_failure_le (P := S.P k) good A B).trans (add_le_add h₁ h₂)
  have h₄ := (joint_failure_le (P := S.P k) good (D η) (D R)).trans (add_le_add (hs η (by simp)) (hs R (by simp)))
  have h := (joint_failure_le (P := S.P k) good (fun w => A w ∧ B w) (fun w => D η w ∧ D R w)).trans (add_le_add h₃ h₄)
  have hsub : {w | ¬S.criticalAccuracy k δ η R ε w} ⊆ goodᶜ ∪ {w | w ∈ good ∧ ¬S.criticalAccuracy k δ η R ε w} :=
    fun w hw => by by_cases hg : w ∈ good; exact Or.inr ⟨hg,hw⟩; exact Or.inl hg
  apply (measureReal_mono hsub (measure_ne_top (S.P k) _)).trans ((measureReal_union_le ..).trans ?_)
  apply add_le_add le_rfl (h.trans_eq _)
  ring

end RBMProof
