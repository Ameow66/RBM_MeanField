module

public import RBMProof.SpatialRows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.errorUpTo (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (w : S.Ω k) (t : ℝ) :=
  letI := S.measurableSpace k
  let sys := S.system k
  windowSup (fun v j => sys.particle v w j-sys.reference v w j) 0 t

def SequenceData.freshError (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (w : S.Ω k) (u : ℝ≥0) (t : ℝ) :=
  letI := S.measurableSpace k
  windowSup (fun v j => (S.system k).particle v w j-S.physicalRestart k u v w j) u t

def SequenceData.localAccuracy (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (w : S.Ω k)
    (s u : ℝ≥0) (b δ η R ε : ℝ) : Prop :=
  let G := S.χ.force K η
  let H := S.χ.nearForce K η (forceCutoff R)
  ∀ t ∈ Icc (u:ℝ) b, ∀ i,
    (∀ c : Fin (n+1), |∫ v in Ioc (u:ℝ) t, S.referenceBatchError k (fun z => G z c) i v w| ≤ ε) ∧
    (∀ a ∈ ({η,R} : Set ℝ), |∫ v in Ioc (u:ℝ) t, S.referenceBatchError k (cappedPower a (n+1)) i v w| ≤ δ) ∧
    (s ≠ u → ∀ c : Fin (n+1), |∫ v in Ioc (u:ℝ) t, S.restartBatchError k s (fun z => H z c) i v w| ≤ ε)

theorem SequenceData.stopped_step (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ (l : ℝ → ℝ) (H C A : ℝ), 0 < H ∧ 0 < C ∧ 0 ≤ A ∧ IntegrableOn l (Ioc 0 T) ∧
    (∀ t ∈ Ioc 0 T, 0 ≤ l t) ∧ ∀ k (s u : ℝ≥0) {δ : ℝ},
      s ≤ u → (u:ℝ) ≤ T → 0 < δ → (s = 0 ∧ u = 0 ∨ δ ≤ (u:ℝ)-s) →
      let η := (S.N k:ℝ)^(-β)
      let R := δ^((((n+1:ℕ):ℝ)+1)/2)
      let a := C*δ*(1+log 2-log η)
      let f := C*δ*(1+log 2-log R)
      η ≤ R → R ≤ 1 → 4*η ≤ R/2 → 2*(a+f) ≤ 1/2 → 4*a*exp 1 ≤ 1/4 →
      letI := S.measurableSpace k
      let sys := S.system k
      ∀ᵐ w ∂S.P k, ∀ {b previous ε : ℝ}, (u:ℝ) ≤ b → b ≤ T → b-s ≤ H → b-u ≤ δ → 0 ≤ previous → 0 ≤ ε →
      (∀ v ∈ Icc 0 b, ∀ j, ‖sys.particle v w j-sys.reference v w j‖ ≤ η) →
      (∀ j, ‖sys.particle u w j-S.physicalRestart k s u w j‖ ≤ previous) →
      S.localAccuracy k w s u b δ η R ε →
      let ℓ := 2*∫ r in Ioc (u:ℝ) b, l r
      S.errorUpTo k w b+S.freshError k w u b ≤
        (1+(8*f*exp 1+4*A*δ+5*ℓ*exp 1))*(S.errorUpTo k w u+previous)+8*(sqrt ((n+1:ℕ):ℝ)*ε) := by
  obtain ⟨l,H₁,hH₁,hli,hl,hfield,hflow⟩ := S.restart_displacements hK hσ hT
  obtain ⟨H₂,hH₂,Cm,hCm,hold⟩ := S.old_restart_integral hK hσ hT
  obtain ⟨C,hC,hsp⟩ := S.spatial_rows hK
  let d := n+1
  let A := sqrt (d:ℝ)*Cm
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨l,min H₁ H₂,C,A,lt_min hH₁ hH₂,hC,hA,hli,hl,?_⟩
  intro k s u δ hsu hu hδ hfirst
  dsimp only
  intro hηR hR₁ hcut habs hmem
  let _ := S.measurableSpace k
  let sys := S.system k
  let η := (S.N k:ℝ)^(-β)
  let R := δ^(((d:ℝ)+1)/2)
  let a := C*δ*(1+log 2-log η)
  let f := C*δ*(1+log 2-log R)
  have hN : 0 < (S.N k:ℝ) := by exact_mod_cast (show 0 < S.N k by have h := S.admissible k; omega)
  have hη : 0 < η := rpow_pos_of_pos hN _
  have hR : 0 < R := rpow_pos_of_pos hδ _
  have hf : 0 ≤ f := by
    dsimp only [f]; apply mul_nonneg (mul_nonneg hC.le hδ.le)
    linarith [log_le_log hR ((show R ≤ 1 from hR₁).trans (by norm_num : (1:ℝ) ≤ 2))]
  have ha : 0 ≤ a := by
    dsimp only [a]; apply mul_nonneg (mul_nonneg hC.le hδ.le)
    linarith [log_le_log hη ((show η ≤ R from hηR).trans ((show R ≤ 1 from hR₁).trans (by norm_num : (1:ℝ) ≤ 2)))]
  have hs : (s:ℝ) ≤ T := (show (s:ℝ) ≤ u from hsu).trans hu
  have h₀ := S.restart_zero_reference hK k
  have h₄ := hold k s hs hδ hη hηR
  filter_upwards [hflow k s u hsu hu,S.five_drifts hK k s u hu hR,h₄,h₀] with w hflow' hrows h₄ h₀
  intro b prev ε hub hb hlen hwidth hp hε hstop hprev hacc
  let X := fun t => sys.particle t w
  let Y := fun t => sys.reference t w
  let Z := fun t => S.physicalRestart k s t w
  let U := fun t => S.physicalRestart k u t w
  let D := S.errorUpTo k w u
  let D' := S.errorUpTo k w b
  let V := S.freshError k w u b
  let ℓ := 2*∫ r in Ioc (u:ℝ) b, l r
  let i₀ : Fin (S.N k) := ⟨0,by have h := S.admissible k; omega⟩
  obtain ⟨hℓ,hℓ',hpos⟩ := hflow' b hub hb (hlen.trans (min_le_left ..))
  have hD := windowSup_bounds (fun t j => X t j-Y t j) u.coe_nonneg i₀ (M := η)
    (fun t ht => hstop t ⟨ht.1,ht.2.trans hub⟩)
  have hD' := windowSup_bounds (fun t j => X t j-Y t j) (u.coe_nonneg.trans hub) i₀ (M := η) hstop
  have hFM v (hv : v ∈ Icc (u:ℝ) b) j : ‖U v j-Y v j‖ ≤ exp ℓ*D :=
    (hpos v hv j).1.trans (mul_le_mul_of_nonneg_left (hD.2.1 u ⟨u.coe_nonneg,le_rfl⟩ j) (exp_pos _).le)
  have hV := windowSup_bounds (fun t j => X t j-U t j) hub i₀ (M := η+exp ℓ*D) (fun v hv j =>
    (norm_sub_le_norm_sub_add_norm_sub _ (Y v j) _).trans (add_le_add (hstop v ⟨u.coe_nonneg.trans hv.1,hv.2⟩ j)
      ((norm_sub_rev (Y v j) (U v j)).le.trans (hFM v hv j))))
  have hrow (v : ℝ) (hv : v ∈ Icc (u:ℝ) b) (i : Fin (S.N k)) :
      ‖X v i-U v i‖ ≤ sqrt (d:ℝ)*ε+2*f*D'+2*a*(V+exp ℓ*prev)+
        ((A*δ)*D+sqrt (d:ℝ)*ε)+ℓ*exp ℓ*D := by
    have hvT := hv.2.trans hb
    have hvδ := (sub_le_sub_right hv.2 _).trans hwidth
    have acc := hacc v hv i
    have hbase := S.baseline_integral hK k i w u.coe_nonneg hvT hε acc.1
    have hbounds (t : ℝ) (ht : t ∈ Ioc (u:ℝ) v) (j : Fin (S.N k)) :
        ‖X t j-Y t j‖ ≤ η ∧ ‖Z t j-Y t j‖ ≤ 2*η ∧ ‖X t j-Y t j‖ ≤ D' ∧ ‖X t j-Z t j‖ ≤ V+exp ℓ*prev := by
      have ht' : t ∈ Icc (u:ℝ) b := ⟨ht.1.le,ht.2.trans hv.2⟩
      have ht₀ : t ∈ Icc 0 b := ⟨u.coe_nonneg.trans ht'.1,ht'.2⟩
      have hs₀ : (s:ℝ) ∈ Icc 0 b := ⟨s.coe_nonneg,(show (s:ℝ) ≤ u from hsu).trans hub⟩
      exact ⟨hstop t ht₀ j,(hpos t ht' j).2.1.trans (mul_le_mul_of_nonneg_left (hstop s hs₀ j) (by norm_num)),
        hD'.2.1 t ht₀ j,(norm_sub_le_norm_sub_add_norm_sub _ (U t j) _).trans (add_le_add (hV.2.1 t ht' j)
          ((hpos t ht' j).2.2.trans (mul_le_mul_of_nonneg_left (hprev j) (exp_pos _).le)))⟩
    have hsp' := hsp k s w i hη hηR hR₁ hcut hδ u.coe_nonneg hv.1 hvT hvδ hD'.1
      (show 0 ≤ V+exp ℓ*prev from add_nonneg hV.1 (mul_nonneg (exp_pos _).le hp)) hbounds acc.2.1
    let F := S.χ.nearForce K η (forceCutoff R)
    let Q := fun A v => batchForce sys.layout sys.inputs (S.τ k) F A v w i
    have hfour : ‖∫ t in Ioc (u:ℝ) v, Q (S.physicalRestart k s) t-Q sys.reference t‖ ≤ (A*δ)*D+sqrt (d:ℝ)*ε := by
      rcases hfirst with ⟨rfl,rfl⟩ | hlag
      · have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) v) : Q (S.physicalRestart k 0) t-Q sys.reference t = 0 := by
          dsimp only [Q,batchForce,sys]
          simp only [fun j => h₀ j t ⟨ht.1.le,ht.2.trans hvT⟩,sub_self]
        simp only [NNReal.coe_zero]
        rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioc he,integral_zero,norm_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg hA hδ.le) hD.1) (mul_nonneg (sqrt_nonneg _) hε)
      · have hne : s ≠ u := by intro h; rw [h,sub_self] at hlag; linarith
        have h := h₄ i hlag hv.1 hvT ((sub_le_sub_right hv.2 _).trans (hlen.trans (min_le_right ..))) hvδ hε
          (fun j => hD.2.1 s ⟨s.coe_nonneg,hsu⟩ j) (acc.2.2 hne)
        exact h.trans_eq (by change sqrt (d:ℝ)*(ε+Cm*δ*D) = _; dsimp only [A]; ring)
    have hsub : Ioc (u:ℝ) v ⊆ Ioc (u:ℝ) b := fun _ h => ⟨h.1,h.2.trans hv.2⟩
    have hsubT : Ioc (u:ℝ) b ⊆ Ioc 0 T := fun _ h => ⟨u.coe_nonneg.trans_lt h.1,h.2.trans hb⟩
    have hcoef := setIntegral_mono_set (hli.mono_set hsubT)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hl t (hsubT ht))) (Filter.Eventually.of_forall hsub)
    have hlast : ‖∫ t in Ioc (u:ℝ) v, S.referenceField k t (Y t i)-S.referenceField k t (U t i)‖ ≤ ℓ*exp ℓ*D := by
      have h := norm_integral_slope ((hli.mono_set hsubT).mono_set hsub) (M := exp ℓ*D)
        (f := fun t => S.referenceField k t (Y t i)-S.referenceField k t (U t i)) (fun t ht => by
          have h' := (hfield k t (hsubT (hsub ht)) _ _).trans (mul_le_mul_of_nonneg_left
            ((norm_sub_rev (Y t i) (U t i)).le.trans (hFM t ⟨ht.1.le,ht.2.trans hv.2⟩ i)) (hl t (hsubT (hsub ht))))
          exact h'.trans_eq (mul_comm ..))
      have hg : (∫ t in Ioc (u:ℝ) v, l t) ≤ ℓ := by
        change _ ≤ 2*∫ t in Ioc (u:ℝ) b, l t
        linarith only [hcoef,hℓ]
      exact h.trans ((mul_le_mul_of_nonneg_left hg (mul_nonneg (exp_pos _).le hD.1)).trans_eq
        (by change exp ℓ*D*ℓ = ℓ*exp ℓ*D; ring))
    exact (hrows i v ⟨hv.1,hvT⟩).trans (add_le_add (add_le_add (add_le_add (add_le_add hbase hsp'.1) hsp'.2) hfour) hlast)
  have hstep := stopped_window_step X Y U i₀ u.coe_nonneg hub hη.le hℓ hf hp (mul_nonneg hA hδ.le)
    hstop hFM habs ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hℓ') (show 0 ≤ 4*a by positivity)).trans hmem) hrow
  apply hstep.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (add_nonneg hD.1 hp)
  change 1+(8*f*exp ℓ+4*(A*δ)+5*ℓ*exp ℓ) ≤ _
  have hℓ₀ : 0 ≤ ℓ := hℓ
  have h₁ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hℓ') (show 0 ≤ 8*f by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hℓ') (show 0 ≤ 5*ℓ by positivity)
  linarith only [h₁,h₂]

end RBMProof
