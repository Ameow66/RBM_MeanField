module

public import RBMProof.StoppedStep
public import RBMProof.AccuracyProbability

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.initial_window (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    let sys := S.system k
    ∀ᵐ w ∂S.P k, S.errorUpTo k w 0 = 0 ∧ ∀ j, sys.particle 0 w j = S.physicalRestart k 0 0 w j := by
  let _ := S.measurableSpace k
  let sys := S.system k
  have hT := (S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2
  let i₀ : Fin (S.N k) := ⟨0,by have h := S.admissible k; omega⟩
  filter_upwards [sys.displacement,S.restart_increments hK k 0] with w hw hz
  have he (j : Fin (S.N k)) : sys.particle 0 w j-sys.reference 0 w j = 0 := by simpa using hw j 0 ⟨le_rfl,hT.le⟩
  let f := fun t j => sys.particle t w j-sys.reference t w j
  have h (t : ℝ) (ht : t ∈ Icc 0 0) (j : Fin (S.N k)) : ‖f t j‖ ≤ 0 := by
    rw [le_antisymm ht.2 ht.1]; simp [f,he j]
  have hb := windowSup_bounds f (le_refl (0:ℝ)) i₀ h
  exact ⟨le_antisymm (hb.2.2 _ h) hb.1,fun j => (hz j (sys.particle 0 w j)).1.symm⟩

theorem SequenceData.fresh_window_bounds (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T) :
    letI := S.measurableSpace k
    let sys := S.system k
    ∀ᵐ w ∂S.P k, ∀ b ∈ Icc (s:ℝ) T, 0 ≤ S.freshError k w s b ∧
      ∀ v ∈ Icc (s:ℝ) b, ∀ j, ‖sys.particle v w j-S.physicalRestart k s v w j‖ ≤ S.freshError k w s b := by
  let _ := S.measurableSpace k
  let sys := S.system k
  let G := S.χ.force K ((S.N k:ℝ)^(-β))
  have hN : 0 < (S.N k:ℝ) := by exact_mod_cast (show 0 < S.N k by have h := S.admissible k; omega)
  let i₀ : Fin (S.N k) := ⟨0,by have h := S.admissible k; omega⟩
  obtain ⟨B,hB,_,_,hb,_⟩ := hK.fixed_scale S.χ (rpow_pos_of_pos hN (-β))
  obtain ⟨C,hC,hc⟩ := S.referenceField_bounded hK
  filter_upwards [S.particle_restart_error hK k hs] with w hw
  intro b hb'
  let f (t : ℝ) (j : Fin (S.N k)) := sys.particle t w j-S.physicalRestart k s t w j
  have hsize (v : ℝ) (hv : v ∈ Icc (s:ℝ) b) (j : Fin (S.N k)) : ‖f v j‖ ≤ (B+C)*T := by
    have hpt (r : ℝ) : ‖batchForce sys.layout sys.inputs (S.τ k) G sys.particle r w j-
        S.referenceField k r (S.physicalRestart k s r w j)‖ ≤ B+C := by
      apply (norm_sub_le ..).trans (add_le_add ?_ (hc k r _))
      have hp : 0 < ((S.p k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < S.p k-1 by have h := S.admissible k; omega)
      rw [batchForce,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_iff₀ hp]
      apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => hb _)).trans_eq ?_)
      simp [mul_comm]
    have h := norm_integral_le_of_norm_le_const (C := B+C) (μ := volume.restrict (Ioc (s:ℝ) v)) (ae_of_all _ hpt)
    rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hv.1] at h
    dsimp only [f]
    rw [hw j v ⟨hv.1,hv.2.trans hb'.2⟩]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2,hb'.2,s.coe_nonneg]) (add_nonneg hB hC))
  have h := windowSup_bounds f hb'.1 i₀ hsize
  exact ⟨h.1,h.2.1⟩

theorem SequenceData.accuracy_on_block (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (w : S.Ω k)
    {δ η R ε b : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) (r : ℕ) (hr : r < ⌈T/δ⌉₊)
    (hb : b ≤ blockTime T δ (r+1)) (h : S.criticalAccuracy k δ η R ε w) :
    S.localAccuracy k w (blockTime T δ (r-1)).toNNReal (blockTime T δ r).toNNReal b δ η R ε := by
  obtain ⟨hz,_,_,ht,_,_⟩ := block_geometry hT hδ
  intro v hv i
  have hu : ((blockTime T δ r).toNNReal:ℝ) = blockTime T δ r := by simp [Real.toNNReal_of_nonneg (ht r).1]
  have hv' : v ∈ Icc (blockTime T δ r) (blockTime T δ (r+1)) := ⟨hu ▸ hv.1,hv.2.trans hb⟩
  dsimp only
  rw [hu]
  refine ⟨fun c => h.1.1 c r hr i v hv',?_,?_⟩
  · intro a ha
    rcases (show a = η ∨ a = R by simpa using ha) with rfl | rfl
    · exact h.2.1 r hr i v hv'
    · exact h.2.2 r hr i v hv'
  · intro hne c
    cases r with
    | zero => exact False.elim (hne rfl)
    | succ r => exact h.1.2 c r hr i v hv'

end RBMProof
