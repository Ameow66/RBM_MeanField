module

public import RBMProof.RestartBlock

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
local instance meanBlockPermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

def SequenceData.restartPartnerMean (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (g : Space (n+1) → ℝ) (i j : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let Z := (S.system k).inputs.futureNoise s
  ∫ z, S.restartDifference k s i j g (t,(S.restartStarts k s w,Z i w),z) ∂(S.P k).map (Z j)

def SequenceData.restartBatchMean (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (g : Space (n+1) → ℝ) (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  batchScalar sys.layout (sys.inputs.shuffle ⌊t/S.τ k⌋₊ w) i (fun j => S.restartPartnerMean k s g i j t w)

theorem SequenceData.measurable_restartPartnerMean (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0) (i j : Fin (S.N k))
    {g : Space (n+1) → ℝ} (hg : Measurable g) (w : S.Ω k) :
    Measurable (fun t => S.restartPartnerMean k s g i j t w) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let Q := (S.P k).map ((S.system k).inputs.futureNoise s j)
  let _ : IsProbabilityMeasure Q := (hasLaw_map ((S.system k).law.futureNoise_aemeasurable s j)).isProbabilityMeasure_iff.1 inferInstance
  have h := (S.measurable_restartDifference hK k s i j hg).comp
    (measurable_fst.prodMk ((measurable_const (a := (S.restartStarts k s w,(S.system k).inputs.futureNoise s i w))).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right' (ν := Q) |>.measurable

theorem SequenceData.restart_partner_mean_bound (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (s t : ℝ≥0), (t:ℝ) ≤ T → (t:ℝ)-s ≤ H →
      ∀ {δ η : ℝ}, 0 < δ → δ ≤ (t:ℝ)-s → 0 < η → η ≤ δ^((((n+1:ℕ):ℝ)+1)/2) →
      ∀ (i j : Fin (S.N k)) (w : S.Ω k) (L : Space (n+1) →L[ℝ] ℝ),
      letI := S.measurableSpace k
      let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
      let sys := S.system k
      let D := fun j => ‖sys.particle s w j-sys.reference s w j‖
      |S.restartPartnerMean k s (fun z => L (F z)) i j t w| ≤ ‖L‖*C*(D j+2*D i) := by
  obtain ⟨H,hH,C,hC,hmean⟩ := S.restart_mean_after_lag hK hσ hT
  refine ⟨H,hH,C,hC,?_⟩
  intro k s t ht hlen δ η hδ hlag hη hR i j w L
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let Z := sys.inputs.futureNoise s
  let Q := (S.P k).map (Z j)
  let _ : IsProbabilityMeasure Q := (hasLaw_map (sys.law.futureNoise_aemeasurable s j)).isProbabilityMeasure_iff.1 inferInstance
  let Y := S.referenceMap k s t
  let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
  let G (x a : Space (n+1)) (z : Fin (n+1) → NoiseSamples) := F (Y (a,Z i w)-Y (x,z))
  have hR' := rpow_pos_of_pos hδ ((((n+1:ℕ):ℝ)+1)/2)
  obtain ⟨hmθ,hθ,_,_⟩ := forceCutoff_properties (d := n+1) hR'
  obtain ⟨B,hB,hb⟩ := hK.uniform_force_size S.χ
  have hI (x a : Space (n+1)) : Integrable (G x a) Q := by
    apply (integrable_const (B/η^n)).mono'
    · exact ((hmθ.smul (S.χ.measurable_force hK.measurable η)).comp
        (measurable_const.sub ((S.measurable_referenceMap hK k s).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      dsimp only [G,F,Mollifier.nearForce]
      rw [norm_smul]
      simpa using mul_le_mul (hθ _) (hb η hη _) (norm_nonneg _) zero_le_one
  let x := sys.particle s w
  let x' := sys.reference s w
  change |∫ z, L (G (x j) (x i) z)-L (G (x' j) (x' i) z) ∂Q| ≤ _
  rw [integral_sub (L.integrable_comp (hI _ _)) (L.integrable_comp (hI _ _)),L.integral_comp_comm (hI _ _),
    L.integral_comp_comm (hI _ _),← map_sub]
  have h := hmean k j s t ht hlen hδ hlag hη hR (x j) (x' j) (x i) (x' i) (Z i w)
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_assoc ..).symm)

theorem SequenceData.restart_integrated_mean (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (s : ℝ≥0) {a b δ η D : ℝ},
      0 < δ → δ ≤ a-s → a ≤ b → b ≤ T → b-s ≤ H → b-a ≤ δ →
      0 < η → η ≤ δ^((((n+1:ℕ):ℝ)+1)/2) → ∀ i w (L : Space (n+1) →L[ℝ] ℝ),
      letI := S.measurableSpace k
      let sys := S.system k
      let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
      (∀ j, ‖sys.particle s w j-sys.reference s w j‖ ≤ D) →
      |∫ t in Ioc a b, S.restartBatchMean k s (fun z => L (F z)) i t w| ≤ ‖L‖*C*δ*D := by
  obtain ⟨H,hH,C,hC,hmean⟩ := S.restart_partner_mean_bound hK hσ hT
  refine ⟨H,hH,3*C,by positivity,?_⟩
  intro k s a b δ η D hδ hlag hab hbT hlen hwidth hη hR i w L
  dsimp only
  intro hD
  let _ := S.measurableSpace k
  let sys := S.system k
  let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
  let g (t : ℝ) := S.restartBatchMean k s (fun z => L (F z)) i t w
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD i)
  have hb (t : ℝ) (ht : t ∈ Ioc a b) : ‖g t‖ ≤ ‖L‖*C*(3*D) := by
    let t' := NNReal.mk t (show 0 ≤ t by linarith [s.coe_nonneg,ht.1])
    apply batchScalar_bound sys.layout (S.admissible k).1
    intro j _
    have h := hmean k s t' (ht.2.trans hbT) ((sub_le_sub_right ht.2 _).trans hlen) hδ
      (hlag.trans (sub_le_sub_right ht.1.le _)) hη hR i j w L
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hD i,hD j]) (by positivity))
  have h := norm_integral_le_of_norm_le_const (f := g) (C := ‖L‖*C*(3*D)) (μ := volume.restrict (Ioc a b))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hb))
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hab] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hwidth (by positivity)).trans_eq (by ring))

end RBMProof
