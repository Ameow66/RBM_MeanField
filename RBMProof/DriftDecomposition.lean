module

public import RBMProof.PhysicalRestart
public import RBMProof.RestartMeanBlock

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem batchForce_project {d N p : ℕ} {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω)
    (τ : ℝ) (F : Space d → Space d) (Y : Paths d N Ω) (t : ℝ) (w : Ω) (i : Fin N) (L : Space d →L[ℝ] ℝ) :
    L (batchForce b D τ F Y t w i) =
      batchScalar b (D.shuffle ⌊t/τ⌋₊ w) i (fun j => L (F (Y t w i-Y t w j))) := by
  simp only [batchForce,batchScalar,map_smul,map_sum,smul_eq_mul]

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.baseline_projection (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (w : S.Ω k) {t : ℝ}
    (ht : t ∈ Icc 0 T) (L : Space (n+1) →L[ℝ] ℝ) :
    letI := S.measurableSpace k
    let sys := S.system k
    let F := S.χ.force K ((S.N k:ℝ)^(-β))
    L (batchForce sys.layout sys.inputs (S.τ k) F sys.reference t w i-S.referenceField k t (sys.reference t w i)) =
      S.referenceBatchError k (fun z => L (F z)) i t w := by
  let _ := S.measurableSpace k
  let sys := S.system k
  let F := S.χ.force K ((S.N k:ℝ)^(-β))
  let u := sys.density t
  let x := sys.reference t w i
  obtain ⟨_,_,hu⟩ := S.bounded_marginals
  have hD := hu k t ht
  have hN : 0 < (S.N k:ℝ) := by exact_mod_cast (show 0 < S.N k by have h := S.admissible k; omega)
  obtain ⟨B,hB,L',hL,hf,_⟩ := hK.fixed_scale S.χ (rpow_pos_of_pos hN (-β))
  have hI : Integrable (fun y => u y • F (x-y)) := (hD.integrable.mul_const B).mono'
    (hD.measurable.smul ((S.χ.measurable_force hK.measurable _).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hD.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hf _) (hD.nonneg _))
  have hmean : L (S.referenceField k t x) = ∫ y, u y*L (F (x-y)) := by
    simp only [SequenceData.referenceField,ite_eq_left ht,meanForce,densityForce]
    rw [← L.integral_comp_comm hI]
    simp only [map_smul,smul_eq_mul]
  dsimp only
  rw [map_sub,batchForce_project,hmean]
  simp only [SequenceData.referenceBatchError,SequenceData.referenceCentered,ite_eq_left ht,batchScalar_sub]
  change _ - (∫ y, u y*L (F (x-y))) = _ - batchScalar sys.layout _ i (fun _ => ∫ y, u y*L (F (x-y)))
  rw [batchScalar_const _ (S.admissible k).1]

theorem SequenceData.restart_projection (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ T) (F : Space (n+1) → Space (n+1)) (L : Space (n+1) →L[ℝ] ℝ) :
    letI := S.measurableSpace k
    let sys := S.system k
    let Z := S.physicalRestart k s
    ∀ᵐ w ∂S.P k, ∀ i t, t ∈ Icc (s:ℝ) T →
      L (batchForce sys.layout sys.inputs (S.τ k) F Z t w i-
        batchForce sys.layout sys.inputs (S.τ k) F sys.reference t w i) =
      S.restartBatchError k s (fun z => L (F z)) i t w+
        S.restartBatchMean k s (fun z => L (F z)) i t w := by
  let _ := S.measurableSpace k
  let sys := S.system k
  let g := fun z => L (F z)
  filter_upwards [S.reference_after_restart hK k hs] with w hw
  intro i t ht
  have hpair (j : Fin (S.N k)) : S.restartCentered k s g i j t w =
      (g (S.physicalRestart k s t w i-S.physicalRestart k s t w j)-g (sys.reference t w i-sys.reference t w j))-
      S.restartPartnerMean k s g i j t w := by
    rw [hw i t ht,hw j t ht]
    rfl
  rw [map_sub,batchForce_project,batchForce_project,← batchScalar_sub]
  change _ = batchScalar _ _ i (fun j => S.restartCentered k s g i j t w)+batchScalar _ _ i (fun j => S.restartPartnerMean k s g i j t w)
  simp_rw [hpair]
  simp only [batchScalar_sub,sub_add_cancel,g,sys]

theorem space_norm_of_coordinates {d : ℕ} (x : Space d) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, |x i| ≤ ε) :
    ‖x‖ ≤ sqrt (d:ℝ)*ε := by
  have hs : ∑ i, ‖x i‖^2 ≤ ∑ _ : Fin d, ε^2 := Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) _
  rw [EuclideanSpace.norm_eq]
  apply (sqrt_le_sqrt hs).trans_eq
  simp [nsmul_eq_mul,Real.sqrt_mul (Nat.cast_nonneg d),Real.sqrt_sq hε]

end RBMProof
