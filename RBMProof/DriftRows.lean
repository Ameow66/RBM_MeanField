module

public import RBMProof.DriftDecomposition
public import RBMProof.BatchSlope

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem projection_norm_le_one {d : ℕ} (c : Fin d) : ‖(EuclideanSpace.proj c : Space d →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x c

theorem batchForce_measurable_time {d N p : ℕ} {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω)
    (τ : ℝ) {F : Space d → Space d} (hF : Measurable F) {Y : Paths d N Ω} (w : Ω)
    (hY : ∀ i, Measurable (fun t => Y t w i)) (i : Fin N) : Measurable (fun t => batchForce b D τ F Y t w i) := by
  let ψ (q : ℝ × ℕ) := ((p-1:ℕ):ℝ)⁻¹ • ∑ j ∈ b.partners (D.shuffle q.2 w) i, F (Y q.1 w i-Y q.1 w j)
  have hm : Measurable ψ := by
    apply measurable_from_prod_countable_left
    intro r
    have hsum : Measurable (fun t => ∑ j ∈ b.partners (D.shuffle r w) i, F (Y t w i-Y t w j)) :=
      Finset.measurable_fun_sum _ (fun j _ => hF.comp ((hY i).sub (hY j)))
    change Measurable (fun t => ((p-1:ℕ):ℝ)⁻¹ • ∑ j ∈ b.partners (D.shuffle r w) i, F (Y t w i-Y t w j))
    exact hsum.const_smul (((p-1:ℕ):ℝ)⁻¹)
  change Measurable (fun t : ℝ => ψ (t,⌊t/τ⌋₊))
  exact hm.comp (measurable_id.prodMk ((measurable_id.div_const τ).nat_floor))

theorem integrable_batchForce {d N p : ℕ} {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω)
    (hp : 2 ≤ p) (τ : ℝ) {F : Space d → Space d} (hm : Measurable F) {B : ℝ} (hb : ∀ z, ‖F z‖ ≤ B)
    {Y : Paths d N Ω} (w : Ω) (hY : ∀ i, Measurable (fun t => Y t w i)) (i : Fin N) (s t : ℝ) :
    IntegrableOn (fun v => batchForce b D τ F Y v w i) (Ioc s t) := by
  apply (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono' (batchForce_measurable_time b D τ hm w hY i).aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  let A := b.partners (D.shuffle ⌊v/τ⌋₊ w) i
  have hpos : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [batchForce,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),← div_eq_inv_mul,div_le_iff₀ hpos]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (s := A) (fun j _ => hb (Y v w i-Y v w j))).trans_eq (by simp [A,mul_comm]))

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.measurable_physicalRestart (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0) (w : S.Ω k) (i : Fin (S.N k)) :
    Measurable (fun v => S.physicalRestart k s v w i) :=
  (S.measurable_referenceMap hK k s).comp (measurable_id.prodMk measurable_const)

theorem SequenceData.baseline_integral (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (w : S.Ω k) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) {ε : ℝ} (hε : 0 ≤ ε) :
    letI := S.measurableSpace k
    let sys := S.system k
    let F := S.χ.force K ((S.N k:ℝ)^(-β))
    (∀ c : Fin (n+1), |∫ v in Ioc s t, S.referenceBatchError k (fun z => F z c) i v w| ≤ ε) →
    ‖∫ v in Ioc s t, batchForce sys.layout sys.inputs (S.τ k) F sys.reference v w i-
      S.referenceField k v (sys.reference v w i)‖ ≤ sqrt ((n+1:ℕ):ℝ)*ε := by
  let _ := S.measurableSpace k
  dsimp only
  intro hcoord
  let sys := S.system k
  let F := S.χ.force K ((S.N k:ℝ)^(-β))
  have hN : 0 < (S.N k:ℝ) := by exact_mod_cast (show 0 < S.N k by have h := S.admissible k; omega)
  obtain ⟨B,hB,L,hL,hf,_⟩ := hK.fixed_scale S.χ (rpow_pos_of_pos hN (-β))
  have hmY j := (sys.reference_measurable j).comp (measurable_id.prodMk (measurable_const (a := w)))
  have hI := integrable_batchForce sys.layout sys.inputs (S.admissible k).1 (S.τ k)
    (S.χ.measurable_force hK.measurable _) hf w (Y := sys.reference) hmY i s t
  obtain ⟨D,_,hD⟩ := S.referenceField_bounded hK
  have hI' : IntegrableOn (fun v => S.referenceField k v (sys.reference v w i)) (Ioc s t) :=
    (integrableOn_const (C := D) measure_Ioc_lt_top.ne).mono' ((S.referenceField_measurable hK k).comp
      (measurable_id.prodMk (hmY i))).aestronglyMeasurable (ae_of_all _ fun v => hD k v _)
  apply space_norm_of_coordinates _ hε
  intro c
  let proj := (EuclideanSpace.proj c : Space (n+1) →L[ℝ] ℝ)
  let G := fun v => batchForce sys.layout sys.inputs (S.τ k) F sys.reference v w i-S.referenceField k v (sys.reference v w i)
  change |proj (∫ v in Ioc s t, G v)| ≤ _
  have hi : IntegrableOn G (Ioc s t) := hI.sub hI'
  rw [← proj.integral_comp_comm hi]
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioc (fun v (hv : v ∈ Ioc s t) =>
    S.baseline_projection hK k i w (show v ∈ Icc 0 T from ⟨hs.trans hv.1.le,hv.2.trans ht⟩) proj)
  exact (congrArg abs he).le.trans (hcoord c)

theorem SequenceData.restart_batch_integrability (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0) (i : Fin (S.N k)) (w : S.Ω k)
    {g : Space (n+1) → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ z, |g z| ≤ B) (a b : ℝ) :
    IntegrableOn (fun v => S.restartBatchError k s g i v w) (Ioc a b) ∧
      IntegrableOn (fun v => S.restartBatchMean k s g i v w) (Ioc a b) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  have hc j := S.restartCentered_bounds hK k s hg hb i j w
  have hm (j : Fin (S.N k)) (v : ℝ) : |S.restartPartnerMean k s g i j v w| ≤ 2*B := by
    let Q := (S.P k).map (sys.inputs.futureNoise s j)
    let _ : IsProbabilityMeasure Q := (hasLaw_map (sys.law.futureNoise_aemeasurable s j)).isProbabilityMeasure_iff.1 inferInstance
    let A := (S.restartStarts k s w,sys.inputs.futureNoise s i w)
    have h := norm_integral_le_of_norm_le_const (C := 2*B) (μ := Q) (f := fun z => S.restartDifference k s i j g (v,A,z))
      (ae_of_all _ fun z => (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul _).symm))
    change |∫ z, S.restartDifference k s i j g (v,A,z) ∂Q| ≤ 2*B
    simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using h
  constructor
  · apply (integrableOn_const (C := 4*B) measure_Ioc_lt_top.ne).mono'
      (measurable_batchScalar_schedule sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) i
        (fun j => (hc j).1)).aestronglyMeasurable
    exact ae_of_all _ fun t => batchScalar_bound sys.layout (S.admissible k).1 _ i (fun j _ => (hc j).2 t)
  · apply (integrableOn_const (C := 2*B) measure_Ioc_lt_top.ne).mono'
      (measurable_batchScalar_schedule sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) i
        (fun j => S.measurable_restartPartnerMean hK k s i j hg w)).aestronglyMeasurable
    exact ae_of_all _ fun t => batchScalar_bound sys.layout (S.admissible k).1 _ i (fun j _ => hm j t)

theorem SequenceData.old_restart_integral (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (s : ℝ≥0) {δ η : ℝ}, (s:ℝ) ≤ T →
    0 < δ → 0 < η → η ≤ δ^((((n+1:ℕ):ℝ)+1)/2) →
    letI := S.measurableSpace k
    let sys := S.system k
    let Z := S.physicalRestart k s
    let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
    ∀ᵐ w ∂S.P k, ∀ i {a b D ε : ℝ}, δ ≤ a-s → a ≤ b → b ≤ T → b-s ≤ H → b-a ≤ δ → 0 ≤ ε →
      (∀ j, ‖sys.particle s w j-sys.reference s w j‖ ≤ D) →
      (∀ c : Fin (n+1), |∫ v in Ioc a b, S.restartBatchError k s (fun z => F z c) i v w| ≤ ε) →
      ‖∫ v in Ioc a b, batchForce sys.layout sys.inputs (S.τ k) F Z v w i-
        batchForce sys.layout sys.inputs (S.τ k) F sys.reference v w i‖ ≤ sqrt ((n+1:ℕ):ℝ)*(ε+C*δ*D) := by
  obtain ⟨H,hH,C,hC,hmean⟩ := S.restart_integrated_mean hK hσ hT
  refine ⟨H,hH,C,hC,?_⟩
  intro k s δ η hs hδ hη hR
  let _ := S.measurableSpace k
  let sys := S.system k
  let F := S.χ.nearForce K η (forceCutoff (δ^((((n+1:ℕ):ℝ)+1)/2)))
  let Z := S.physicalRestart k s
  let proj (c : Fin (n+1)) := (EuclideanSpace.proj c : Space (n+1) →L[ℝ] ℝ)
  have hall := ae_all_iff.2 (fun c => S.restart_projection hK k hs F (proj c))
  filter_upwards [hall] with w hw
  intro i a b D ε hlag hab hbT hlen hwidth hε hD hcoord
  obtain ⟨A,hA,hAB⟩ := hK.uniform_force_size S.χ
  obtain ⟨hmθ,hθ,_,_⟩ := forceCutoff_properties (d := n+1) (rpow_pos_of_pos hδ ((((n+1:ℕ):ℝ)+1)/2))
  have hmF : Measurable F := hmθ.smul (S.χ.measurable_force hK.measurable _)
  have hb (z : Space (n+1)) : ‖F z‖ ≤ A/η^n := by
    dsimp only [F,Mollifier.nearForce]; rw [norm_smul]
    simpa using mul_le_mul (hθ z) (hAB η hη z) (norm_nonneg _) zero_le_one
  have hI₁ := integrable_batchForce sys.layout sys.inputs (S.admissible k).1 (S.τ k) hmF hb w
    (Y := Z) (S.measurable_physicalRestart hK k s w) i a b
  have hI₂ := integrable_batchForce sys.layout sys.inputs (S.admissible k).1 (S.τ k) hmF hb w (Y := sys.reference)
    (fun j => (sys.reference_measurable j).comp (measurable_id.prodMk measurable_const)) i a b
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD i)
  apply space_norm_of_coordinates _ (by positivity)
  intro c
  let g := fun z => proj c (F z)
  let G := fun v => batchForce sys.layout sys.inputs (S.τ k) F Z v w i-batchForce sys.layout sys.inputs (S.τ k) F sys.reference v w i
  have hi : IntegrableOn G (Ioc a b) := hI₁.sub hI₂
  have hg : Measurable g := (proj c).continuous.measurable.comp hmF
  have hraw z : |g z| ≤ A/η^n := (PiLp.norm_apply_le (F z) c).trans (hb z)
  have hcen := S.restart_batch_integrability hK k s i w hg hraw a b
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioc (fun t (ht : t ∈ Ioc a b) =>
    hw c i t (show t ∈ Icc (s:ℝ) T from ⟨by linarith [ht.1],ht.2.trans hbT⟩))
  change |proj c (∫ v in Ioc a b, G v)| ≤ _
  rw [← (proj c).integral_comp_comm hi]
  change (∫ v in Ioc a b, proj c (G v)) = ∫ v in Ioc a b, S.restartBatchError k s g i v w+S.restartBatchMean k s g i v w at he
  rw [he,integral_add hcen.1 hcen.2]
  apply (abs_add_le ..).trans (add_le_add (hcoord c) ?_)
  apply (hmean k s hδ hlag hab hbT hlen hwidth hη hR i w (proj c) hD).trans
  have hp := mul_le_mul_of_nonneg_right (projection_norm_le_one c) (show 0 ≤ C*δ*D by positivity)
  linarith only [hp]

end RBMProof
