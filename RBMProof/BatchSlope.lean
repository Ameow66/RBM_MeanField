module

public import RBMProof.ReferenceBlock

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open Real (log)
namespace RBMProof

variable {d N p : ℕ}

theorem batch_increment_weighted (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N)
    {F : Space d → Space d} {X Y : Configuration d N} {w : Fin N → ℝ} {M : ℝ}
    (h : ∀ j ∈ b.partners π i, ‖F (X i-X j)-F (Y i-Y j)‖ ≤ M*w j) :
    ‖configurationForce b F π X i-configurationForce b F π Y i‖ ≤ M*batchScalar b π i w := by
  simp only [configurationForce,← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (((p-1:ℕ):ℝ)⁻¹) by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum h)) (by positivity)).trans_eq
  rw [← Finset.mul_sum,batchScalar]; ring

def configurationSlope (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N) (a : ℝ) (Z : Configuration d N) :=
  batchScalar b π i (fun j => cappedPower a d (Z i-Z j))

theorem CriticalBounds.batch_envelopes {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) :
    ∃ C ≥ (0:ℝ), ∀ η R : ℝ, 0 < η → η ≤ R → 4*η ≤ R/2 →
    ∀ {N p : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N)
      (X Y Z : Configuration (n+1) N) {D : ℝ}, (∀ j, ‖X j-Z j‖ ≤ 2*η) →
      (∀ j, ‖Y j-Z j‖ ≤ 2*η) → (∀ j, ‖X j-Y j‖ ≤ D) →
      (let F := χ.farForce K η R
       ‖configurationForce b F π X i-configurationForce b F π Y i‖ ≤
         (2*C*D)*configurationSlope b π i R Z) ∧
      (let H := χ.nearForce K η (forceCutoff R)
       ‖configurationForce b H π X i-configurationForce b H π Y i‖ ≤
         (2*C*D)*configurationSlope b π i η Z) := by
  obtain ⟨C,hC,h⟩ := hK.split_envelopes χ (c := 4) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro η R hη hR hc N p b π i X Y Z D hX hY hD
  have pair {A A' : Configuration (n+1) N} {D : ℝ} (h : ∀ j, ‖A j-A' j‖ ≤ D) (j : Fin N) :
      ‖(A i-A j)-(A' i-A' j)‖ ≤ 2*D := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans ((add_le_add (h i) (h j)).trans_eq (two_mul _).symm)
  have hh (j : Fin N) := h η R hη hR hc (Z i-Z j) (X i-X j) (Y i-Y j)
    ((pair hX j).trans_eq (by ring)) ((pair hY j).trans_eq (by ring))
  have bound {m q a : ℝ} (ha : 0 < a) {z : Space (n+1)} (hh : m*(a+‖z‖)^(n+1) ≤ C*q)
      (hq : q ≤ 2*D) : m ≤ (2*C*D)*cappedPower a (n+1) z := by
    have hp := pow_pos (add_pos_of_pos_of_nonneg ha (norm_nonneg z)) (n+1)
    rw [cappedPower,← div_eq_mul_inv,le_div_iff₀ hp]
    exact hh.trans ((mul_le_mul_of_nonneg_left hq hC).trans_eq (by ring))
  exact ⟨batch_increment_weighted b π i (fun j _ => bound (hη.trans_le hR) (hh j).1 (pair hD j)),
    batch_increment_weighted b π i (fun j _ => bound hη (hh j).2 (pair hD j))⟩

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.referenceSlope (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (a : ℝ)
    (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  configurationSlope sys.layout (sys.inputs.shuffle ⌊t/S.τ k⌋₊ w) i a (sys.reference t w)

theorem SequenceData.slope_integrable (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {a : ℝ} (ha : 0 < a)
    (i : Fin (S.N k)) (w : S.Ω k) (s t : ℝ) :
    IntegrableOn (fun v => S.referenceSlope k a i v w) (Ioc s t) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  have hY (j : Fin (S.N k)) : Measurable (fun t => sys.reference t w j) :=
    (sys.reference_measurable j).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (cappedPower (d := n+1) a (n+1)) := by unfold cappedPower; fun_prop
  apply (integrableOn_const (C := (a^(n+1))⁻¹) measure_Ioc_lt_top.ne).mono'
    (measurable_batchScalar_schedule sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) i
      (fun j => hm.comp ((hY i).sub (hY j)))).aestronglyMeasurable
  refine ae_of_all _ fun v => batchScalar_bound sys.layout (S.admissible k).1 _ i
    (f := fun j => cappedPower a (n+1) (sys.reference v w i-sys.reference v w j)) (fun j _ => ?_)
  unfold cappedPower
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le (le_add_of_nonneg_right (norm_nonneg _)) _)

theorem SequenceData.slope_from_centered (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ C > (0:ℝ), ∀ a > 0, a ≤ 1 → ∀ k (i : Fin (S.N k)) (w : S.Ω k) {s t : ℝ},
      0 ≤ s → s ≤ t → t ≤ T →
      (∫ v in Ioc s t, S.referenceSlope k a i v w) ≤
        |∫ v in Ioc s t, S.referenceBatchError k (cappedPower a (n+1)) i v w|+(t-s)*(C*(1+log 2-log a)) := by
  obtain ⟨C,hC,hh⟩ := S.reference_slope_bounds
  refine ⟨C,hC,?_⟩
  intro a ha ha' k i w s t hs hst ht
  let _ := S.measurableSpace k
  let sys := S.system k
  let g := cappedPower (d := n+1) a (n+1)
  let c (v : ℝ) := ∫ z, sys.density v z*g (sys.reference v w i-z)
  have hgc : Measurable g := by unfold g cappedPower; fun_prop
  have hmY := (sys.reference_measurable i).comp (measurable_id.prodMk (measurable_const (a := w)))
  have hmc : Measurable c := (((sys.density_measurable).mul (hgc.comp ((hmY.comp measurable_fst).sub measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  let A := C*(1+log 2-log a)
  have hc v (hv : v ∈ Ioc s t) : |c v| ≤ A := by
    have hv' : v ∈ Icc 0 T := ⟨hs.trans hv.1.le,hv.2.trans ht⟩
    have hn : 0 ≤ c v := integral_nonneg (fun z => mul_nonneg (sys.density_nonneg v hv' z)
      (by dsimp only [g,cappedPower]; positivity))
    rw [abs_of_nonneg hn]
    exact ((hh a ha ha').2 k v hv' _).1
  have hI : IntegrableOn c (Ioc s t) := (integrableOn_const (C := A) measure_Ioc_lt_top.ne).mono' hmc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hc))
  have he (v : ℝ) (hv : v ∈ Ioc s t) : S.referenceBatchError k g i v w = S.referenceSlope k a i v w-c v := by
    have hv' : v ∈ Icc 0 T := ⟨hs.trans hv.1.le,hv.2.trans ht⟩
    simp only [SequenceData.referenceBatchError,SequenceData.referenceCentered,ite_eq_left hv',SequenceData.referenceSlope,
      configurationSlope,batchScalar_sub,batchScalar_const _ (S.admissible k).1,c,g,sys]
  have hInt := setIntegral_congr_fun (μ := volume) measurableSet_Ioc he
  rw [integral_sub (S.slope_integrable k ha i w s t) hI] at hInt
  have hm := norm_integral_le_of_norm_le_const (C := A) (μ := volume.restrict (Ioc s t))
    (f := c) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hc))
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hst,Real.norm_eq_abs] at hm
  change _ ≤ |∫ v in Ioc s t, S.referenceBatchError k g i v w|+(t-s)*A
  linarith only [hInt,hm,le_abs_self (∫ v in Ioc s t, c v),le_abs_self (∫ v in Ioc s t, S.referenceBatchError k g i v w)]

end RBMProof
