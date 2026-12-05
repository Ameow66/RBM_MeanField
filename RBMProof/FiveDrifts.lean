module

public import RBMProof.DriftRows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem batchForce_split {d N p : ℕ} {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (τ : ℝ)
    {G F H : Space d → Space d} (he : ∀ z, H z+F z = G z) (X : Paths d N Ω) (v : ℝ) (w : Ω) (i : Fin N) :
    batchForce b D τ H X v w i+batchForce b D τ F X v w i=batchForce b D τ G X v w i := by
  simp only [batchForce,← smul_add,← Finset.sum_add_distrib,he]

theorem five_integral_bound {d : ℕ} {s t : ℝ} (f₁ f₂ f₃ f₄ f₅ : ℝ → Space d)
    (h₁ : IntegrableOn f₁ (Ioc s t)) (h₂ : IntegrableOn f₂ (Ioc s t))
    (h₃ : IntegrableOn f₃ (Ioc s t)) (h₄ : IntegrableOn f₄ (Ioc s t)) (h₅ : IntegrableOn f₅ (Ioc s t)) :
    ‖∫ v in Ioc s t, f₁ v+f₂ v+f₃ v+f₄ v+f₅ v‖ ≤
      ‖∫ v in Ioc s t, f₁ v‖+‖∫ v in Ioc s t, f₂ v‖+‖∫ v in Ioc s t, f₃ v‖+
      ‖∫ v in Ioc s t, f₄ v‖+‖∫ v in Ioc s t, f₅ v‖ := by
  have h12 : IntegrableOn (fun v => f₁ v+f₂ v) (Ioc s t) := h₁.add h₂
  have h123 : IntegrableOn (fun v => f₁ v+f₂ v+f₃ v) (Ioc s t) := h12.add h₃
  have h1234 : IntegrableOn (fun v => f₁ v+f₂ v+f₃ v+f₄ v) (Ioc s t) := h123.add h₄
  rw [integral_add h1234 h₅,integral_add h123 h₄,integral_add h12 h₃,integral_add h₁ h₂]
  apply (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  apply (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)

theorem norm_integral_slope {d : ℕ} {s t : ℝ} {M : ℝ} {f : ℝ → Space d} {g : ℝ → ℝ}
    (hi : IntegrableOn g (Ioc s t)) (h : ∀ v ∈ Ioc s t, ‖f v‖ ≤ M*g v) :
    ‖∫ v in Ioc s t, f v‖ ≤ M*∫ v in Ioc s t, g v := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul M) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h))

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.restart_zero_reference (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    let sys := S.system k
    ∀ᵐ w ∂S.P k, ∀ i t, t ∈ Icc 0 T →
      S.physicalRestart k 0 t w i = sys.reference t w i := by
  let _ := S.measurableSpace k
  let sys := S.system k
  have hT := (S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2
  filter_upwards [sys.displacement,S.reference_after_restart hK k (s := 0) hT.le] with w he hr
  intro i t ht
  have h₀ : sys.particle 0 w i = sys.reference 0 w i := sub_eq_zero.mp (by simpa using he i 0 ⟨le_rfl,hT.le⟩)
  change S.referenceMap k 0 t (sys.particle 0 w i,sys.inputs.futureNoise 0 i w) = _
  rw [h₀]; exact (hr i t ht).symm

theorem SequenceData.five_drifts (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s u : ℝ≥0) (hu : (u:ℝ) ≤ T) {R : ℝ} (hR : 0 < R) :
    letI := S.measurableSpace k
    let sys := S.system k
    let G := S.χ.force K ((S.N k:ℝ)^(-β))
    let F := S.χ.farForce K ((S.N k:ℝ)^(-β)) R
    let H := S.χ.nearForce K ((S.N k:ℝ)^(-β)) (forceCutoff R)
    let Q := fun f Y v w i => batchForce sys.layout sys.inputs (S.τ k) f Y v w i
    let X := sys.particle
    let Y := sys.reference
    let Z := S.physicalRestart k s
    let U := S.physicalRestart k u
    ∀ᵐ w ∂S.P k, ∀ i t, t ∈ Icc (u:ℝ) T →
      ‖X t w i-U t w i‖ ≤
      ‖∫ v in Ioc (u:ℝ) t, Q G Y v w i-S.referenceField k v (Y v w i)‖+
      ‖∫ v in Ioc (u:ℝ) t, Q F X v w i-Q F Y v w i‖+
      ‖∫ v in Ioc (u:ℝ) t, Q H X v w i-Q H Z v w i‖+
      ‖∫ v in Ioc (u:ℝ) t, Q H Z v w i-Q H Y v w i‖+
      ‖∫ v in Ioc (u:ℝ) t, S.referenceField k v (Y v w i)-S.referenceField k v (U v w i)‖ := by
  let _ := S.measurableSpace k
  let sys := S.system k
  let η := (S.N k:ℝ)^(-β)
  let G := S.χ.force K η
  let F := S.χ.farForce K η R
  let H := S.χ.nearForce K η (forceCutoff R)
  let X := sys.particle
  let Y := sys.reference
  let Z := S.physicalRestart k s
  let U := S.physicalRestart k u
  have hN : 0 < (S.N k:ℝ) := by exact_mod_cast (show 0 < S.N k by have h := S.admissible k; omega)
  have hη : 0 < η := rpow_pos_of_pos hN _
  obtain ⟨B,hB,_,_,hb,_⟩ := hK.fixed_scale S.χ hη
  obtain ⟨hmθ,hθ,_,_⟩ := forceCutoff_properties (d := n+1) hR
  have hmG := S.χ.measurable_force hK.measurable η
  have hmF : Measurable F := (measurable_const.sub hmθ).smul hmG
  have hmH : Measurable H := hmθ.smul hmG
  have hbH (z : Space (n+1)) : ‖H z‖ ≤ B := by
    rw [show H z = forceCutoff R z • G z from rfl,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ _)).trans (hb _)
  have hbF (z : Space (n+1)) : ‖F z‖ ≤ 2*B := by
    change ‖(1-forceCutoff R z) • G z‖ ≤ _
    rw [norm_smul]
    have hc : ‖1-forceCutoff R z‖ ≤ 2 := (norm_sub_le (1:ℝ) (forceCutoff R z)).trans (by rw [norm_one]; linarith only [hθ z])
    exact mul_le_mul hc (hb _) (norm_nonneg _) (by norm_num)
  obtain ⟨D,hD,hbound⟩ := S.referenceField_bounded hK
  filter_upwards [S.particle_restart_error hK k hu] with w hw
  intro i t ht
  let Q (f : Space (n+1) → Space (n+1)) (A : Paths (n+1) (S.N k) (S.Ω k)) (v : ℝ) :=
    batchForce sys.layout sys.inputs (S.τ k) f A v w i
  let b (A : Paths (n+1) (S.N k) (S.Ω k)) (v : ℝ) := S.referenceField k v (A v w i)
  have hX j := (sys.particle_measurable j).comp (measurable_id.prodMk (measurable_const (a := w)))
  have hY j := (sys.reference_measurable j).comp (measurable_id.prodMk (measurable_const (a := w)))
  have hZ j := S.measurable_physicalRestart hK k s w j
  have hU j := S.measurable_physicalRestart hK k u w j
  have hQI (f : Space (n+1) → Space (n+1)) (hm : Measurable f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
      (A : Paths (n+1) (S.N k) (S.Ω k)) (hA : ∀ j, Measurable (fun v => A v w j)) :
      IntegrableOn (Q f A) (Ioc (u:ℝ) t) := integrable_batchForce sys.layout sys.inputs (S.admissible k).1
        (S.τ k) hm hb w hA i u t
  have hbI (A : Paths (n+1) (S.N k) (S.Ω k)) (hA : Measurable (fun v => A v w i)) :
      IntegrableOn (b A) (Ioc (u:ℝ) t) := (integrableOn_const (C := D) measure_Ioc_lt_top.ne).mono'
    ((S.referenceField_measurable hK k).comp (measurable_id.prodMk hA)).aestronglyMeasurable (ae_of_all _ fun v => hbound k v _)
  have hsplit (A : Paths (n+1) (S.N k) (S.Ω k)) v : Q H A v+Q F A v = Q G A v :=
    batchForce_split _ _ _ (S.χ.force_split K η R) _ _ _ _
  have he v : Q G X v-b U v = (Q G Y v-b Y v)+(Q F X v-Q F Y v)+(Q H X v-Q H Z v)+
      (Q H Z v-Q H Y v)+(b Y v-b U v) := by rw [← hsplit X,← hsplit Y]; abel
  rw [hw i t ht]
  change ‖∫ v in Ioc (u:ℝ) t, Q G X v-b U v‖ ≤ _
  simp_rw [he]
  exact five_integral_bound _ _ _ _ _ ((hQI G hmG hb Y hY).sub (hbI Y (hY i)))
    ((hQI F hmF hbF X hX).sub (hQI F hmF hbF Y hY)) ((hQI H hmH hbH X hX).sub (hQI H hmH hbH Z hZ))
    ((hQI H hmH hbH Z hZ).sub (hQI H hmH hbH Y hY)) ((hbI Y (hY i)).sub (hbI U (hU i)))

end RBMProof
