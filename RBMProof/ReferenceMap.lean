module

public import RBMProof.NoisePaths
public import RBMProof.AdditiveFlow
public import RBMProof.KernelMoments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RBMProof

abbrev SingleDriver (d : ℕ) := Space d × (Fin d → NoiseSamples)

def DrivingData.singleDriver {d N : ℕ} {Ω : Type*} (D : DrivingData d N Ω) (i : Fin N) (w : Ω) :
    SingleDriver d := (D.initial i w,D.sampledNoise i w)

theorem DrivingLaw.singleDriver_aemeasurable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {D : DrivingData d N Ω} {P : Measure Ω} {u : Measure (Space d)} (h : DrivingLaw D P u) (i : Fin N) :
    AEMeasurable (D.singleDriver i) P :=
  (h.initial_law i).aemeasurable.prodMk (h.sampledNoise_aemeasurable i)

def referenceSignal {d : ℕ} (σ s t : ℝ) (z : SingleDriver d) : Space d :=
  z.1+Real.sqrt (2*σ) • sampledBrownian z.2 (t-s)

theorem measurable_referenceSignal (d : ℕ) (σ s : ℝ) :
    Measurable (Function.uncurry (referenceSignal (d := d) σ s)) := by
  have ht : Measurable fun q : ℝ × SingleDriver d => q.1-s := measurable_fst.sub_const _
  have hn : Measurable fun q : ℝ × SingleDriver d => q.2.2 := measurable_snd.comp measurable_snd
  exact (measurable_fst.comp measurable_snd).add (((measurable_sampledBrownian d).comp (ht.prodMk hn)).const_smul (Real.sqrt (2*σ)))

private theorem bounded_density_drift {d : ℕ} {u : Space d → ℝ} {M B L : ℝ} (hu : BoundedDensity u M)
    {F : Space d → Space d} (hm : Measurable F) (hb : ∀ x, ‖F x‖ ≤ B)
    (hl : ∀ x x', ‖F x-F x'‖ ≤ L*‖x-x'‖) :
    (∀ x, ‖densityForce F u x‖ ≤ B) ∧ ∀ x x', ‖densityForce F u x-densityForce F u x'‖ ≤ L*‖x-x'‖ := by
  have hnorm (x y : Space d) : ‖u y • F (x-y)‖ ≤ u y*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb _) (hu.nonneg _)
  have hi (x : Space d) : Integrable (fun y => u y • F (x-y)) :=
    (hu.integrable.mul_const B).mono' (hu.measurable.smul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ (hnorm x))
  constructor
  · intro x
    simpa [densityForce,integral_mul_const,hu.mass] using
      norm_integral_le_of_norm_le (hu.integrable.mul_const B) (ae_of_all _ (hnorm x))
  · intro x x'
    rw [densityForce,densityForce,← integral_sub (hi x) (hi x')]
    calc
      _ ≤ ∫ y, u y*(L*‖x-x'‖) := by
        apply norm_integral_le_of_norm_le (hu.integrable.mul_const _)
        refine ae_of_all _ fun y => ?_
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu.nonneg _)]
        exact mul_le_mul_of_nonneg_left (by simpa only [sub_sub_sub_cancel_right] using hl (x-y) (x'-y)) (hu.nonneg _)
      _ = _ := by rw [integral_mul_const,hu.mass,one_mul]

variable {d n : ℕ} {ρ ν β σ T : ℝ}

def SequenceData.referenceField {K : Space d → Space d} (S : SequenceData d K ρ ν β σ T)
    (k : ℕ) (t : ℝ) (x : Space d) : Space d :=
  letI := S.measurableSpace k
  if t ∈ Icc 0 T then meanForce (S.χ.force K ((S.N k : ℝ)^(-β))) (S.system k).density t x else 0

theorem SequenceData.reference_fixedDrift {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (Z : Type*) [MeasurableSpace Z] :
    ∃ B L : ℝ, FixedDrift (fun t (_z : Z) x => S.referenceField k t x) B L := by
  let _ := S.measurableSpace k
  have hN : 0 < S.N k := by have := S.admissible k; omega
  let F := S.χ.force K ((S.N k : ℝ)^(-β))
  have hmF : Measurable F := S.χ.measurable_force hK.measurable _
  obtain ⟨B,hB,L,hL,hb,hl⟩ := hK.fixed_scale S.χ (η := (S.N k : ℝ)^(-β)) (by positivity)
  obtain ⟨M,_,hM⟩ := S.bounded_marginals
  have hbx (t : ℝ) (ht : t ∈ Icc 0 T) := bounded_density_drift (hM k t ht) hmF hb hl
  let g (q : (ℝ × Space (n+1)) × Space (n+1)) := (S.system k).density q.1.1 q.2 • F (q.1.2-q.2)
  have hmg : Measurable g := ((S.system k).density_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).smul
    (hmF.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have hfield : Measurable (Function.uncurry (S.referenceField k)) := by
    apply (hmg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.ite
      (measurable_fst measurableSet_Icc) measurable_const
  refine ⟨B,L,⟨hfield.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd),hB,hL,?_,?_⟩⟩
  · intro t z x
    by_cases ht : t ∈ Icc 0 T
    · simpa [SequenceData.referenceField,ht,meanForce,F] using (hbx t ht).1 x
    · simp [SequenceData.referenceField,ht,hB]
  · intro t z x y
    by_cases ht : t ∈ Icc 0 T
    · simpa [SequenceData.referenceField,ht,meanForce,F] using (hbx t ht).2 x y
    · simp [SequenceData.referenceField,ht,mul_nonneg hL (norm_nonneg _)]

def SequenceData.referenceMap {K : Space d → Space d} (S : SequenceData d K ρ ν β σ T)
    (k : ℕ) (s : ℝ) : ℝ → SingleDriver d → Space d :=
  additiveSolution s (referenceSignal σ s) (fun u (_ : SingleDriver d) => S.referenceField k u)

theorem SequenceData.measurable_referenceMap {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ) :
    Measurable (Function.uncurry (S.referenceMap k s)) := by
  obtain ⟨B,L,h⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  exact h.measurable_solution (measurable_referenceSignal _ _ _) _

theorem SequenceData.reference_realization {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    ∀ᵐ w ∂S.P k, ∀ i t, t ∈ Icc 0 T → (S.system k).reference t w i =
      S.referenceMap k 0 t ((S.system k).inputs.singleDriver i w) := by
  let _ := S.measurableSpace k
  obtain ⟨B,L,hb⟩ := S.reference_fixedDrift hK k (SingleDriver (n+1))
  have hT : 0 ≤ T := ((S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2).le
  let S₀ := S.system k
  filter_upwards [S₀.equations,S₀.drift_integrable,S₀.law.sampledBrownian_eq] with w he hI hw
  intro i
  let z := S₀.inputs.singleDriver i w
  let Y := fun t => S₀.reference t w i
  let Y' := fun t => S.referenceMap k 0 t z
  let b := S.referenceField k
  have hY (t : ℝ) (ht : t ∈ Ioc 0 T) : b t (Y t) =
      meanForce (S.χ.force K ((S.N k:ℝ)^(-β))) S₀.density t (Y t) :=
    by simp [b,SequenceData.referenceField,show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩,S₀]
  have hI₀ : IntegrableOn (fun t => b t (Y t)) (Ioc 0 T) :=
    (integrableOn_congr_fun hY measurableSet_Ioc).2 (hI i).2
  have hI₁ : IntegrableOn (fun t => b t (Y' t)) (Ioc 0 T) := by
    have hYm := (S.measurable_referenceMap hK k 0).comp (measurable_id.prodMk (measurable_const (a := z)))
    apply (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hb.measurable.comp ((measurable_id.prodMk (measurable_const (a := z))).prodMk hYm)).aestronglyMeasurable
    exact ae_of_all _ fun t => hb.size t z _
  apply additive_unique_on hT hb.size_nonneg hb.slope_nonneg
    (W := fun t => referenceSignal σ 0 t z) (fun t _ x => hb.size t z x)
    (fun t _ x y => hb.slope t z x y) hI₀ hI₁
  · intro t ht
    have hj : (∫ u in Ioc 0 t, b u (Y u)) =
        ∫ u in Ioc 0 t, meanForce (S.χ.force K ((S.N k:ℝ)^(-β))) S₀.density u (Y u) :=
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => hY u ⟨hu.1,hu.2.trans ht.2⟩)
    rw [hj]
    change S₀.reference t w i = _+_
    rw [(he i t ht).2]
    simp only [referenceSignal,z,DrivingData.singleDriver,sub_zero,hw i t]
    abel
  · exact fun t _ => hb.solution_equation (measurable_referenceSignal _ _ _) 0 t z

end RBMProof
