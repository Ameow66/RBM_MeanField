module

public import RBMProof.TransitionDensity
public import RBMProof.KernelMoments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
open scoped NNReal
namespace RBMProof

theorem SequenceData.restart_force_moment {n : ℕ} (hn : 1 ≤ n) {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ k (i : Fin (S.N k)) (s t : ℝ≥0),
      s < t → (t:ℝ)-s ≤ H → ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ θ : Space (n+1) → ℝ,
      Measurable θ → (∀ z, ‖θ z‖ ≤ 1) → ∀ x a : Space (n+1),
      letI := S.measurableSpace k
      let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
      let Y := fun z => S.referenceMap k s t (x,z)
      let F := S.χ.nearForce K η θ
      let M := 2*(4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)*((t:ℝ)-s)^(-((n+1:ℕ):ℝ)/2)
      Integrable (fun z => ‖F (a-Y z)‖^2) Q ∧
      (∫ z, ‖F (a-Y z)‖^2 ∂Q) ≤ C*(1+M*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1))*forceSecondScale n η) := by
  obtain ⟨H,hH,hh⟩ := S.short_transition_density hK hσ
  obtain ⟨C,hC,hf⟩ := hK.force_second_moment hn S.χ
  refine ⟨H,hH,C,hC,?_⟩
  intro k i s t hst ht η hη hη' θ hmθ hθ x a
  let _ := S.measurableSpace k
  let M := 2*(4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)*((t:ℝ)-s)^(-((n+1:ℕ):ℝ)/2)
  have hts : 0 < (t:ℝ)-s := sub_pos.mpr hst
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨f,hm,hlaw⟩ := hh k i s t hst ht x
  obtain ⟨hi,hb⟩ := hf η hη hη' hM hm a θ hmθ hθ
  let G (z : Space (n+1)) := ‖S.χ.nearForce K η θ (a-z)‖^2
  let Y (z : Fin (n+1) → NoiseSamples) := S.referenceMap k s t (x,z)
  let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
  have hmY : Measurable Y := (S.measurable_referenceMap hK k s).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hy : HasLaw Y (densityLaw f) Q := hlaw ▸ hasLaw_map hmY.aemeasurable
  have hmG : Measurable G := (((hmθ.smul (S.χ.measurable_force hK.measurable η)).comp
    (measurable_const.sub measurable_id)).norm.pow_const 2)
  have hfin : ∀ᵐ z ∂volume, ENNReal.ofReal (f z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hI : Integrable G (densityLaw f) := by
    rw [densityLaw,integrable_withDensity_iff_integrable_smul' hm.measurable.ennreal_ofReal hfin]
    simpa only [ENNReal.toReal_ofReal (hm.nonneg _),smul_eq_mul] using hi
  refine ⟨hy.integrable_comp hI,?_⟩
  change (∫ z, (G ∘ Y) z ∂Q) ≤ _
  rw [hy.integral_comp hmG.aestronglyMeasurable,densityLaw,integral_withDensity_eq_integral_toReal_smul
    hm.measurable.ennreal_ofReal hfin]
  simpa only [ENNReal.toReal_ofReal (hm.nonneg _),smul_eq_mul,G] using hb

end RBMProof
