module

public import RBMProof.TransitionUpper
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Topology
namespace RBMProof

theorem scaled_heat_law (d : ℕ) {σ : ℝ} (hσ : 0 < σ) {r : ℝ} (hr : 0 < r) :
    let v := NNReal.mk (2*σ) (by positivity)
    HasLaw (fun a : Fin d → ℝ => r • WithLp.toLp 2 a) (densityLaw (heat d σ (r^2)))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 v)) := by
  let v := NNReal.mk (2*σ) (by positivity)
  let μ (_ : Fin d) := gaussianReal 0 v
  have hl (j : Fin d) := gaussianReal_const_mul (measurePreserving_eval μ j).hasLaw r
  have hind := iIndepFun_pi (μ := μ) (X := fun _ a => r*a) (fun _ => (measurable_id.const_mul r).aemeasurable)
  have hv : NNReal.mk (r^2) (sq_nonneg _)*v = NNReal.mk (2*σ*r^2) (by positivity) := by
    apply NNReal.coe_injective
    change r^2*(2*σ) = 2*σ*r^2
    ring
  have hl' (j : Fin d) : HasLaw (fun a : Fin d → ℝ => r*a j) (gaussianReal 0 (NNReal.mk (2*σ*r^2) (by positivity)))
      (Measure.pi μ) := by simpa only [mul_zero,hv] using hl j
  exact (gaussian_heat_law d hσ (sq_pos_of_pos hr)).comp (hind.hasLaw_pi hl')

private theorem smoothing_open_bound {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {σ e : ℝ} (hσ : 0 < σ) (he : 0 < e) {A : ℝ} (hb : ∀ y, (∫ x, heat d σ e (y-x) ∂μ) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Space d}
    (hZ : Measurable Z) (hl : HasLaw Z (densityLaw (heat d σ e)) P) {U : Set (Space d)} (hU : MeasurableSet U) :
    (μ.prod P) {q | q.1+Z q.2 ∈ U} ≤ ENNReal.ofReal A*volume U := by
  let f (z : Space d) := ENNReal.ofReal (heat d σ e z)
  have hf : Measurable f := (heat_smooth d σ e).continuous.measurable.ennreal_ofReal
  have hsection (x : Space d) : P {w | x+Z w ∈ U} = ∫⁻ y in U, f (y-x) := by
    rw [hl.measure_eq (p := fun z => x+z ∈ U) (hU.preimage (measurable_const.add measurable_id))]
    change (volume.withDensity f) ((fun z => x+z) ⁻¹' U) = _
    have hpre : MeasurableSet ((fun z => x+z) ⁻¹' U) := hU.preimage (measurable_const.add measurable_id)
    rw [withDensity_apply f hpre]
    have hmp := measurePreserving_add_left (volume : Measure (Space d)) x
    simpa only [Function.comp_apply,id_eq,add_sub_cancel_left] using hmp.setLIntegral_comp_preimage hU
      (hf.comp (measurable_id.sub_const x))
  have hmset : MeasurableSet {q : Space d × Ω | q.1+Z q.2 ∈ U} :=
    hU.preimage (measurable_fst.add (hZ.comp measurable_snd))
  rw [Measure.prod_apply hmset]
  change (∫⁻ x, P {w | x+Z w ∈ U} ∂μ) ≤ _
  simp_rw [hsection]
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict U) (by
    exact (hf.comp (measurable_snd.sub measurable_fst)).aemeasurable)]
  calc
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal A := lintegral_mono fun y => by
      have hI : Integrable (fun x => heat d σ e (y-x)) μ :=
        (integrable_const ((4*Real.pi*σ*e)^(-(d:ℝ)/2))).mono'
          (((heat_smooth d σ e).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => (abs_of_pos (heat_positive d hσ he _)).le.trans (heat_size d hσ he _))
      change (∫⁻ x, ENNReal.ofReal (heat d σ e (y-x)) ∂μ) ≤ ENNReal.ofReal A
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x => (heat_positive d hσ he _).le))]
      exact ENNReal.ofReal_le_ofReal (hb y)
    _ = _ := by simp

theorem measure_le_of_heat_smoothing {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {σ A : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (hb : ∀ e > 0, ∀ y, (∫ x, heat d σ e (y-x) ∂μ) ≤ A) :
    μ ≤ (NNReal.mk A hA) • (volume : Measure (Space d)) := by
  let P := Measure.pi (fun _ : Fin d => gaussianReal 0 (NNReal.mk (2*σ) (by positivity)))
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let Z (k : ℕ) (a : Fin d → ℝ) : Space d := r k • WithLp.toLp 2 a
  have hm (k : ℕ) : Measurable (Z k) := (PiLp.volume_preserving_toLp (Fin d)).measurable.const_smul (r k)
  let ν := (NNReal.mk A hA) • (volume : Measure (Space d))
  have hbound (U : Set (Space d)) (hU : IsOpen U) : μ U ≤ ν U := by
    let E (k : ℕ) : Set (Space d × (Fin d → ℝ)) := {q | q.1+Z k q.2 ∈ U}
    have hE (k : ℕ) : MeasurableSet (E k) := hU.measurableSet.preimage
      (measurable_fst.add ((hm k).comp measurable_snd))
    have hstep (k : ℕ) : (μ.prod P) (E k) ≤ ν U := by
      have h := smoothing_open_bound μ hσ (sq_pos_of_pos (hr k)) (hb _ (sq_pos_of_pos (hr k)))
        (hm k) (scaled_heat_law d hσ (hr k)) hU.measurableSet
      simpa only [ν,smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.ofReal,Real.toNNReal_of_nonneg hA] using h
    let f (k : ℕ) := (E k).indicator (fun _ => (1:ℝ≥0∞))
    have hfm (k : ℕ) : Measurable (f k) := measurable_const.indicator (hE k)
    have ht (a : Fin d → ℝ) : Tendsto (fun k => Z k a) atTop (𝓝 0) := by
      simpa only [Z,zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (WithLp.toLp 2 a)
    have hpt (q : Space d × (Fin d → ℝ)) :
        (Prod.fst ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) q ≤ liminf (fun k => f k q) atTop := by
      by_cases hq : q.1 ∈ U
      · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' U from hq)]
        have hmem : ∀ᶠ k in atTop, q ∈ E k := by
          have hlim := (ht q.2).const_add q.1
          rw [add_zero] at hlim
          exact hlim.eventually (hU.mem_nhds hq)
        exact le_liminf_of_le (by isBoundedDefault) (hmem.mono fun k hk =>
          (indicator_of_mem hk (fun _ => (1:ℝ≥0∞))).ge)
      · simp [Set.indicator_of_notMem (show q ∉ Prod.fst ⁻¹' U from hq)]
    have hf := lintegral_liminf_le (μ := μ.prod P) (u := atTop) hfm
    calc
      μ U = ∫⁻ q, (Prod.fst ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) q ∂μ.prod P := by
        rw [lintegral_indicator (hU.measurableSet.preimage measurable_fst)]
        simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
        exact (measurePreserving_fst (μ := μ) (ν := P)).measure_preimage hU.measurableSet.nullMeasurableSet |>.symm
      _ ≤ _ := (lintegral_mono hpt).trans hf
      _ ≤ ν U := liminf_le_of_frequently_le' (Frequently.of_forall fun k => by simpa [f,lintegral_indicator (hE k)] using hstep k)
  intro S
  rw [show (NNReal.mk A hA • (volume : Measure (Space d))) S = ν S from rfl, S.measure_eq_iInf_isOpen ν]
  exact le_iInf fun U => le_iInf fun hSU => le_iInf fun hU => (measure_mono hSU).trans (hbound U hU)

theorem bounded_density_of_domination {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {A : ℝ} (hA : 0 ≤ A) (hle : μ ≤ NNReal.mk A hA • (volume : Measure (Space d))) :
    ∃ f : Space d → ℝ, BoundedDensity f A ∧ densityLaw f = μ := by
  let c := NNReal.mk A hA
  let ν := c • (volume : Measure (Space d))
  let f (z : Space d) := min (μ.rnDeriv ν z) 1
  have hf : Measurable f := (μ.measurable_rnDeriv ν).min measurable_const
  have hfin (z : Space d) : f z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hν : ν.withDensity f = μ := by
    rw [← Measure.withDensity_rnDeriv_eq μ ν (Measure.absolutelyContinuous_of_le hle)]
    apply withDensity_congr_ae
    exact (Measure.rnDeriv_le_one_of_le hle).mono fun z hz => min_eq_left hz
  let u (z : Space d) := A*(f z).toReal
  have hum : Measurable u := hf.ennreal_toReal.const_mul A
  have hun (z : Space d) : 0 ≤ u z := mul_nonneg hA ENNReal.toReal_nonneg
  have hrepr : densityLaw u = μ := by
    rw [← hν]
    change volume.withDensity (fun z => ENNReal.ofReal (A*(f z).toReal)) =
      ((c:ℝ≥0∞) • (volume : Measure (Space d))).withDensity f
    rw [withDensity_smul_measure,← withDensity_smul _ hf]
    congr 1
    funext z
    rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal (hfin z)]
    simp [c,ENNReal.ofReal,Real.toNNReal_of_nonneg hA]
  refine ⟨u,⟨hum,hun,?_,?_⟩,hrepr⟩
  · have hh : densityLaw u univ = 1 := hrepr ▸ measure_univ
    rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hun) hum.aestronglyMeasurable,hh]
    simp
  · exact ae_of_all _ fun z => mul_le_of_le_one_right hA (by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (μ.rnDeriv ν z) 1))

theorem SequenceData.short_transition_density {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
    (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∀ k (i : Fin (S.N k)) (s t : ℝ≥0), s < t → (t:ℝ)-s ≤ H →
      ∀ x, ∃ f : Space (n+1) → ℝ,
        BoundedDensity f (2*(4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)*((t:ℝ)-s)^(-((n+1:ℕ):ℝ)/2)) ∧
        densityLaw f = S.transition k i s t x := by
  obtain ⟨H,hH,hh⟩ := S.short_heat_upper hK hσ
  refine ⟨H,hH,?_⟩
  intro k i s t hst ht x
  let _ := S.transition_probability hK k i s t x
  have hts : 0 < (t:ℝ)-s := sub_pos.mpr hst
  apply bounded_density_of_domination _ (by positivity)
  apply measure_le_of_heat_smoothing _ hσ
  intro e he y
  apply (hh k i s t hst ht e he x y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow_of_nonpos hts (le_add_of_nonneg_left he.le) (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))

end RBMProof
