module

public import RBMProof.Statement
public import RBMProof.NearForceMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace RBMProof

structure BoundedDensity {d : ℕ} (u : Space d → ℝ) (M : ℝ) : Prop where
  measurable : Measurable u
  nonneg : ∀ y, 0 ≤ u y
  mass : ∫ y, u y = 1
  bound : ∀ᵐ y ∂volume, u y ≤ M

theorem BoundedDensity.integrable {d : ℕ} {u : Space d → ℝ} {M : ℝ} (hu : BoundedDensity u M) :
    Integrable u := by
  by_contra hi
  have h := hu.mass
  rw [integral_undef hi] at h
  norm_num at h

theorem SequenceData.bounded_marginals {d : ℕ} {K : Space d → Space d} {ρ ν β σ T : ℝ}
    (S : SequenceData d K ρ ν β σ T) :
    ∃ M ≥ (0:ℝ), ∀ k t, t ∈ Icc 0 T →
      letI := S.measurableSpace k
      BoundedDensity ((S.system k).density t) M := by
  obtain ⟨B,hB⟩ := S.uniform_density_bound
  refine ⟨max 0 B, le_max_left .., ?_⟩
  intro k t ht
  let _ := S.measurableSpace k
  have hN : 0 < S.N k := by have := S.admissible k; omega
  have hm : Measurable ((S.system k).density t) :=
    (S.system k).density_measurable.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hn := (S.system k).density_nonneg t ht
  have hprob := ((S.system k).marginal ⟨0,hN⟩ t ht).isProbabilityMeasure_iff.1 (S.probability k)
  refine ⟨hm, hn, ?_, (hB k t ht).mono (fun y hy => hy.trans (le_max_right ..))⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]
  have h := hprob.measure_univ
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  simp [h]

theorem integrable_inversePower {n : ℕ} {a : ℝ} (hd : a < (n:ℝ)+1) (r : ℝ) :
    IntegrableOn (fun z : Space (n+1) => ‖z‖^(-a)) (ball 0 r) := by
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := finrank_euclideanSpace_fin
  apply integrableOn_ball_of_norm_le_rpow (by rw [hdim]; omega)
    (C := 1) (α := a) (by rwa [hdim, Nat.cast_add, Nat.cast_one])
    _ (measurable_norm.pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun z => by simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem BoundedDensity.test_bound {d : ℕ} {u g : Space d → ℝ} {M : ℝ} (hu : BoundedDensity u M)
    (hm : Measurable g) (hg : ∀ z, 0 ≤ g z) (hi : IntegrableOn g (ball 0 1))
    (ht : ∀ z, 1 ≤ ‖z‖ → g z ≤ 1) (x : Space d) :
    Integrable (fun y => u y*g (x-y)) ∧ (∫ y, u y*g (x-y)) ≤ 1 + M*∫ z in ball 0 1, g z := by
  let W := (ball 0 1).indicator g
  have hWi : Integrable W := (integrable_indicator_iff measurableSet_ball).2 hi
  have hmaj : Integrable (fun y => u y + M*W (x-y)) := hu.integrable.add ((hWi.comp_sub_left x).const_mul M)
  have hle : ∀ᵐ y ∂volume, u y * g (x-y) ≤ u y + M * W (x-y) := by
    filter_upwards [hu.bound] with y hy
    by_cases hz : x-y ∈ ball 0 1
    · rw [show W (x-y) = g (x-y) from Set.indicator_of_mem hz g]
      linarith [mul_le_mul_of_nonneg_right hy (hg (x-y)), hu.nonneg y]
    · rw [show W (x-y) = 0 from Set.indicator_of_notMem hz g, mul_zero, add_zero]
      rw [mem_ball_zero_iff, not_lt] at hz
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht _ hz) (hu.nonneg y)
  have hmi : Integrable (fun y => u y*g (x-y)) := by
    apply hmaj.mono' (f := fun y => u y*g (x-y))
      (hu.measurable.mul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    filter_upwards [hle] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu.nonneg y) (hg _))] using hy
  refine ⟨hmi, (integral_mono_ae hmi hmaj hle).trans_eq ?_⟩
  rw [integral_add hu.integrable ((hWi.comp_sub_left x).const_mul M), integral_const_mul,
    integral_sub_left_eq_self W volume x, hu.mass, ← integral_indicator measurableSet_ball]

theorem boundedDensity_power {n : ℕ} {a M : ℝ} (ha : 0 ≤ a)
    (hd : a < (n:ℝ)+1) (hM : 0 ≤ M) :
    ∃ B ≥ (0:ℝ), ∀ {u : Space (n+1) → ℝ}, BoundedDensity u M → ∀ x : Space (n+1),
      Integrable (fun y => u y * ‖x-y‖^(-a)) ∧ (∫ y, u y * ‖x-y‖^(-a)) ≤ B := by
  refine ⟨1 + M*∫ z in ball (0 : Space (n+1)) 1, ‖z‖^(-a), ?_, fun {_} hu x => ?_⟩
  · positivity
  · exact hu.test_bound (measurable_norm.pow_const _) (fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (integrable_inversePower hd 1) (fun z hz => Real.rpow_le_one_of_one_le_of_nonpos hz (neg_nonpos.mpr ha)) x

private theorem critical_increment_ordered {n : ℕ} {K : Space (n+1) → Space (n+1)}
    {C : ℝ} (hC : 0 ≤ C) (hsize : ∀ x, 0 < ‖x‖ → ‖K x‖ * ‖x‖ ^ n ≤ C)
    (hslope : ∀ x y, 0 < ‖x‖ → 0 < ‖y‖ →
      ‖K x-K y‖ * (min ‖x‖ ‖y‖)^(n+1) ≤ C*‖x-y‖)
    {x y : Space (n+1)} (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) :
    ‖K x-K y‖ ≤ (2*C*Real.sqrt ‖x-y‖) * ‖x‖^(-((n:ℝ)+1/2)) := by
  let A := ‖K x-K y‖*‖x‖^n
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsize' : A ≤ 2*C := by
    have hy := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy n)
      (norm_nonneg (K y))).trans (hsize y (hx.trans_le hxy))
    have h := mul_le_mul_of_nonneg_right (norm_sub_le (K x) (K y)) (pow_nonneg hx.le n)
    dsimp [A]
    linarith [hsize x hx]
  have hdiff : A*‖x‖ ≤ C*‖x-y‖ := by
    simpa only [A, min_eq_left hxy, pow_succ, mul_assoc] using hslope x y hx (hx.trans_le hxy)
  have hprod := mul_le_mul hsize' hdiff (mul_nonneg hA hx.le) (by linarith)
  have hsquare : (A*Real.sqrt ‖x‖)^2 ≤ (2*C*Real.sqrt ‖x-y‖)^2 := calc
    _ = A*(A*‖x‖) := by rw [mul_pow, Real.sq_sqrt hx.le]; ring
    _ ≤ _ := hprod
    _ ≤ (2*C*Real.sqrt ‖x-y‖)^2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; nlinarith [mul_nonneg (sq_nonneg C) (norm_nonneg (x-y))]
  have hs : A*Real.sqrt ‖x‖ ≤ 2*C*Real.sqrt ‖x-y‖ :=
    le_of_sq_le_sq hsquare (by positivity)
  rw [Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [A, mul_assoc] using hs

theorem CriticalBounds.size_and_increment {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) :
    ∃ C ≥ (0:ℝ), (∀ x ≠ 0, ‖K x‖ ≤ C*‖x‖^(-(n:ℝ))) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → ‖K x-K y‖ ≤ 2*C*Real.sqrt ‖x-y‖ *
        (‖x‖^(-((n:ℝ)+1/2)) + ‖y‖^(-((n:ℝ)+1/2))) := by
  obtain ⟨C,hC,hsize,hslope⟩ := hK
  refine ⟨C,hC.le,?_,?_⟩
  · intro x hx
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) n)).2 (hsize x (norm_pos_iff.mpr hx))
  · intro x y hx hy
    rcases le_total ‖x‖ ‖y‖ with h|h
    · apply (critical_increment_ordered hC.le hsize hslope (norm_pos_iff.mpr hx) h).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
    · have h' := critical_increment_ordered hC.le hsize hslope (norm_pos_iff.mpr hy) h
      rw [norm_sub_rev (K y) (K x), norm_sub_rev y x] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))

theorem CriticalBounds.raw_drift {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ (0:ℝ), ∀ {u : Space (n+1) → ℝ}, BoundedDensity u M →
      (∀ x, Integrable (fun y => u y • K (x-y)) ∧ (∫ y, u y*‖K (x-y)‖) ≤ B) ∧
      ∀ x x', ‖densityForce K u x-densityForce K u x'‖ ≤ B*Real.sqrt ‖x-x'‖ := by
  obtain ⟨C,hC,hs,hd⟩ := hK.size_and_increment
  obtain ⟨B,hB,hpow⟩ := boundedDensity_power (n := n) (a := (n:ℝ)) (by positivity) (by linarith) hM
  let a := (n:ℝ)+1/2
  obtain ⟨V,hV,hhalf⟩ := boundedDensity_power (n := n) (a := a) (by dsimp [a]; positivity) (by dsimp [a]; linarith) hM
  refine ⟨max (C*B) (4*C*V), le_max_of_le_left (mul_nonneg hC hB), ?_⟩
  intro u hu
  have hi (x : Space (n+1)) : Integrable (fun y => u y • K (x-y)) ∧ (∫ y, u y*‖K (x-y)‖) ≤ C*B := by
    obtain ⟨hw,hwB⟩ := hpow hu x
    have hl : ∀ᵐ y ∂volume, ‖u y • K (x-y)‖ ≤ C*(u y*‖x-y‖^(-(n:ℝ))) := by
      filter_upwards [volume.ae_ne x] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg _)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs _ (sub_ne_zero.mpr hy.symm)) (hu.nonneg y)
        _ = _ := by ring
    have hmi : Integrable (fun y => u y • K (x-y)) := (hw.const_mul C).mono'
      (hu.measurable.smul (hK.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable hl
    refine ⟨hmi, ?_⟩
    have h := integral_mono_ae hmi.norm (hw.const_mul C) hl
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg _), integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hwB hC)
  refine ⟨fun x => ⟨(hi x).1, (hi x).2.trans (le_max_left ..)⟩, ?_⟩
  intro x x'
  rw [densityForce, densityForce, ← integral_sub (hi x).1 (hi x').1]
  let w (a₀ : Space (n+1)) (y : Space (n+1)) := u y * ‖a₀-y‖^(-a)
  let b := 2*C*Real.sqrt ‖x-x'‖
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨hw,hwV⟩ := hhalf hu x
  obtain ⟨hw',hwV'⟩ := hhalf hu x'
  have hmaj : Integrable (fun y => b*(w x y + w x' y)) := (hw.add hw').const_mul b
  calc
    _ ≤ ∫ y, b*(w x y + w x' y) := by
      apply norm_integral_le_of_norm_le hmaj
      filter_upwards [volume.ae_ne x, volume.ae_ne x'] with y hy hy'
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg y)]
      have h := hd (x-y) (x'-y) (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hy'.symm)
      rw [sub_sub_sub_cancel_right] at h
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left h (hu.nonneg y)
        _ = _ := by dsimp [w,b,a]; ring
    _ ≤ b*(V+V) := by
      rw [integral_const_mul, integral_add hw hw']
      exact mul_le_mul_of_nonneg_left (add_le_add hwV hwV') hb
    _ = (4*C*V)*Real.sqrt ‖x-x'‖ := by dsimp [b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)

theorem measurable_densityForce {d : ℕ} {u : Space d → ℝ} {K : Space d → Space d}
    (hu : Measurable u) (hK : Measurable K) : Measurable (densityForce K u) := by
  have h : Measurable (fun z : Space d × Space d => u z.2 • K (z.1-z.2)) :=
    (hu.comp measurable_snd).smul (hK.comp (measurable_fst.sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem Mollifier.force_commutes {d : ℕ} (χ : Mollifier d) {K : Space d → Space d}
    {u : Space d → ℝ} {M B : ℝ} (hK : Measurable K) (hu : BoundedDensity u M)
    (habs : ∀ a, Integrable (fun y => u y • K (a-y)) ∧ (∫ y, u y*‖K (a-y)‖) ≤ B)
    (η : ℝ) (x : Space d) :
    Integrable (fun y => u y • χ.force K η (x-y)) ∧
      densityForce (χ.force K η) u x = χ.force (densityForce K u) η x := by
  let g (z : Space d × Space d) := χ.weight z.1 • (u z.2 • K (x-η • z.1-z.2))
  have hm : Measurable g := (χ.smooth.continuous.measurable.comp measurable_fst).smul
    ((hu.measurable.comp measurable_snd).smul
    (hK.comp ((measurable_const.sub (measurable_fst.const_smul η)).sub measurable_snd)))
  have hprod : Integrable g (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun w => ((habs (x-η • w)).1.smul (χ.weight w))), ?_⟩
    apply (χ.integrable_weight.mul_const B).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg _),
      abs_of_nonneg (hu.nonneg _), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (habs _).2 (χ.nonneg w)
  have hpartner (y : Space d) : (∫ w, g (w,y)) = u y • χ.force K η (x-y) := by
    unfold Mollifier.force
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [g, sub_right_comm x (η • w) y, smul_comm (χ.weight w) (u y)]
  have hshift (w : Space d) : (∫ y, g (w,y)) = χ.weight w • densityForce K u (x-η • w) := by
    simp only [g, densityForce, integral_smul]
  refine ⟨?_, ?_⟩
  · simpa only [hpartner] using hprod.integral_prod_right
  · simpa only [densityForce, Mollifier.force, hpartner, hshift] using
      (integral_integral_swap (f := fun w y => g (w,y)) hprod).symm

theorem Mollifier.force_uniform {d : ℕ} (χ : Mollifier d) {F : Space d → Space d}
    (hF : Measurable F) {B : ℝ} (hb : ∀ x, ‖F x‖ ≤ B) (η : ℝ) :
    (∀ x, Integrable (fun w => χ.weight w • F (x-η • w))) ∧ (∀ x, ‖χ.force F η x‖ ≤ B) := by
  have hmaj := χ.integrable_weight.mul_const B
  have hle (x w : Space d) : ‖χ.weight w • F (x-η • w)‖ ≤ χ.weight w * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg w)]
    exact mul_le_mul_of_nonneg_left (hb _) (χ.nonneg w)
  refine ⟨fun x => hmaj.mono' (f := fun w => χ.weight w • F (x-η • w))
    (χ.smooth.continuous.measurable.smul (hF.comp (measurable_const.sub
      (measurable_id.const_smul η)))).aestronglyMeasurable (ae_of_all _ (hle x)), ?_⟩
  intro x
  unfold Mollifier.force
  simpa only [integral_mul_const, χ.mass, one_mul] using
    norm_integral_le_of_norm_le hmaj (ae_of_all _ (hle x))

theorem Mollifier.force_modulus {d : ℕ} (χ : Mollifier d) {F : Space d → Space d}
    (hF : Measurable F) {B : ℝ} (hb : ∀ x, ‖F x‖ ≤ B) (η : ℝ)
    {m : ℝ → ℝ} (hmod : ∀ a b, ‖F a-F b‖ ≤ m ‖a-b‖) (x x' : Space d) :
    ‖χ.force F η x-χ.force F η x'‖ ≤ m ‖x-x'‖ := by
  have hi := (χ.force_uniform hF hb η).1
  rw [Mollifier.force, Mollifier.force, ← integral_sub (hi x) (hi x')]
  have hl (w : Space d) : ‖χ.weight w • F (x-η • w)-χ.weight w • F (x'-η • w)‖ ≤
      χ.weight w * m ‖x-x'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg w)]
    apply mul_le_mul_of_nonneg_left _ (χ.nonneg w)
    simpa only [sub_sub_sub_cancel_right] using hmod (x-η • w) (x'-η • w)
  simpa only [integral_mul_const, χ.mass, one_mul] using
    norm_integral_le_of_norm_le (χ.integrable_weight.mul_const _) (ae_of_all _ hl)

theorem CriticalBounds.smoothed_drift {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ (0:ℝ), ∀ {u}, BoundedDensity u M → ∀ (χ : Mollifier (n+1)) (η : ℝ),
      (∀ x, Integrable (fun y => u y • χ.force K η (x-y)) ∧ ‖densityForce (χ.force K η) u x‖ ≤ B) ∧
      ∀ x x', ‖densityForce (χ.force K η) u x - densityForce (χ.force K η) u x'‖ ≤ B*Real.sqrt ‖x-x'‖ := by
  obtain ⟨B,hB,hraw⟩ := hK.raw_drift hM
  refine ⟨B,hB,?_⟩
  intro u hu χ η
  obtain ⟨habs,hinc⟩ := hraw hu
  have hcomm := χ.force_commutes hK.measurable hu habs η
  have hm := measurable_densityForce hu.measurable hK.measurable
  have hb (x : Space (n+1)) : ‖densityForce K u x‖ ≤ B := by
    have h := norm_integral_le_integral_norm (μ := volume) (fun y => u y • K (x-y))
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg _)] at h
    exact h.trans (habs x).2
  refine ⟨fun x => ⟨(hcomm x).1, (hcomm x).2 ▸ (χ.force_uniform hm hb η).2 x⟩, ?_⟩
  intro x x'
  rw [(hcomm x).2, (hcomm x').2]
  exact χ.force_modulus hm hb η (m := fun r => B*Real.sqrt r) hinc x x'

theorem SequenceData.drift_bounds {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    {ρ ν β σ T : ℝ} (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ B ≥ (0:ℝ), ∀ k t, t ∈ Icc 0 T →
      letI := S.measurableSpace k
      let b := meanForce (S.χ.force K ((S.N k:ℝ)^(-β))) (S.system k).density t
      (∀ x, ‖b x‖ ≤ B) ∧ ∀ x x', ‖b x-b x'‖ ≤ B*Real.sqrt ‖x-x'‖ := by
  obtain ⟨M,hM,hu⟩ := S.bounded_marginals
  obtain ⟨B,hB,h⟩ := hK.smoothed_drift hM
  refine ⟨B,hB,?_⟩
  intro k t ht
  obtain ⟨hb,hh⟩ := h (hu k t ht) S.χ ((S.N k:ℝ)^(-β))
  exact ⟨fun x => (hb x).2,hh⟩

end RBMProof
