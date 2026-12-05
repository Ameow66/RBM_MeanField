module

public import RBMProof.NearForceMass
public import RBMProof.RestartFlow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RBMProof

variable {d : ℕ}

structure EndpointBounds (P : Space d → Space d → ℝ) (L : ℝ) : Prop where
  bounded : ∃ M : ℝ, ∀ x y, ‖P x y‖ ≤ M
  start_diff : ∀ y, Differentiable ℝ (fun x => P x y)
  start_bound : ∀ x y, ‖fderiv ℝ (fun w => P w y) x‖ ≤ L
  landing_diff : ∀ x, Differentiable ℝ (P x)
  landing_bound : ∀ x y, ‖fderiv ℝ (P x) y‖ ≤ L

def restartMean (H : Space d → Space d) (P : Space d → Space d → ℝ)
    (x a : Space d) : Space d :=
  ∫ y, P x y • H (a-y)

theorem restartMean_shift (H : Space d → Space d) (P : Space d → Space d → ℝ)
    (x a : Space d) :
    restartMean H P x a = ∫ z, P x (a-z) • H z := by
  simpa [restartMean] using integral_sub_left_eq_self
    (fun z => P x (a-z) • H z) volume a

private theorem weighted_integrable {H : Space d → Space d} (hH : Integrable H)
    {P : Space d → Space d → ℝ} {L : ℝ} (hP : EndpointBounds P L) (x a : Space d) :
    Integrable (fun z => P x (a-z) • H z) := by
  obtain ⟨M, hM⟩ := hP.bounded
  exact hH.bdd_smul M
    ((hP.landing_diff x).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z => hM x (a-z))

theorem restartMean_of_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Space d} {P : Space d → Space d → ℝ} {L : ℝ} (hP : EndpointBounds P L)
    {x : Space d} (hpos : ∀ y, 0 ≤ P x y) (hY : ProbabilityTheory.HasLaw Y (densityLaw (P x)) μ)
    {H : Space d → Space d} (hH : Integrable H) (hHm : Measurable H) (a : Space d) :
    Integrable (fun w => H (a-Y w)) μ ∧ (∫ w, H (a-Y w) ∂μ) = restartMean H P x a := by
  have hm := (hP.landing_diff x).continuous.measurable.ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure (Space d)), ENNReal.ofReal (P x y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun y => H (a-y)) (densityLaw (P x)) := by
    rw [densityLaw, integrable_withDensity_iff_integrable_smul' hm hfin]
    simp only [ENNReal.toReal_ofReal (hpos _)]
    simpa only [sub_sub_cancel] using (weighted_integrable hH hP x a).comp_sub_left a
  refine ⟨hY.integrable_comp hi, ?_⟩
  have he := hY.integral_comp (f := fun y => H (a-y)) (hHm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul hm hfin] at he
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hpos _), restartMean] using he

private theorem integral_weight_difference {H : Space d → Space d} (hH : Integrable H)
    {f g : Space d → ℝ} (hf : Integrable (fun z => f z • H z))
    (hg : Integrable (fun z => g z • H z)) {B : ℝ} (h : ∀ z, ‖f z-g z‖ ≤ B) :
    ‖(∫ z, f z • H z) - ∫ z, g z • H z‖ ≤ B * ∫ z, ‖H z‖ := by
  rw [← integral_sub hf hg, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hH.norm.const_mul B)
  exact ae_of_all _ fun z => by
    simpa only [← sub_smul, norm_smul] using mul_le_mul_of_nonneg_right (h z) (norm_nonneg (H z))

private theorem endpoint_increment {f : Space d → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (x x' : Space d) :
    ‖f x - f x'‖ ≤ L * ‖x-x'‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hf w) (fun w _ => hL w) (mem_univ x') (mem_univ x)

theorem restartMean_partner_shift {H : Space d → Space d} (hH : Integrable H)
    {P : Space d → Space d → ℝ} {L : ℝ} (hP : EndpointBounds P L) (x x' a : Space d) :
    ‖restartMean H P x a - restartMean H P x' a‖ ≤
      (L * ‖x-x'‖) * ∫ z, ‖H z‖ := by
  simp only [restartMean_shift]
  apply integral_weight_difference hH (weighted_integrable hH hP x a) (weighted_integrable hH hP x' a)
  intro z
  exact endpoint_increment (hP.start_diff (a-z)) (fun w => hP.start_bound w (a-z)) x x'

theorem restartMean_tag_shift {H : Space d → Space d} (hH : Integrable H)
    {P : Space d → Space d → ℝ} {L : ℝ} (hP : EndpointBounds P L) (x a a' : Space d) :
    ‖restartMean H P x a - restartMean H P x a'‖ ≤
      (L * ‖a-a'‖) * ∫ z, ‖H z‖ := by
  simp only [restartMean_shift]
  apply integral_weight_difference hH (weighted_integrable hH hP x a) (weighted_integrable hH hP x a')
  intro z
  simpa only [sub_sub_sub_cancel_right] using
    endpoint_increment (hP.landing_diff x) (hP.landing_bound x) (a-z) (a'-z)

theorem restartMean_after_lag {H : Space d → Space d} (hH : Integrable H)
    {P : Space d → Space d → ℝ} {s v δ C_H C_P : ℝ} (hδ : 0 < δ)
    (hlag : δ ≤ v-s) (hCH : 0 ≤ C_H) (hCP : 0 ≤ C_P)
    (hmass : (∫ z, ‖H z‖) ≤ C_H * δ^(((d : ℝ)+1)/2))
    (hP : EndpointBounds P (C_P / (v-s)^(((d : ℝ)+1)/2))) (x x' a a' : Space d) :
    ‖restartMean H P x a - restartMean H P x' a'‖ ≤
      C_P * C_H * (‖x-x'‖ + ‖a-a'‖) := by
  let q := ((d : ℝ)+1)/2
  let L := C_P / (v-s)^q
  have hv := hδ.trans_le hlag
  have hL : 0 ≤ L := div_nonneg hCP (Real.rpow_nonneg hv.le _)
  have hscale := Real.rpow_le_rpow hδ.le hlag (show 0 ≤ q by dsimp [q]; positivity)
  have hgain : L * (∫ z, ‖H z‖) ≤ C_P*C_H := calc
    _ ≤ L * (C_H * (v-s)^q) := mul_le_mul_of_nonneg_left
      (hmass.trans (mul_le_mul_of_nonneg_left hscale hCH)) hL
    _ = _ := by dsimp [L]; field_simp [(Real.rpow_pos_of_pos hv q).ne']
  calc
    _ ≤ ‖restartMean H P x a - restartMean H P x' a‖ +
        ‖restartMean H P x' a - restartMean H P x' a'‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (L * ‖x-x'‖) * (∫ z, ‖H z‖) + (L * ‖a-a'‖) * (∫ z, ‖H z‖) :=
      add_le_add (restartMean_partner_shift hH hP x x' a) (restartMean_tag_shift hH hP x' a a')
    _ = (L * (∫ z, ‖H z‖)) * (‖x-x'‖ + ‖a-a'‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hgain (by positivity)

def restartBatchMeanDifference {N p : ℕ} (b : Batches N p)
    (π : ℕ → Equiv.Perm (Fin N)) (τ : ℝ) (i : Fin N)
    (H : Space d → Space d) (P : ℝ → Space d → Space d → ℝ)
    (x x' : Fin N → Space d) (a a' : ℝ → Space d) (v : ℝ) : Space d :=
  ((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners (π ⌊v/τ⌋₊) i,
    (restartMean H (P v) (x j) (a v) - restartMean H (P v) (x' j) (a' v))

private theorem measurable_restartMean {H : Space d → Space d} (hH : Measurable H)
    {P : ℝ → Space d → Space d → ℝ} (hP : ∀ x, Measurable (fun z : ℝ × Space d => P z.1 x z.2))
    (x : Space d) {a : ℝ → Space d} (ha : Measurable a) :
    Measurable (fun v => restartMean H (P v) x (a v)) := by
  have h := (hP x).smul (hH.comp ((ha.comp measurable_fst).sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_restartBatch {N p : ℕ} (b : Batches N p)
    (π : ℕ → Equiv.Perm (Fin N)) (τ : ℝ) (i : Fin N)
    {H : Space d → Space d} (hH : Measurable H)
    {P : ℝ → Space d → Space d → ℝ} (hP : ∀ x, Measurable (fun z : ℝ × Space d => P z.1 x z.2))
    (x x' : Fin N → Space d) {a a' : ℝ → Space d} (ha : Measurable a) (ha' : Measurable a') :
    Measurable (restartBatchMeanDifference b π τ i H P x x' a a') := by
  let f (z : ℝ × ℕ) := ((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners (π z.2) i,
    (restartMean H (P z.1) (x j) (a z.1) - restartMean H (P z.1) (x' j) (a' z.1))
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro k
    let m (j : Fin N) (v : ℝ) := restartMean H (P v) (x j) (a v) - restartMean H (P v) (x' j) (a' v)
    have hj (j : Fin N) : Measurable (m j) :=
      (measurable_restartMean hH hP (x j) ha).sub (measurable_restartMean hH hP (x' j) ha')
    have hsum : Measurable (fun v => ∑ j ∈ b.partners (π k) i, m j v) :=
      Finset.measurable_sum _ fun j _ => hj j
    change Measurable (fun v => ((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners (π k) i, m j v)
    simpa only [Pi.smul_def] using hsum.const_smul ((p-1 : ℕ) : ℝ)⁻¹
  have hfloor : Measurable (fun v : ℝ => ⌊v/τ⌋₊) := (measurable_id.div_const τ).nat_floor
  unfold restartBatchMeanDifference
  simpa only [Function.comp_def, f, id_eq] using hf.comp (measurable_id.prodMk hfloor)

private theorem partner_average_bound {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p)
    (π : Equiv.Perm (Fin N)) (i : Fin N) (f : Fin N → Space d) {B : ℝ}
    (hB : ∀ j ∈ b.partners π i, ‖f j‖ ≤ B) :
    ‖((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners π i, f j‖ ≤ B := by
  have hn : (0 : ℝ) < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ ((p-1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ b.partners π i, ‖f j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ ((p-1 : ℕ) : ℝ)⁻¹ * ∑ _j ∈ b.partners π i, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) (inv_nonneg.mpr hn.le)
    _ = _ := by simp [nsmul_eq_mul, hn.ne']

theorem restartBatchMean_block {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p)
    (π : ℕ → Equiv.Perm (Fin N)) (τ : ℝ) (i : Fin N)
    {H : Space d → Space d} (hH : Integrable H) (hHm : Measurable H)
    {P : ℝ → Space d → Space d → ℝ} (hPm : ∀ x, Measurable (fun z : ℝ × Space d => P z.1 x z.2))
    {s t₀ t₁ δ C_H C_P D G : ℝ} (hδ : 0 < δ) (hlag : s+δ ≤ t₀) (hblock : t₁ ≤ t₀+δ)
    (hCH : 0 ≤ C_H) (hCP : 0 ≤ C_P) (hG : 0 ≤ G)
    (hmass : (∫ z, ‖H z‖) ≤ C_H * δ^(((d : ℝ)+1)/2))
    (hP : ∀ v ∈ Icc t₀ t₁, EndpointBounds (P v) (C_P / (v-s)^(((d : ℝ)+1)/2)))
    (x x' : Fin N → Space d) (hx : ∀ j, ‖x j-x' j‖ ≤ D)
    {a a' : ℝ → Space d} (ha : Measurable a) (ha' : Measurable a')
    (htag : ∀ v ∈ Icc t₀ t₁, ‖a v-a' v‖ ≤ G*D) :
    let m := restartBatchMeanDifference b π τ i H P x x' a a'
    IntegrableOn m (Ioc t₀ t₁) ∧ ∀ t ∈ Icc t₀ t₁,
      ‖∫ v in Ioc t₀ t, m v‖ ≤ C_P*C_H*(1+G)*δ*D := by
  dsimp only
  let m := restartBatchMeanDifference b π τ i H P x x' a a'
  have hm := measurable_restartBatch b π τ i hHm hPm x x' ha ha'
  have hD : 0 ≤ D := (norm_nonneg _).trans (hx i)
  have hpoint (v : ℝ) (hv : v ∈ Icc t₀ t₁) : ‖m v‖ ≤ C_P*C_H*(1+G)*D := by
    apply partner_average_bound b hp
    intro j _
    have hj := restartMean_after_lag hH hδ (show δ ≤ v-s by linarith [hv.1]) hCH hCP hmass
      (hP v hv) (x j) (x' j) (a v) (a' v)
    calc
      _ ≤ _ := hj
      _ ≤ C_P*C_H*(D+G*D) := mul_le_mul_of_nonneg_left
        (add_le_add (hx j) (htag v hv)) (mul_nonneg hCP hCH)
      _ = _ := by ring
  constructor
  · apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun v hv => hpoint v ⟨hv.1.le, hv.2⟩)
  · intro t ht
    have h := norm_setIntegral_le_of_norm_le_const (f := m) (μ := volume)
      (s := Ioc t₀ t) measure_Ioc_lt_top
      (fun v hv => hpoint v ⟨hv.1.le, hv.2.trans ht.2⟩)
    rw [Real.volume_real_Ioc_of_le ht.1] at h
    calc
      _ ≤ _ := h
      _ ≤ (C_P*C_H*(1+G)*D)*δ :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      _ = _ := by ring

theorem critical_restartMean_block {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) {T C_P : ℝ} (hT : 0 ≤ T) (hCP : 0 ≤ C_P)
    {l : ℝ → ℝ} (hl : IntegrableOn l (Ioc 0 T)) :
    ∃ C ≥ (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ {N p : ℕ} (b : Batches N p), 2 ≤ p →
    ∀ (π : ℕ → Equiv.Perm (Fin N)) (τ : ℝ) (i : Fin N) (χ : Mollifier (n+1))
      (s t₁ δ η : ℝ), 0 < δ → δ < δ₀ → 0 ≤ s → s+δ ≤ t₁ → t₁ ≤ s+δ+δ → t₁ ≤ T →
      0 ≤ η → η ≤ δ^(((n+1 : ℕ) + 1 : ℝ)/2) →
    let R := δ^(((n+1 : ℕ) + 1 : ℝ)/2)
    ∀ θ : Space (n+1) → ℝ, Measurable θ → (∀ z, ‖θ z‖ ≤ 1) → (∀ z, 2*R < ‖z‖ → θ z = 0) →
    ∀ P : ℝ → Space (n+1) → Space (n+1) → ℝ,
      (∀ x, Measurable (fun z : ℝ × Space (n+1) => P z.1 x z.2)) →
      (∀ v ∈ Icc (s+δ) t₁, EndpointBounds (P v) (C_P / (v-s)^(((n+1 : ℕ) + 1 : ℝ)/2))) →
    ∀ (x x' : Fin N → Space (n+1)) (D : ℝ), (∀ j, ‖x j-x' j‖ ≤ D) →
    ∀ a a' : ℝ → Space (n+1), Measurable a → Measurable a' →
      ContinuousOn a (Icc s t₁) → ContinuousOn a' (Icc s t₁) →
    ∀ (drift : ℝ → Space (n+1) → Space (n+1)) (noise : ℝ → Space (n+1)),
      (∀ v ∈ Ioc s t₁, 0 ≤ l v) →
      (∀ v ∈ Ioc s t₁, ∀ y z, ‖drift v y-drift v z‖ ≤ l v*‖y-z‖) →
      IntegrableOn (fun v => drift v (a v)) (Ioc s t₁) →
      IntegrableOn (fun v => drift v (a' v)) (Ioc s t₁) →
      (∀ t ∈ Icc s t₁, a t = x i + (∫ v in Ioc s t, drift v (a v)) + noise t ∧
        a' t = x' i + (∫ v in Ioc s t, drift v (a' v)) + noise t) →
    let m := restartBatchMeanDifference b π τ i (χ.nearForce K η θ) P x x' a a'
    IntegrableOn m (Ioc (s+δ) t₁) ∧ ∀ t ∈ Icc (s+δ) t₁,
      ‖∫ v in Ioc (s+δ) t, m v‖ ≤ C*δ*D := by
  obtain ⟨B,hB,hmass⟩ := hK.nearForce_mass
  obtain ⟨h,hh,hsmall⟩ := small_lipschitz_integral hT hl
  refine ⟨C_P*B*(1+2), by positivity, h/2, by positivity, ?_⟩
  intro N p b hp π τ i χ s t₁ δ η hδ hδ₀ hs hst ht₁ hT₁ hη hηR
  dsimp only
  intro θ hmθ hθ hcut P hmP hP x x' D hx a a' ha ha' hc hc' drift noise hl₀ hlip hi hi' heq
  have hst' : s ≤ t₁ := by linarith
  obtain ⟨hHm, hHi, hHM⟩ := hmass χ _ η (Real.rpow_pos_of_pos hδ _) hη hηR θ hmθ hθ hcut
  have hsI : s ∈ Icc s t₁ := ⟨le_rfl, hst'⟩
  have hinit : a s-a' s = x i-x' i := by
    rw [(heq s hsI).1, (heq s hsI).2]
    simp
  have hsub (t : ℝ) (ht : t ∈ Icc s t₁) : Ioc s t ⊆ Ioc s t₁ := fun _ hv => ⟨hv.1, hv.2.trans ht.2⟩
  have hsync := synchronous_short_block hst' hc hc' (hinit ▸ hx i)
    (hl.mono_set (fun _ hv => ⟨hs.trans_lt hv.1,hv.2.trans hT₁⟩)) hl₀
    (hsmall s t₁ hs hst' hT₁ (by linarith)) drift hlip (by
      intro t ht
      rw [hinit, integral_sub (hi.mono_set (hsub t ht)) (hi'.mono_set (hsub t ht)),
        (heq t ht).1, (heq t ht).2]
      abel)
  exact restartBatchMean_block b hp π τ i hHi hHm hmP hδ (le_refl _) ht₁ hB hCP
    (by norm_num : (0:ℝ) ≤ 2) hHM hP x x' hx ha ha'
    (fun v hv => hsync v ⟨by linarith [hv.1], hv.2⟩)

theorem restart_scales (d : ℕ) {β δ₀ : ℝ} (hβ : 0 < β) (hδ₀ : 0 < δ₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let δ := (Real.log (Real.exp 1 * (N:ℝ)))^(-(2:ℝ))
      0 < δ ∧ δ < δ₀ ∧ (N:ℝ)^(-β) ≤ δ^(((d:ℝ)+1)/2) := by
  have hN : Filter.Tendsto (fun N : ℕ => Real.exp 1 * (N:ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.exp_pos _) tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hN
  have hδ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp hlog
  let c := (Real.exp 1)^β
  have hc : 0 < c := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hpow := hN.eventually ((isLittleO_log_rpow_rpow_atTop ((d:ℝ)+1) hβ).bound (inv_pos.mpr hc))
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ), hlog.eventually_gt_atTop 0,
    hδ.eventually_lt_const hδ₀, hpow] with N hNat hlogN hlt hle
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hNat
  change 0 < Real.log (Real.exp 1*(N:ℝ)) at hlogN
  refine ⟨Real.rpow_pos_of_pos hlogN _, hlt, ?_⟩
  change ‖Real.log (Real.exp 1*(N:ℝ)) ^ ((d:ℝ)+1)‖ ≤ c⁻¹ * ‖(Real.exp 1*(N:ℝ))^β‖ at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogN.le _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.mul_rpow (Real.exp_pos _).le hNpos.le] at hle
  change _ ≤ c⁻¹*(c*(N:ℝ)^β) at hle
  rw [inv_mul_cancel_left₀ hc.ne'] at hle
  rw [← Real.rpow_mul hlogN.le, show -(2:ℝ)*(((d:ℝ)+1)/2) = -((d:ℝ)+1) by ring,
    Real.rpow_neg hNpos.le, Real.rpow_neg hlogN.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hlogN _) hle

end RBMProof
