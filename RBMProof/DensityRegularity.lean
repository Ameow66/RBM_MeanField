module

public import RBMProof.Drift
public import RBMProof.HeatTranslation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace RBMProof

theorem heat_time_power {t a : ℝ} (ht : 0 < t) (ha : -1 < a) :
    IntegrableOn (fun s => (t-s)^a) (Ioo 0 t) ∧
      ∫ s in Ioo 0 t, (t-s)^a = t^(a+1)/(a+1) := by
  have hi : IntervalIntegrable (fun s : ℝ => s^a) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' ha
  constructor
  · have hi' : IntervalIntegrable (fun s : ℝ => (t-s)^a) volume 0 t := by
      simpa using (hi.comp_sub_left t).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hi').mono_set Ioo_subset_Ioc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^a), sub_self, sub_zero, integral_rpow (Or.inl ha)]
    rw [zero_rpow (by linarith), sub_zero]

def heatPair {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F w : Space d → E) (x : Space d) := ∫ y, inner ℝ (F (x-y)) (w y)

private theorem pair_bounds {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F w : Space d → E} {A B M : ℝ} (h : HeatL1 F A B)
    (hw : StronglyMeasurable w) (hM : 0 ≤ M) (hb : ∀ᵐ y ∂volume, ‖w y‖ ≤ M) :
    (∀ x, Integrable (fun y => inner ℝ (F (x-y)) (w y)) ∧ ‖heatPair F w x‖ ≤ M*A) ∧
    ∀ x x', ‖heatPair F w x-heatPair F w x'‖ ≤ (M*B)*sqrt ‖x-x'‖ := by
  have hpoint (x : Space d) : ∀ᵐ y ∂volume, ‖inner ℝ (F (x-y)) (w y)‖ ≤ ‖F (x-y)‖*M :=
    hb.mono fun y hy => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hi (x : Space d) : Integrable (fun y => inner ℝ (F (x-y)) (w y)) :=
    ((h.integrable.comp_sub_left x).norm.mul_const M).mono'
      ((h.integrable.comp_sub_left x).aestronglyMeasurable.inner hw.aestronglyMeasurable) (hpoint x)
  constructor
  · intro x
    refine ⟨hi x,?_⟩
    have H := norm_integral_le_of_norm_le ((h.integrable.comp_sub_left x).norm.mul_const M) (hpoint x)
    rw [integral_mul_const, integral_sub_left_eq_self (fun z => ‖F z‖), mul_comm] at H
    exact H.trans (mul_le_mul_of_nonneg_left h.size hM)
  · intro x x'
    rw [heatPair, heatPair, ← integral_sub (hi x) (hi x')]
    have hi' : Integrable (fun y => ‖F (x-y)-F (x'-y)‖) :=
      ((h.integrable.comp_sub_left x).sub (h.integrable.comp_sub_left x')).norm
    calc
      _ ≤ ∫ y, ‖F (x-y)-F (x'-y)‖*M := by
        apply norm_integral_le_of_norm_le (hi'.mul_const M)
        filter_upwards [hb] with y hy
        rw [← inner_sub_left]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      _ ≤ (B*sqrt ‖x-x'‖)*M := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (h.translation _ _) hM
      _ = _ := by ring

theorem measurable_meanForce {d : ℕ} {F : Space d → Space d} {u : ℝ → Space d → ℝ}
    (hF : Measurable F) (hu : Measurable u.uncurry) :
    Measurable (meanForce F u).uncurry := by
  have h : Measurable (fun z : (ℝ × Space d) × Space d =>
      u z.1.1 z.2 • F (z.1.2-z.2)) :=
    (hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).smul
      (hF.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def mildValue {d : ℕ} (σ : ℝ) (F : Space d → Space d) (u₀ : Space d → ℝ)
    (u : ℝ → Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  heatPair (heat d σ t) u₀ x - ∫ s in Ioo 0 t,
    heatPair (heatGradient d σ (t-s)) (fun y => u s y • meanForce F u s y) x

theorem MildDensity.ae_mildValue {d : ℕ} {σ T : ℝ} {F : Space d → Space d}
    {u₀ : Space d → ℝ} {u : ℝ → Space d → ℝ} (hmild : MildDensity σ T u₀ F u)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : u t =ᵐ[volume] mildValue σ F u₀ u t := by
  filter_upwards [hmild t ht] with x hx
  simpa only [mildValue, heatPair, real_inner_comm (heat d σ t _) _, Real.inner_apply,
    real_inner_smul_right] using hx.2.2.2

private theorem measurable_fluxPair {d : ℕ} {σ t : ℝ} {F : Space d → Space d} {u : ℝ → Space d → ℝ}
    (hF : Measurable F) (hu : Measurable u.uncurry) (x : Space d) :
    Measurable (fun s => heatPair (heatGradient d σ (t-s)) (fun y => u s y • meanForce F u s y) x) := by
  have hg : Measurable (fun z : ℝ × Space d => heatGradient d σ (t-z.1) (x-z.2)) := by
    unfold heatGradient heat; fun_prop
  have h : StronglyMeasurable (fun z : ℝ × Space d =>
      inner ℝ (heatGradient d σ (t-z.1) (x-z.2)) (u z.1 z.2 • meanForce F u z.1 z.2)) :=
    hg.stronglyMeasurable.inner (hu.smul (measurable_meanForce hF hu)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem mildValue_holder (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > (0:ℝ), ∀ {F : Space (n+1) → Space (n+1)}, Measurable F →
    ∀ {u₀ : Space (n+1) → ℝ} {M₀ : ℝ}, Measurable u₀ → 0 ≤ M₀ → (∀ᵐ y ∂volume, ‖u₀ y‖ ≤ M₀) →
    ∀ {u : ℝ → Space (n+1) → ℝ} {t V : ℝ}, Measurable u.uncurry → 0 < t → 0 ≤ V →
      (∀ s ∈ Ioo 0 t, ∀ᵐ y ∂volume, ‖u s y • meanForce F u s y‖ ≤ V) →
      ∀ x x', ‖mildValue σ F u₀ u t x-mildValue σ F u₀ u t x'‖ ≤
        C*(M₀*t^(-(1/4:ℝ))+4*V*t^(1/4:ℝ))*sqrt ‖x-x'‖ := by
  obtain ⟨C,hC,hheat⟩ := heatL1_bounds n hσ
  refine ⟨C,hC,?_⟩
  intro F hF u₀ M₀ h₀ hM₀ h₀b u t V hu ht hV hflux x x'
  let g (s : ℝ) (z : Space (n+1)) :=
    heatPair (heatGradient (n+1) σ (t-s)) (fun y => u s y • meanForce F u s y) z
  have hg (z : Space (n+1)) : Measurable (fun s => g s z) := measurable_fluxPair hF hu z
  have hpair (s : ℝ) (hs : s ∈ Ioo 0 t) := pair_bounds (hheat (t-s) (sub_pos.mpr hs.2)).2
    (w := fun y => u s y • meanForce F u s y) (by
      exact ((hu.smul (measurable_meanForce hF hu)).comp
        ((measurable_const (a := s)).prodMk measurable_id)).stronglyMeasurable) hV (hflux s hs)
  have hi_half := (heat_time_power (a := -(1/2:ℝ)) ht (by norm_num)).1
  obtain ⟨hi_three,hval⟩ := heat_time_power (a := -(3/4:ℝ)) ht (by norm_num)
  norm_num at hval
  have hi (z : Space (n+1)) : IntegrableOn (fun s => g s z) (Ioo 0 t) := by
    apply (hi_half.const_mul (V*C)).mono' (hg z).aestronglyMeasurable.restrict
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    refine ae_of_all _ fun s hs => ?_
    exact ((hpair s hs).1 z).2.trans_eq (by ring)
  let h := sqrt ‖x-x'‖
  have hdiff : ‖(∫ s in Ioo 0 t, g s x) - ∫ s in Ioo 0 t, g s x'‖ ≤
      (V*C*h)*(4*t^(1/4:ℝ)) := by
    rw [← integral_sub (hi x) (hi x')]
    calc
      _ ≤ ∫ s in Ioo 0 t, (V*C*h)*(t-s)^(-(3/4:ℝ)) := by
        apply norm_integral_le_of_norm_le (hi_three.const_mul _)
        apply (ae_restrict_iff' measurableSet_Ioo).mpr
        exact ae_of_all _ fun s hs => ((hpair s hs).2 x x').trans_eq (by dsimp only [h]; ring)
      _ = _ := by rw [integral_const_mul, hval]; ring
  have hinit := (pair_bounds (hheat t ht).1 h₀.stronglyMeasurable hM₀ h₀b).2 x x'
  unfold mildValue
  change ‖(_-∫ s in Ioo 0 t, g s x)-(_-∫ s in Ioo 0 t, g s x')‖ ≤ _
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hinit hdiff).trans_eq (by dsimp only [h]; ring))

theorem SequenceData.density_holder {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    {ρ ν β σ T : ℝ} (hσ : 0 < σ) (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ C ≥ (0:ℝ), ∀ k t, t ∈ Ioc 0 T →
      letI := S.measurableSpace k
      ∃ f : Space (n+1) → ℝ, (S.system k).density t =ᵐ[volume] f ∧
        ∀ x x', ‖f x-f x'‖ ≤ C*(t^(-(1/4:ℝ))+t^(1/4:ℝ))*sqrt ‖x-x'‖ := by
  obtain ⟨B,hB,hdrift⟩ := S.drift_bounds hK
  obtain ⟨M,hM,hu⟩ := S.bounded_marginals
  obtain ⟨M₀,h₀⟩ := S.density_bound
  obtain ⟨C,hC,hgain⟩ := mildValue_holder n hσ
  let Q := max (max 0 M₀) (4*(M*B))
  have hQ : 0 ≤ Q := (le_max_left 0 M₀).trans (le_max_left ..)
  refine ⟨C*Q,mul_nonneg hC.le hQ,?_⟩
  intro k t ht
  let _ := S.measurableSpace k
  let F := S.χ.force K ((S.N k:ℝ)^(-β))
  have hinit : ∀ᵐ y ∂volume, ‖S.initialDensity y‖ ≤ max 0 M₀ := h₀.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (S.initial_nonneg y)]
    exact hy.trans (le_max_right ..)
  have hf (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∀ᵐ y ∂volume, ‖(S.system k).density s y • meanForce F (S.system k).density s y‖ ≤ M*B := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    filter_upwards [(hu k s hs').bound] with y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hu k s hs').nonneg y)]
    exact mul_le_mul hy ((hdrift k s hs').1 y) (norm_nonneg _) hM
  refine ⟨_,(S.mild k).ae_mildValue ht,?_⟩
  intro x x'
  have hh := hgain (S.χ.measurable_force hK.measurable _) S.initial_measurable (le_max_left ..)
    hinit (S.system k).density_measurable ht.1 (mul_nonneg hM hB) hf x x'
  have hcoef := add_le_add
    (mul_le_mul_of_nonneg_right (show max 0 M₀ ≤ Q from le_max_left ..) (rpow_nonneg ht.1.le (-(1/4:ℝ))))
    (mul_le_mul_of_nonneg_right (show 4*(M*B) ≤ Q from le_max_right ..) (rpow_nonneg ht.1.le (1/4:ℝ)))
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hcoef hC.le).trans_eq (by ring)) (sqrt_nonneg _))

end RBMProof
