module

public import RBMProof.TransitionFlux

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem half_power_bound {h u q : ℝ} (hh : 0 < h) (hu : h/2 ≤ u) (hq : 0 ≤ q) :
    u^(-q) ≤ 2^q*h^(-q) := by
  have hr := Real.rpow_le_rpow_of_nonpos (half_pos hh) hu (neg_nonpos.mpr hq)
  rw [Real.div_rpow hh.le (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),
    div_inv_eq_mul,mul_comm] at hr
  exact hr

theorem slope_after_half {C s v : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hvs : s < v) (hv : v-s ≤ 1) :
    C*(1+v^(-(1/4:ℝ))) ≤ (2*C)*(v-s)^(-(1/2:ℝ)) := by
  have hh := sub_pos.mpr hvs
  have h₁ : v^(-(1/4:ℝ)) ≤ (v-s)^(-(1/4:ℝ)) :=
    rpow_le_rpow_of_nonpos hh (by linarith) (by norm_num)
  have h₂ : (v-s)^(-(1/4:ℝ)) ≤ (v-s)^(-(1/2:ℝ)) :=
    rpow_le_rpow_of_exponent_ge hh hv (by norm_num)
  have h₃ : 1 ≤ (v-s)^(-(1/2:ℝ)) := by
    rw [← Real.rpow_zero (v-s)]
    exact rpow_le_rpow_of_exponent_ge hh hv (by norm_num)
  linarith [mul_le_mul_of_nonneg_left (h₁.trans h₂) hC,mul_le_mul_of_nonneg_left h₃ hC]

theorem integrate_half_bounds {s t H E A P : ℝ} (hst : s < t) (htH : t-s ≤ H) (hH : H ≤ 1)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hP : 0 ≤ P) {l g : ℝ → ℝ}
    (hl : IntegrableOn l (Ioc s t)) (hl₀ : ∀ v ∈ Ioc s t, 0 ≤ l v) (hl₁ : (∫ v in Ioc s t, l v) ≤ 1)
    (h₁ : ∀ v ∈ Ioo s t, v-s ≤ (t-s)/2 → ‖g v‖ ≤ E*(A/sqrt (t-s)+A*l v))
    (h₂ : ∀ v ∈ Ioo s t, (t-s)/2 ≤ v-s → ‖g v‖ ≤ E*(P*(t-v)^(-(1/2:ℝ)))) :
    ‖∫ v in Ioc s t, g v‖ ≤ E*(2*A+2*P*sqrt H) := by
  have hh := sub_pos.mpr hst
  obtain ⟨hi,hval⟩ := heat_time_half hst
  have hc := integrableOn_const (C := A/sqrt (t-s)) (s := Ioc s t) (μ := volume) measure_Ioc_lt_top.ne
  have hi' := ((hc.add (hl.const_mul A)).add (hi.const_mul P)).const_mul E
  have hp : ‖∫ v in Ioc s t, g v‖ ≤
      ∫ v in Ioc s t, E*((A/sqrt (t-s)+A*l v)+P*(t-v)^(-(1/2:ℝ))) := by
    apply norm_integral_le_of_norm_le hi'
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := s) (b := t)),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t)] with v hv hne
    have hvt : v < t := lt_of_le_of_ne hv.2 hne
    by_cases h : v-s ≤ (t-s)/2
    · exact (h₁ v ⟨hv.1,hvt⟩ h).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hP (rpow_nonneg (sub_nonneg.mpr hv.2) _))) hE)
    · exact (h₂ v ⟨hv.1,hvt⟩ (le_of_not_ge h)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg (by positivity) (mul_nonneg hA (hl₀ v hv)))) hE)
  apply hp.trans
  have hmid : IntegrableOn (fun v => A/sqrt (t-s)+A*l v) (Ioc s t) := hc.add (hl.const_mul A)
  rw [integral_const_mul,integral_add hmid (hi.const_mul P),
    integral_add hc (hl.const_mul A),integral_const_mul,integral_const_mul,hval,
    setIntegral_const,Real.volume_real_Ioc_of_le hst.le,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hE
  have hsqrt : sqrt (t-s) ≤ 1 := (sqrt_le_sqrt (htH.trans hH)).trans_eq (by simp)
  have he : (t-s)*(A/sqrt (t-s)) = A*sqrt (t-s) := by
    field_simp [(sqrt_pos.2 hh).ne']; rw [sq_sqrt hh.le,mul_comm]
  rw [he]
  linarith [mul_le_of_le_one_right hA hsqrt,mul_le_mul_of_nonneg_left hl₁ hA,
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt htH) hP]

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.flux_integrable (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (x y : Space (n+1))
    {s t : ℝ≥0} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun v => heatFlux (S.transition k i s v x) σ (ε+((t:ℝ)-v)) y
      (S.referenceField k v)) (Ioc (s:ℝ) t) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
  let _ : IsProbabilityMeasure Q := (hasLaw_map ((S.system k).law.futureNoise_aemeasurable s i)).isProbabilityMeasure_iff.1 inferInstance
  let E := Fin (n+1) → NoiseSamples
  let Y (q : ℝ × E) := S.referenceMap k s q.1 (x,q.2)
  let u (v : ℝ) := ε+((t:ℝ)-v)
  let b := S.referenceField k
  let F (q : ℝ × E) := fderiv ℝ (heat (n+1) σ (u q.1)) (y-Y q) (b q.1 (Y q))
  have hY : Measurable Y := (S.measurable_referenceMap hK k s).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hb : Measurable (fun q : ℝ × E => b q.1 (Y q)) := (S.referenceField_measurable hK k).comp (measurable_fst.prodMk hY)
  have hu : Measurable u := by unfold u; fun_prop
  have hmF : Measurable F := by
    dsimp only [F]
    simp only [(hasFDerivAt_heat _ _ _ _).fderiv,smul_apply,innerSL_apply_apply,smul_eq_mul]
    apply Measurable.mul
    · unfold heat
      fun_prop
    · exact continuous_inner.measurable.comp ((measurable_const.sub hY).prodMk hb)
  have he (v : ℝ) : heatFlux (S.transition k i s v x) σ (u v) y (b v) = ∫ z, F (v,z) ∂Q := by
    exact ((S.reference_transition_law hK k i s v x).integral_comp
      (f := fun z => fderiv ℝ (heat (n+1) σ (u v)) (y-z) (b v z))
      (((heat_smooth _ _ _).continuous_fderiv_apply (by simp)).comp
        ((continuous_const.sub continuous_id).prodMk (S.referenceField_continuous hK k v))).aestronglyMeasurable).symm
  obtain ⟨B,hB,hbound⟩ := S.referenceField_bounded hK
  obtain ⟨C,hC,hgrad⟩ := heat_spatial_scales (n+1) hσ
  let q := -(((n+1:ℕ):ℝ)+1)/2
  have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  change IntegrableOn (fun v => heatFlux _ σ (u v) y (b v)) _
  simp_rw [he]
  apply (integrableOn_const (C := C*ε^q*B) measure_Ioc_lt_top.ne).mono'
    (hmF.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioc).2
  refine ae_of_all _ fun v hv => ?_
  have hle : ε ≤ u v := le_add_of_nonneg_right (sub_nonneg.mpr hv.2)
  have hG := (hgrad (u v) (hε.trans_le hle)).2.1
  have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun z => F (v,z))
    (ae_of_all _ fun z => ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul ((hG _).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hε hle hq) hC.le))
      (hbound k v _) (norm_nonneg _) (mul_nonneg hC.le (rpow_nonneg hε.le _))))
  simpa only [probReal_univ,mul_one] using h

end RBMProof
