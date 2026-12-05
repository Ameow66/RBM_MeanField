module

public import RBMProof.TransitionSmoothing

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped NNReal Topology
namespace RBMProof

theorem heat_time_half {s t : ℝ} (hst : s < t) :
    IntegrableOn (fun v => (t-v)^(-(1/2:ℝ))) (Ioc s t) ∧
      (∫ v in Ioc s t, (t-v)^(-(1/2:ℝ))) = 2*sqrt (t-s) := by
  have hi : IntervalIntegrable (fun v : ℝ => v^(-(1/2:ℝ))) volume 0 (t-s) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hin := (hi.comp_sub_left t).symm
  rw [sub_sub_cancel,sub_zero] at hin
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).1 hin,?_⟩
  rw [← intervalIntegral.integral_of_le hst.le,intervalIntegral.integral_comp_sub_left (fun v : ℝ => v^(-(1/2:ℝ))),
    sub_self,integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
  rw [show -(1/2:ℝ)+1 = 1/2 by ring,zero_rpow (by norm_num),sub_zero,← sqrt_eq_rpow]
  ring

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.referenceField_bounded (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ B ≥ (0:ℝ), ∀ k v z, ‖S.referenceField k v z‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := S.drift_bounds hK
  refine ⟨B,hB,?_⟩
  intro k v z
  by_cases hv : v ∈ Icc 0 T
  · simpa [SequenceData.referenceField,hv] using (h k v hv).1 z
  · simp [SequenceData.referenceField,hv,hB]

theorem SequenceData.smoothed_crude (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (s : ℝ≥0)
    (t : ℝ) (x y : Space (n+1)) (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ S.smoothedTransition k i s t ε x y ∧
    S.smoothedTransition k i s t ε x y ≤ (4*Real.pi*σ*ε)^(-((n+1:ℕ):ℝ)/2) := by
  let _ := S.transition_probability hK k i s t x
  refine ⟨integral_nonneg (fun z => (heat_positive _ hσ hε _).le),?_⟩
  apply (le_abs_self _).trans
  have hh := norm_integral_le_of_norm_le_const (μ := S.transition k i s t x)
    (f := fun z => heat (n+1) σ ε (y-z)) (ae_of_all _ fun z => (abs_of_pos (heat_positive _ hσ hε _)).le.trans
      (heat_size (n+1) hσ hε (y-z)))
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs,SequenceData.smoothedTransition] using hh

private theorem integrated_heat_gradient (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) (i : Fin (S.N k)) (s : ℝ≥0) (v : ℝ) (x y : Space (n+1)) (hσ : 0 < σ)
    {u C B : ℝ} (hu : 0 < u) (hC : 0 ≤ C)
    (hd : ∀ z, ‖fderiv ℝ (heat (n+1) σ u) z‖ ≤ C/sqrt u*heat (n+1) σ (2*u) z)
    (hb : ∀ z, ‖S.referenceField k v z‖ ≤ B) :
    ‖∫ z, fderiv ℝ (heat (n+1) σ u) (y-z) (S.referenceField k v z) ∂S.transition k i s v x‖ ≤
      (C*B/sqrt u)*S.smoothedTransition k i s v (2*u) x y := by
  let μ := S.transition k i s v x
  let _ : IsProbabilityMeasure μ := S.transition_probability hK k i s v x
  have hu' : 0 < 2*u := by positivity
  have hh : Integrable (fun z => heat (n+1) σ (2*u) (y-z)) μ := (integrable_const
    ((4*Real.pi*σ*(2*u))^(-((n+1:ℕ):ℝ)/2))).mono'
    (((heat_smooth _ _ _).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun z => (abs_of_pos (heat_positive _ hσ hu' _)).le.trans (heat_size _ hσ hu' _))
  unfold SequenceData.smoothedTransition
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hh.const_mul _)
  refine ae_of_all _ fun z => ((fderiv ℝ _ _).le_opNorm _).trans ?_
  exact (mul_le_mul (hd _) (hb _) (norm_nonneg _) (by positivity [heat_positive (n+1) hσ hu' (y-z)])).trans_eq (by ring)

private theorem improve_heat_upper (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) (i : Fin (S.N k)) (s : ℝ≥0) (x y : Space (n+1)) (hσ : 0 < σ)
    {a H C B M : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hd : ∀ u > 0, ∀ z, ‖fderiv ℝ (heat (n+1) σ u) z‖ ≤ C/sqrt u*heat (n+1) σ (2*u) z)
    (hb : ∀ v z, ‖S.referenceField k v z‖ ≤ B)
    (hprev : ∀ v : ℝ≥0, s < v → (v:ℝ)-s ≤ H → ∀ e ≥ a, S.smoothedTransition k i s v e x y ≤
      M*(e+((v:ℝ)-s))^(-((n+1:ℕ):ℝ)/2)) (t : ℝ≥0) (hst : s < t) (htH : (t:ℝ)-s ≤ H) (ε : ℝ) (hε : a ≤ ε) :
    S.smoothedTransition k i s t ε x y ≤
      ((4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)+2*C*B*sqrt H*M)*(ε+((t:ℝ)-s))^(-((n+1:ℕ):ℝ)/2) := by
  let q := -((n+1:ℕ):ℝ)/2
  let w := (ε+((t:ℝ)-s))^q
  have he := ha.trans_le hε
  have hts : 0 < (t:ℝ)-s := sub_pos.mpr hst
  have hw : 0 < w := rpow_pos_of_pos (add_pos he hts) _
  let G (v : ℝ) := ∫ z, fderiv ℝ (heat (n+1) σ (ε+((t:ℝ)-v))) (y-z) (S.referenceField k v z)
    ∂S.transition k i s v x
  have hpoint (v : ℝ) (hv : v ∈ Ioo (s:ℝ) t) :
      ‖G v‖ ≤ ((C*B)*(M*w))*((t:ℝ)-v)^(-(1/2:ℝ)) := by
    let u := ε+((t:ℝ)-v)
    have hv' : 0 < (t:ℝ)-v := sub_pos.mpr hv.2
    have hu : 0 < u := add_pos he hv'
    have vs : 0 ≤ v := s.coe_nonneg.trans hv.1.le
    let v' := NNReal.mk v vs
    have hbound := hprev v' hv.1 (by change v-(s:ℝ) ≤ H; linarith [hv.2]) (2*u)
      (by dsimp [u]; linarith)
    have hscale : (2*u+(v-s))^q ≤ w := by
      apply Real.rpow_le_rpow_of_nonpos (z := q) (add_pos he hts) _
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      dsimp [u]; linarith
    have hprob : S.smoothedTransition k i s v (2*u) x y ≤ M*w :=
      hbound.trans (mul_le_mul_of_nonneg_left hscale hM)
    have hcoeff : C*B/sqrt u ≤ C*B/sqrt ((t:ℝ)-v) :=
      div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 hv') (sqrt_le_sqrt (by dsimp [u]; linarith))
    calc
      _ ≤ C*B/sqrt u*S.smoothedTransition k i s v (2*u) x y :=
        integrated_heat_gradient hK S k i s v x y hσ hu hC (hd u hu) (hb v)
      _ ≤ (C*B/sqrt ((t:ℝ)-v))*(M*w) :=
        mul_le_mul hcoeff hprob (S.smoothed_crude hK k i s v x y hσ (by positivity)).1 (by positivity)
      _ = _ := by rw [Real.rpow_neg hv'.le,← Real.sqrt_eq_rpow]; ring
  obtain ⟨hI,hval⟩ := heat_time_half (s := (s:ℝ)) (t := (t:ℝ)) hst
  have hi : ‖∫ v in Ioc (s:ℝ) t, G v‖ ≤ ((C*B)*(M*w))*(2*sqrt ((t:ℝ)-s)) := by
    rw [← hval,← integral_const_mul]
    apply norm_integral_le_of_norm_le (hI.const_mul _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (s:ℝ)) (b := (t:ℝ))),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (t:ℝ))] with v hv hne
    exact hpoint v ⟨hv.1,lt_of_le_of_ne hv.2 hne⟩
  have hi' := hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt htH) (by norm_num : 0 ≤ (2:ℝ)))
    (by positivity))
  rw [S.smoothed_transition_identity hK k i x y hst hσ he]
  have h0 := heat_size (n+1) hσ (add_pos he hts) (y-x)
  rw [mul_rpow (by positivity : 0 ≤ 4*Real.pi*σ) (add_pos he hts).le] at h0
  change _ ≤ (4*Real.pi*σ)^q*w at h0
  change _ - (∫ v in Ioc (s:ℝ) t, G v) ≤ ((4*Real.pi*σ)^q+2*C*B*sqrt H*M)*w
  rw [Real.norm_eq_abs] at hi'
  linarith only [h0,hi',neg_le_abs (∫ v in Ioc (s:ℝ) t, G v)]

theorem SequenceData.short_heat_upper (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∀ k (i : Fin (S.N k)) (s t : ℝ≥0), s < t → (t:ℝ)-s ≤ H →
      ∀ ε > 0, ∀ x y, S.smoothedTransition k i s t ε x y ≤
        2*(4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)*(ε+((t:ℝ)-s))^(-((n+1:ℕ):ℝ)/2) := by
  obtain ⟨C,hC,hd⟩ := heat_derivative_gaussian (n+1) hσ
  obtain ⟨B,hB,hb⟩ := S.referenceField_bounded hK
  let r := (4*(C*B+1))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let H := r^2
  have hH : 0 < H := sq_pos_of_pos hr
  have hsmall : 2*C*B*sqrt H ≤ 1/2 := by
    rw [show sqrt H = r from Real.sqrt_sq hr.le]
    dsimp [r]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨H,hH,?_⟩
  intro k i s t hst htH a ha x y
  let q := ((n+1:ℕ):ℝ)/2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let A := (4*Real.pi*σ)^(-q)
  let M := A*(1+H/a)^q
  have hA : 0 < A := rpow_pos_of_pos (by positivity) _
  have hM : 0 < M := by dsimp [M]; exact mul_pos hA (rpow_pos_of_pos (by positivity) _)
  have hq' : -((n+1:ℕ):ℝ)/2 = -q := by dsimp [q]; ring
  let good (D : ℝ) := ∀ v : ℝ≥0, s < v → (v:ℝ)-s ≤ H → ∀ e ≥ a,
    S.smoothedTransition k i s v e x y ≤ D*(e+((v:ℝ)-s))^(-q)
  have initial : good M := by
    intro v hv hlen e he
    have he' := ha.trans_le he
    have hh : 0 < (v:ℝ)-s := sub_pos.mpr hv
    have hw := add_pos he' hh
    have hscale : (e+((v:ℝ)-s))/e ≤ 1+H/a := by
      rw [add_div,div_self he'.ne']
      exact add_le_add le_rfl (div_le_div₀ hH.le hlen ha he)
    have hratio := Real.rpow_le_rpow (div_nonneg hw.le he'.le) hscale hq
    rw [Real.div_rpow hw.le he'.le] at hratio
    have hcr := (S.smoothed_crude hK k i s v x y hσ he').2
    rw [hq',mul_rpow (by positivity : 0 ≤ 4*Real.pi*σ) he'.le] at hcr
    apply hcr.trans
    change A*e^(-q) ≤ (A*(1+H/a)^q)*(e+((v:ℝ)-s))^(-q)
    rw [Real.rpow_neg he'.le,Real.rpow_neg hw.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hw _),mul_comm,← div_eq_mul_inv]
    exact hratio
  have step {D : ℝ} (hD : 0 ≤ D) (hh : good D) : good (A+D/2) := by
    intro v hv hlen e he
    have hprev : ∀ v : ℝ≥0, s < v → (v:ℝ)-s ≤ H → ∀ e ≥ a, S.smoothedTransition k i s v e x y ≤
        D*(e+((v:ℝ)-s))^(-((n+1:ℕ):ℝ)/2) := by simpa only [hq'] using hh
    have h := improve_heat_upper hK S k i s x y hσ ha hC.le hB hD hd (hb k) hprev v hv hlen e he
    rw [hq'] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (add_nonneg (ha.le.trans he) (sub_nonneg.mpr hv.le)) _)
    change A+2*C*B*sqrt H*D ≤ A+D/2
    linarith [mul_le_mul_of_nonneg_right hsmall hD]
  have iter : ∀ j : ℕ, good (2*A+M*(1/2:ℝ)^j) := by
    intro j
    induction j with
    | zero =>
      intro v hv hlen e he
      apply (initial v hv hlen e he).trans
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (add_nonneg (ha.le.trans he) (sub_nonneg.mpr hv.le)) _)
      simp
      linarith
    | succ j ih =>
      have h := step (by positivity) ih
      rw [show 2*A+M*(1/2:ℝ)^(j+1) = A+(2*A+M*(1/2:ℝ)^j)/2 by rw [pow_succ]; ring]
      exact h
  rw [hq']
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M
  have hlim := (htend.const_add (2*A)).mul_const ((a+((t:ℝ)-s))^(-q))
  simp only [mul_zero,add_zero] at hlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun j => iter j t hst htH a le_rfl)

end RBMProof
