module

public import RBMProof.ComparisonScales

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

private abbrev massPower (d : ℕ) : ℝ := (d:ℝ)/2
private abbrev gradPower (d : ℕ) : ℝ := massPower d + 1/2

private structure ComparisonData (S : SequenceData (n+1) K ρ ν β σ T) where
  C : ℝ
  B : ℝ
  L : ℝ
  U : ℝ
  H : ℝ
  C_pos : 0 < C
  B_nonneg : 0 ≤ B
  L_nonneg : 0 ≤ L
  U_pos : 0 < U
  H_pos : 0 < H
  H_le : H ≤ 1
  small : 2*((C*B+2*C*L*U)*2^(gradPower (n+1)))*sqrt H ≤ 1/2
  deriv : ∀ u > 0,
    (∀ z : Space (n+1), ‖fderiv ℝ (heat (n+1) σ u) z‖ ≤ C/sqrt u*heat (n+1) σ (2*u) z) ∧
    (∀ z : Space (n+1), ‖fderiv ℝ (heat (n+1) σ u) z‖ ≤ C*u^(-gradPower (n+1))) ∧
    (∀ a x y : Space (n+1), |fderiv ℝ (heat (n+1) σ u) x a-fderiv ℝ (heat (n+1) σ u) y a| ≤
      C*u^(-(gradPower (n+1)+1/2))*‖a‖*‖x-y‖)
  bound : ∀ k v z, ‖S.referenceField k v z‖ ≤ B
  slope : ∀ k v, v ∈ Ioc 0 T → ∀ x y, ‖S.referenceField k v x-S.referenceField k v y‖ ≤
    (L*(1+v^(-(1/4:ℝ))))*‖x-y‖
  integrable : IntegrableOn (fun v : ℝ => L*(1+v^(-(1/4:ℝ)))) (Ioc 0 T)
  half : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s ≤ H →
    (∫ v in Ioc s t, L*(1+v^(-(1/4:ℝ)))) ≤ 1/2
  upper : ∀ k (i : Fin (S.N k)) (s t : ℝ≥0), s < t → (t:ℝ)-s ≤ H →
    ∀ e > 0, ∀ x y, S.smoothedTransition k i s t e x y ≤ U*((t:ℝ)-s)^(-massPower (n+1))

private theorem comparisonData_exists (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) : Nonempty (ComparisonData S) := by
  obtain ⟨C,hC,hg⟩ := heat_spatial_scales (n+1) hσ
  obtain ⟨B,hB,hb⟩ := S.referenceField_bounded hK
  obtain ⟨L,hL,hli,_,hl⟩ := S.integrable_drift_slope hK hσ hT
  obtain ⟨h,hh,hhalf⟩ := small_lipschitz_integral hT.le hli
  obtain ⟨h',hh',hu⟩ := S.short_heat_upper hK hσ
  let U := 2*(4*Real.pi*σ)^(-massPower (n+1))
  have hU : 0 < U := by dsimp [U]; positivity
  let P := (C*B+2*C*L*U)*2^(gradPower (n+1))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  let r := (4*(P+1))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let H := min (min (h/2) h') (min 1 (r^2))
  have hH : 0 < H := lt_min (lt_min (half_pos hh) hh') (lt_min zero_lt_one (sq_pos_of_pos hr))
  have h₁ : H ≤ h/2 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : H ≤ h' := (min_le_left ..).trans (min_le_right ..)
  have h₃ : H ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h₄ : H ≤ r^2 := (min_le_right ..).trans (min_le_right ..)
  have hsmall : 2*P*sqrt H ≤ 1/2 := by
    have he := (sqrt_le_sqrt h₄).trans_eq (sqrt_sq hr.le)
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*P)).trans
    dsimp [r]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨⟨C,B,L,U,H,hC,hB,hL,hU,hH,h₃,hsmall,?_,hb,?_,hli,?_,?_⟩⟩
  · intro u hupos
    rw [show -gradPower (n+1) = -(((n+1:ℕ):ℝ)+1)/2 by unfold gradPower massPower; ring,
      show -(gradPower (n+1)+1/2) = -(((n+1:ℕ):ℝ)+2)/2 by unfold gradPower massPower; ring]
    exact hg u hupos
  · intro k v hv x y
    simpa [SequenceData.referenceField,show v ∈ Icc 0 T from ⟨hv.1.le,hv.2⟩] using hl k v hv x y
  · intro s t hs hst ht hlen
    exact hhalf s t hs hst ht (lt_of_le_of_lt (hlen.trans h₁) (half_lt_self hh))
  · intro k i s t hst hlen e he x y
    have hp := hu k i s t hst (hlen.trans h₂) e he x y
    rw [show -((n+1:ℕ):ℝ)/2 = -massPower (n+1) by unfold massPower; ring] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (sub_pos.mpr hst) (by linarith)
      (neg_nonpos.mpr (by unfold massPower; positivity))) hU.le)

private def earlyConstant (d : ℕ) (C B : ℝ) :=
  max (3*C*B*2^(gradPower d+1/2)) (2*C*2^(gradPower d))

private def comparisonWeight (d : ℕ) (x x' a : Space d) (h : ℝ) :=
  (‖x-x'‖+‖a‖)*h^(-gradPower d)

private theorem compare_step (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (E : ComparisonData S) (hσ : 0 < σ)
    (k : ℕ) (i : Fin (S.N k)) (x x' a y : Space (n+1)) {s t : ℝ≥0}
    (hst : s < t) (ht : (t:ℝ) ≤ T) (hlen : (t:ℝ)-s ≤ E.H) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (prev : ∀ v : ℝ≥0, s < v → v ≤ t → ∀ e > 0, ∀ z,
      |S.smoothedTransition k i s v e x z-S.smoothedTransition k i s v e x' (z-a)| ≤
        M*comparisonWeight (n+1) x x' a ((v:ℝ)-s)) :
    |S.smoothedTransition k i s t ε x y-S.smoothedTransition k i s t ε x' (y-a)| ≤
      ((E.C+2*earlyConstant (n+1) E.C E.B+1)+M/2)*comparisonWeight (n+1) x x' a ((t:ℝ)-s) := by
  let d := n+1
  let h := (t:ℝ)-s
  let D := ‖x-x'‖+‖a‖
  let l (v : ℝ) := E.L*(1+v^(-(1/4:ℝ)))
  let W := D*h^(-gradPower d)
  let A := earlyConstant d E.C E.B
  let P := (E.C*E.B+2*E.C*E.L*E.U)*2^(gradPower d)
  let u (v : ℝ) := ε+((t:ℝ)-v)
  let F (x y : Space d) (v : ℝ) := heatFlux (S.transition k i s v x) σ (u v) y (S.referenceField k v)
  have hC := E.C_pos.le
  have hB := E.B_nonneg
  have hL := E.L_nonneg
  have hU := E.U_pos.le
  have hh : 0 < h := sub_pos.mpr hst
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hW : 0 ≤ W := mul_nonneg hD (rpow_nonneg hh.le _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ 2*E.C*2^(gradPower d)).trans (le_max_right ..)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hq : 0 ≤ gradPower d := by unfold gradPower massPower; positivity
  have hq₀ : 0 ≤ massPower d := by unfold massPower; positivity
  have hsub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 T := fun _ hv => ⟨s.coe_nonneg.trans_lt hv.1,hv.2.trans ht⟩
  have hli : IntegrableOn l (Ioc (s:ℝ) t) := E.integrable.mono_set hsub
  have hl (v : ℝ) (hv : v ∈ Ioc (s:ℝ) t) : 0 ≤ l v :=
    mul_nonneg hL (add_nonneg zero_le_one (rpow_nonneg (hsub hv).1.le _))
  have hhalf := E.half s t s.coe_nonneg hst.le ht hlen
  have hf v (hv : v ∈ Ioc (s:ℝ) t) := E.slope k v (hsub hv)
  have ha : ‖a‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  have hx : ‖x-x'‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hint := integrate_half_bounds (s := (s:ℝ)) (t := (t:ℝ)) (E := W) (A := A) (P := P*(M+1))
    (g := fun v => F x y v-F x' (y-a) v) hst hlen E.H_le hW hA (by positivity)
    hli hl (hhalf.trans (by norm_num)) 
  have h₁ (v : ℝ) (hv : v ∈ Ioo (s:ℝ) t) (hm : v-s ≤ h/2) :
      ‖F x y v-F x' (y-a) v‖ ≤ W*(A/sqrt h+A*l v) := by
    have hv' : v ∈ Ioc (s:ℝ) t := ⟨hv.1,hv.2.le⟩
    have hu : 0 < u v := add_pos hε (sub_pos.mpr hv.2)
    obtain ⟨_,hg,hj⟩ := E.deriv (u v) hu
    let _ := S.measurableSpace k
    let _ := S.probability k
    let Q := (S.P k).map ((S.system k).inputs.futureNoise s i)
    let _ : IsProbabilityMeasure Q := (hasLaw_map ((S.system k).law.futureNoise_aemeasurable s i)).isProbabilityMeasure_iff.1 inferInstance
    have hxy z := (S.synchronous_reference hK k (show (s:ℝ) ≤ t from hst.le) hli hl hf hhalf x x' z v
      ⟨hv.1.le,hv.2.le⟩).1.trans (mul_le_mul_of_nonneg_left hx (by norm_num : 0 ≤ (2:ℝ)))
    apply (early_flux_shift (P := Q) (S.reference_transition_law hK k i s v x)
      (S.reference_transition_law hK k i s v x') (by positivity) (by positivity) hB (hl v hv')
      hg hj (S.referenceField_continuous hK k v) (E.bound k v) (hf v hv') a y ha hxy).trans
    apply early_comparison_scale hh _ hq hC hB hD (hl v hv') (le_max_left ..) (le_max_right ..)
    dsimp [h,u] at hm ⊢
    linarith
  have h₂ (v : ℝ) (hv : v ∈ Ioo (s:ℝ) t) (hm : h/2 ≤ v-s) :
      ‖F x y v-F x' (y-a) v‖ ≤ W*((P*(M+1))*((t:ℝ)-v)^(-(1/2:ℝ))) := by
    have hv' : v ∈ Ioc (s:ℝ) t := ⟨hv.1,hv.2.le⟩
    have hw : 0 < v-s := sub_pos.mpr hv.1
    have hr : 0 < (t:ℝ)-v := sub_pos.mpr hv.2
    have hu : 0 < u v := add_pos hε hr
    let v' := NNReal.mk v (hsub hv').1.le
    have hlen' : v-(s:ℝ) ≤ E.H := (sub_le_sub_right hv.2.le _).trans hlen
    let _ := S.transition_probability hK k i s v x
    let _ := S.transition_probability hK k i s v x'
    have hs (e : ℝ) (he : 0 < e) (z : Space d) := prev v' hv.1 hv.2.le e he z
    have hub := E.upper k i s v' hv.1 hlen' (2*u v) (by positivity) x' (y-a)
    have hz := slope_after_half hL s.coe_nonneg hv.1 (hlen'.trans E.H_le)
    have hprev (e : ℝ) (he : 0 < e) (z : Space d) :
        |heatSmear (S.transition k i s v x) σ e z-heatSmear (S.transition k i s v x') σ e (z-a)| ≤
        M*D*(v-s)^(-gradPower d) := (hs e he z).trans_eq (mul_assoc M D ((v-s)^(-gradPower d))).symm
    have hbnd := late_flux_shift hσ hu hC hB (show 0 ≤ M*D*(v-s)^(-gradPower d) by positivity)
      (E.deriv _ hu).1 (S.referenceField_continuous hK k v) (E.bound k v) (hf v hv') a y hprev
    apply hbnd.trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hub (by positivity [hl v hv']))).trans
    apply (late_comparison_scale (q := massPower d) hh hm hr (show (t:ℝ)-v ≤ u v by dsimp [u]; linarith)
      hq₀ hC hB hD hL hU hM (hl v hv') (norm_nonneg _) ha hz).trans
    apply mul_le_mul_of_nonneg_left _ hW
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hr.le _)
    dsimp only [P]
    have hpos : 0 ≤ 2*E.C*E.L*E.U := by positivity
    have haux : E.C*E.B*M+2*E.C*E.L*E.U ≤ (E.C*E.B+2*E.C*E.L*E.U)*(M+1) := by
      nlinarith only [mul_nonneg hC hB,mul_nonneg hpos hM]
    exact (mul_le_mul_of_nonneg_right haux (by positivity)).trans_eq (by ring)
  have hi := hint h₁ h₂
  have hfree : |heat d σ (ε+h) (y-x)-heat d σ (ε+h) (y-a-x')| ≤ E.C*W := by
    have hg := (E.deriv (ε+h) (add_pos hε hh)).2.1
    have hc := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := heat d σ (ε+h)) (fun w _ => (heat_smooth _ _ _).differentiable (by simp) w) (fun w _ => hg w)
      (mem_univ (y-a-x')) (mem_univ (y-x))
    have he : (y-x)-(y-a-x') = a-(x-x') := by abel
    have hd := norm_sub_le a (x-x')
    rw [he] at hc
    apply hc.trans
    have ht' := rpow_le_rpow_of_nonpos hh (show h ≤ ε+h by linarith) (neg_nonpos.mpr hq)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht' hC) (hd.trans_eq (add_comm ..)) (norm_nonneg _)
      (mul_nonneg hC (rpow_nonneg hh.le _))).trans_eq (by dsimp only [W,D]; ring)
  have hident (x y : Space d) : S.smoothedTransition k i s t ε x y =
      heat d σ (ε+h) (y-x) - ∫ v in Ioc (s:ℝ) t, F x y v := S.smoothed_transition_identity hK k i x y hst hσ hε
  rw [hident,hident,sub_sub_sub_comm,← integral_sub (S.flux_integrable hK k i x y hσ hε)
    (S.flux_integrable hK k i x' (y-a) hσ hε)]
  rw [← Real.norm_eq_abs]
  apply (norm_sub_le ..).trans
  apply (add_le_add hfree hi).trans
  change E.C*W+W*(2*A+2*(P*(M+1))*sqrt E.H) ≤ ((E.C+2*A+1)+M/2)*W
  have hsmall := mul_le_mul_of_nonneg_right E.small (show 0 ≤ M+1 by linarith)
  change (2*P*sqrt E.H)*(M+1) ≤ _ at hsmall
  nlinarith only [mul_le_mul_of_nonneg_right hsmall hW,hW]

theorem SequenceData.short_transition_increment (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ k (i : Fin (S.N k)) (s t : ℝ≥0),
      s < t → (t:ℝ) ≤ T → (t:ℝ)-s ≤ H → ∀ e > 0, ∀ x x' a y,
      |S.smoothedTransition k i s t e x y-S.smoothedTransition k i s t e x' (y-a)| ≤
        C*(‖x-x'‖+‖a‖)*((t:ℝ)-s)^(-(((n+1:ℕ):ℝ)+1)/2) := by
  obtain ⟨E⟩ := comparisonData_exists hK S hσ hT
  let d := n+1
  let F := E.C+2*earlyConstant d E.C E.B+1
  have hC := E.C_pos
  have hU := E.U_pos
  have hH := E.H_pos
  have hA : 0 ≤ earlyConstant d E.C E.B :=
    (by positivity : 0 ≤ 2*E.C*2^(gradPower d)).trans (le_max_right ..)
  have hF : 0 < F := by dsimp only [F]; positivity
  refine ⟨E.H,hH,2*F,by positivity,?_⟩
  intro k i s t hst ht hlen e he x x' a y
  let D := ‖x-x'‖+‖a‖
  have hD₀ : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hD₀.eq_or_lt with hzero | hD
  · have hx : x=x' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by
          dsimp only [D] at hzero; linarith [norm_nonneg a]) (norm_nonneg _)))
    have ha : a=0 := norm_eq_zero.mp (le_antisymm (by dsimp only [D] at hzero; linarith [norm_nonneg (x-x')]) (norm_nonneg _))
    simp [hx,ha]
  let good (M : ℝ) := ∀ v : ℝ≥0, s < v → v ≤ t → ∀ f > 0, ∀ z,
    |S.smoothedTransition k i s v f x z-S.smoothedTransition k i s v f x' (z-a)| ≤
      M*comparisonWeight d x x' a ((v:ℝ)-s)
  let M₀ := (2*E.U*sqrt E.H)/D
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hW (v : ℝ≥0) (hv : s < v) : 0 ≤ comparisonWeight d x x' a ((v:ℝ)-s) :=
    mul_nonneg hD₀ (rpow_nonneg (sub_nonneg.mpr hv.le) _)
  have initial : good M₀ := by
    intro v hv hvt f hf z
    have hlen' : (v:ℝ)-s ≤ E.H := (sub_le_sub_right (show (v:ℝ) ≤ t from hvt) _).trans hlen
    have hw : 0 < (v:ℝ)-s := sub_pos.mpr hv
    have h₁ := E.upper k i s v hv hlen' f hf x z
    have h₂ := E.upper k i s v hv hlen' f hf x' (z-a)
    have hp₁ := (S.smoothed_crude hK k i s v x z hσ hf).1
    have hp₂ := (S.smoothed_crude hK k i s v x' (z-a) hσ hf).1
    have hpow : ((v:ℝ)-s)^(-massPower d) = sqrt ((v:ℝ)-s)*((v:ℝ)-s)^(-gradPower d) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hw]
      congr 1; unfold gradPower; ring
    have hsum : |S.smoothedTransition k i s v f x z-S.smoothedTransition k i s v f x' (z-a)| ≤
        2*E.U*((v:ℝ)-s)^(-massPower d) := by
      rw [abs_le]; dsimp only [d]; constructor <;> linarith only [h₁,h₂,hp₁,hp₂]
    apply hsum.trans
    rw [hpow]
    change 2*E.U*(sqrt ((v:ℝ)-s)*_) ≤ (2*E.U*sqrt E.H/D)*(D*_)
    calc
      _ ≤ 2*E.U*(sqrt E.H*((v:ℝ)-s)^(-gradPower d)) := by gcongr
      _ = _ := by field_simp [hD.ne']
  have step {M : ℝ} (hM : 0 ≤ M) (hg : good M) : good (F+M/2) := by
    intro v hv hvt f hf z
    exact compare_step hK S E hσ k i x x' a z hv (le_trans (show (v:ℝ) ≤ t from hvt) ht)
      ((sub_le_sub_right (show (v:ℝ) ≤ t from hvt) _).trans hlen) hf hM
      (fun r hr hrv => hg r hr (hrv.trans hvt))
  have iter : ∀ j : ℕ, good (2*F+M₀*(1/2:ℝ)^j) := by
    intro j
    induction j with
    | zero =>
      intro v hv hvt f hf z
      apply (initial v hv hvt f hf z).trans
      apply mul_le_mul_of_nonneg_right _ (hW v hv)
      simp; linarith
    | succ j ih =>
      rw [show 2*F+M₀*(1/2:ℝ)^(j+1) = F+(2*F+M₀*(1/2:ℝ)^j)/2 by rw [pow_succ]; ring]
      exact step (by positivity) ih
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul M₀).const_add (2*F)).mul_const (comparisonWeight d x x' a ((t:ℝ)-s))
  simp only [mul_zero,add_zero] at hlim
  have hend := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun j => iter j t hst le_rfl e he y)
  apply hend.trans_eq
  rw [show -(((n+1:ℕ):ℝ)+1)/2 = -gradPower d by unfold gradPower massPower d; ring]
  unfold comparisonWeight; ring

end RBMProof
