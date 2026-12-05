module

public import RBMProof.DensityRegularity
public import RBMProof.Localization

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
namespace RBMProof

private def localForce {d : ℕ} (K : Space d → Space d) (z : Space d) := unitCutoff z • K z
private def outerForce {d : ℕ} (K : Space d → Space d) (z : Space d) := (1-unitCutoff z) • K z

private theorem local_size {d : ℕ} (K : Space d → Space d) (z : Space d) :
    ‖localForce K z‖ ≤ ‖K z‖ := by
  rw [localForce, norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitCutoff_bounds z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (unitCutoff_bounds z).2

private theorem local_zero {d : ℕ} (K : Space d → Space d) {z : Space d} (hz : 2 ≤ ‖z‖) :
    localForce K z = 0 := by simp [localForce,unitCutoff,max_eq_left (sub_nonpos.mpr hz)]

private theorem outer_zero {d : ℕ} (K : Space d → Space d) {z : Space d} (hz : ‖z‖ ≤ 1) :
    outerForce K z = 0 := by
  have h : unitCutoff z = 1 := min_eq_left ((by linarith : 1 ≤ 2-‖z‖).trans (le_max_right ..))
  simp [outerForce,h]

private theorem scale_bounds {n : ℕ} {K : Space (n+1) → Space (n+1)} {C : ℝ}
    (hs : ∀ z, 0 < ‖z‖ → ‖K z‖*‖z‖^n ≤ C)
    (hd : ∀ y z, 0 < ‖y‖ → 0 < ‖z‖ → ‖K y-K z‖*(min ‖y‖ ‖z‖)^(n+1) ≤ C*‖y-z‖)
    (y z : Space (n+1)) {r : ℝ} (hr : 0 < r) (hy : r ≤ ‖y‖) (hz : r ≤ ‖z‖) :
    ‖K z‖ ≤ C/r^n ∧ ‖K y-K z‖ ≤ C*‖y-z‖/r^(n+1) := by
  constructor
  · apply (le_div_iff₀ (pow_pos hr n)).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz _) (norm_nonneg _)).trans (hs _ (hr.trans_le hz))
  · apply (le_div_iff₀ (pow_pos hr (n+1))).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_min hy hz) _) (norm_nonneg _)).trans
      (hd _ _ (hr.trans_le hy) (hr.trans_le hz))

private theorem outer_increment {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K) :
    ∃ B ≥ (0:ℝ), ∀ y z : Space (n+1), ‖y-z‖ ≤ 1/4 → ‖outerForce K y-outerForce K z‖ ≤ B*‖y-z‖ := by
  obtain ⟨C,hC,hs,hd⟩ := hK
  refine ⟨C/(1/4:ℝ)^n+C/(1/4:ℝ)^(n+1), by positivity, ?_⟩
  intro y z h
  by_cases hz : 1/2 ≤ ‖z‖
  · have hy : 1/4 ≤ ‖y‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev z y]
    obtain ⟨h₁,h₂⟩ := scale_bounds hs hd y z (by norm_num : (0:ℝ)<1/4) hy (by linarith)
    have hc : |1-unitCutoff y| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr (unitCutoff_bounds y).2)]; linarith [(unitCutoff_bounds y).1]
    have hl : |(1-unitCutoff y)-(1-unitCutoff z)| ≤ ‖y-z‖ := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact unitCutoff_lip y z
    apply (multiplier_difference (b := 1-unitCutoff z) hc (K y) (K z)).trans
    exact (add_le_add h₂ (mul_le_mul hl h₁ (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  · have hy : ‖y‖ ≤ 1 := by linarith [norm_sub_norm_le y z]
    rw [outer_zero K hy, outer_zero K (by linarith : ‖z‖ ≤ 1), sub_self, norm_zero]
    positivity

private theorem local_integrable {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K) :
    Integrable (localForce K) := by
  obtain ⟨_,_,hball⟩ := hK.ball_mass
  have hmi := ((integrable_indicator_iff measurableSet_ball).2 ((hball 3 (by norm_num)).1)).norm
  have hc : Measurable (unitCutoff (d := n+1)) := by unfold unitCutoff; fun_prop
  apply hmi.mono' (f := localForce K) (hc.smul hK.measurable).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ ball 0 3
  · simpa only [Set.indicator_of_mem hz] using local_size K z
  · rw [mem_ball_zero_iff, not_lt] at hz
    rw [local_zero K (by linarith : 2 ≤ ‖z‖), norm_zero]; positivity

private theorem local_annulus {n : ℕ} {K : Space (n+1) → Space (n+1)} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ z, 0 < ‖z‖ → ‖K z‖*‖z‖^n ≤ C)
    (hd : ∀ y z, 0 < ‖y‖ → 0 < ‖z‖ → ‖K y-K z‖*(min ‖y‖ ‖z‖)^(n+1) ≤ C*‖y-z‖)
    (h z : Space (n+1)) (hsmall : ‖h‖ ≤ 1/4) (hfar : 2*‖h‖ < ‖z‖) :
    ‖localForce K (z+h)-localForce K z‖*sqrt ‖z‖ ≤
      (C*((2:ℝ)^(n+1)+4)*‖h‖) *
        (ball 0 4).indicator (fun z : Space (n+1) => ‖z‖^(-((n:ℝ)+1/2))) z := by
  have hr : 0 < ‖z‖ := by linarith [norm_nonneg h]
  have hnorm := norm_sub_norm_le z (z+h)
  simp only [sub_add_cancel_left, norm_neg] at hnorm
  by_cases hz : z ∈ ball 0 4
  · rw [indicator_of_mem hz]
    rw [mem_ball_zero_iff] at hz
    have hhalf : 0 < ‖z‖/2 := by positivity
    obtain ⟨_,h₂⟩ := scale_bounds hs hd (z+h) z hhalf (by linarith) (by linarith)
    have h₁ := (le_div_iff₀ (pow_pos hr n)).2 (hs z hr)
    have hcut := unitCutoff_lip (z+h) z
    simp only [add_sub_cancel_left] at h₂ hcut
    have hdiff := (multiplier_difference (b := unitCutoff z)
      (by rw [abs_of_nonneg (unitCutoff_bounds (z+h)).1]; exact (unitCutoff_bounds (z+h)).2)
      (K (z+h)) (K z)).trans (add_le_add h₂ (mul_le_mul hcut h₁ (norm_nonneg _) (norm_nonneg _)))
    have hid : ‖z‖^(-((n:ℝ)+1/2)) = sqrt ‖z‖/‖z‖^(n+1) := by
      rw [sqrt_eq_rpow, ← Real.rpow_natCast ‖z‖ (n+1), ← Real.rpow_sub hr]
      congr 1; push_cast; ring
    rw [hid]
    calc
      _ ≤ (C*‖h‖/(‖z‖/2)^(n+1) + ‖h‖*(C/‖z‖^n))*sqrt ‖z‖ :=
        mul_le_mul_of_nonneg_right hdiff (sqrt_nonneg _)
      _ = (C*((2:ℝ)^(n+1)+‖z‖)*‖h‖)*(sqrt ‖z‖/‖z‖^(n+1)) := by
        rw [div_pow]; field_simp; ring
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hz, mul_zero]
    rw [mem_ball_zero_iff, not_lt] at hz
    rw [local_zero K (by linarith : 2 ≤ ‖z+h‖), local_zero K (by linarith : 2 ≤ ‖z‖)]
    simp

private theorem local_weighted_increment {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) :
    ∃ B ≥ (0:ℝ), ∀ h : Space (n+1), 0 < ‖h‖ → ‖h‖ ≤ 1/4 →
      let f := fun z => ‖localForce K (z+h)-localForce K z‖ * sqrt ‖z‖
      Integrable f ∧ (∫ z, f z) ≤ B*‖h‖ := by
  obtain ⟨A,hA,hball⟩ := hK.ball_mass
  have hmK := hK.measurable
  obtain ⟨C,hC,hs,hd⟩ := hK
  let W := (ball 0 4).indicator (fun z : Space (n+1) => ‖z‖^(-((n:ℝ)+1/2)))
  have hW : Integrable W := (integrable_indicator_iff measurableSet_ball).2
    (integrable_inversePower (by linarith) 4)
  have hnW (z : Space (n+1)) : 0 ≤ W z := Set.indicator_nonneg (fun _ _ => by positivity) z
  let L := C*((2:ℝ)^(n+1)+4)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨14*A + L*∫ z, W z, add_nonneg (by positivity) (mul_nonneg hL (integral_nonneg hnW)), ?_⟩
  intro h hh hsmall
  dsimp only
  let g (r : ℝ) := (ball 0 r).indicator (fun z => ‖K z‖)
  have hgi (r : ℝ) (hr : 0 < r) : Integrable (g r) :=
    (integrable_indicator_iff measurableSet_ball).2 (hball r hr).1.norm
  have hg (r : ℝ) (hr : 0 < r) : (∫ z, g r z) ≤ A*r := by
    simpa only [g, integral_indicator measurableSet_ball] using (hball r hr).2
  let f (z : Space (n+1)) := ‖localForce K (z+h)-localForce K z‖ * sqrt ‖z‖
  let major (z : Space (n+1)) := 2*(g (4*‖h‖) (z+h)+g (3*‖h‖) z)+(L*‖h‖)*W z
  have hnear (z : Space (n+1)) : 0 ≤ 2*(g (4*‖h‖) (z+h)+g (3*‖h‖) z) := by
    have hn (r : ℝ) (y : Space (n+1)) : 0 ≤ g r y := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    positivity [hn (4*‖h‖) (z+h), hn (3*‖h‖) z]
  have hle (z : Space (n+1)) : f z ≤ major z := by
    by_cases hz : 2*‖h‖ < ‖z‖
    · exact (local_annulus hC.le hs hd h z hsmall hz).trans (le_add_of_nonneg_left (hnear z))
    have hz' : z ∈ ball 0 (3*‖h‖) := mem_ball_zero_iff.mpr (by linarith)
    have hz'' : z+h ∈ ball 0 (4*‖h‖) := mem_ball_zero_iff.mpr (by linarith [norm_add_le z h])
    have hw : sqrt ‖z‖ ≤ 2 := by nlinarith [sq_sqrt (norm_nonneg z), sqrt_nonneg ‖z‖]
    have hsum := (norm_sub_le (localForce K (z+h)) (localForce K z)).trans
      (add_le_add (local_size K _) (local_size K _))
    dsimp only [major,g]
    rw [indicator_of_mem hz', indicator_of_mem hz'']
    exact (mul_le_mul hsum hw (sqrt_nonneg _) (by positivity)).trans (by
      linarith [mul_nonneg (mul_nonneg hL hh.le) (hnW z)])
  have h₁ := (hgi (4*‖h‖) (by positivity)).comp_add_right h
  have h₂ := hgi (3*‖h‖) (by positivity)
  have hmaj : Integrable major := ((h₁.add h₂).const_mul 2).add (hW.const_mul _)
  have hc : Measurable (unitCutoff (d := n+1)) := by unfold unitCutoff; fun_prop
  have hm : Measurable (localForce K) := hc.smul hmK
  have hfi : Integrable f := hmaj.mono' (f := f)
    (((hm.comp (measurable_id.add_const h)).sub hm).norm.mul measurable_norm.sqrt).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f z by dsimp [f]; positivity)] using hle z)
  refine ⟨hfi,(integral_mono hfi hmaj hle).trans ?_⟩
  dsimp only [major]
  have hi₁ : Integrable (fun z => 2*(g (4*‖h‖) (z+h)+g (3*‖h‖) z)) := (h₁.add h₂).const_mul 2
  rw [integral_add hi₁ (hW.const_mul (L*‖h‖)), integral_const_mul,
    integral_const_mul, integral_add h₁ h₂, integral_add_right_eq_self (g (4*‖h‖))]
  linarith [hg (4*‖h‖) (by positivity), hg (3*‖h‖) (by positivity)]

private theorem centered_local_bound {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hKi : Integrable (localForce K)) {u f : Space (n+1) → ℝ} {M L : ℝ}
    (hu : BoundedDensity u M) (huf : u =ᵐ[volume] f) (hL : 0 ≤ L)
    (hf : ∀ a b, ‖f a-f b‖ ≤ L*sqrt ‖a-b‖) (x x' : Space (n+1)) {B : ℝ}
    (hweight : let g := fun z => ‖localForce K (z+(x-x'))-localForce K z‖ * sqrt ‖z‖
      Integrable g ∧ (∫ z, g z) ≤ B*‖x-x'‖) :
    let D := fun y => localForce K (x-y)-localForce K (x'-y)
    Integrable (fun y => u y • D y) ∧ ‖∫ y, u y • D y‖ ≤ L*(B*‖x-x'‖) := by
  let D (y : Space (n+1)) := localForce K (x-y)-localForce K (x'-y)
  let g (z : Space (n+1)) := ‖localForce K (z+(x-x'))-localForce K z‖ * sqrt ‖z‖
  have hD : Integrable D := (hKi.comp_sub_left x).sub (hKi.comp_sub_left x')
  have huD : Integrable (fun y => u y • D y) := hD.bdd_smul M hu.measurable.aestronglyMeasurable
    (hu.bound.mono fun y hy => by rwa [Real.norm_eq_abs,abs_of_nonneg (hu.nonneg _)])
  have hzero : ∫ y, D y = 0 := by
    dsimp only [D]
    rw [integral_sub (hKi.comp_sub_left x) (hKi.comp_sub_left x'), integral_sub_left_eq_self,
      integral_sub_left_eq_self, sub_self]
  have heq : (∫ y, u y • D y) = ∫ y, (u y-f x') • D y := by
    have hc : Integrable (fun y => f x' • D y) := hD.smul (f x')
    simp only [sub_smul, integral_sub huD hc, integral_smul,hzero,smul_zero,sub_zero]
  refine ⟨huD,?_⟩
  change ‖∫ y, u y • D y‖ ≤ _
  rw [heq]
  calc
    _ ≤ ∫ y, L * g (x'-y) := by
      apply norm_integral_le_of_norm_le ((hweight.1.comp_sub_left x').const_mul L)
      filter_upwards [huf] with y hy
      rw [norm_smul,hy]
      have h := mul_le_mul_of_nonneg_right (hf y x') (norm_nonneg (D y))
      rw [norm_sub_rev y x'] at h
      convert! h using 1
      dsimp only [g,D]
      rw [show x'-y+(x-x') = x-y by abel]
      ring
    _ ≤ _ := by
      rw [integral_const_mul, integral_sub_left_eq_self g volume x']
      exact mul_le_mul_of_nonneg_left hweight.2 hL

theorem CriticalBounds.drift_slope {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ {u : Space (n+1) → ℝ}, BoundedDensity u M →
      ∀ {f : Space (n+1) → ℝ} {L : ℝ}, u =ᵐ[volume] f → 0 ≤ L →
      (∀ a b, ‖f a-f b‖ ≤ L*sqrt ‖a-b‖) →
      ∀ (χ : Mollifier (n+1)) (η : ℝ) (x x' : Space (n+1)),
      ‖densityForce (χ.force K η) u x-densityForce (χ.force K η) u x'‖ ≤ C*(1+L)*‖x-x'‖ := by
  obtain ⟨A,hA,hraw⟩ := hK.raw_drift hM
  obtain ⟨B,hB,hinc⟩ := local_weighted_increment hK
  obtain ⟨E,hE,hout⟩ := outer_increment hK
  let C := 8*A+B+E
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u hu f L huf hL hf χ η x x'
  obtain ⟨ha,_⟩ := hraw hu
  have hb (a : Space (n+1)) : ‖densityForce K u a‖ ≤ A := by
    have h := norm_integral_le_integral_norm (μ := volume) (fun y => u y • K (a-y))
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg _)] at h
    exact h.trans (ha a).2
  have hm := measurable_densityForce hu.measurable hK.measurable
  have hcomm := χ.force_commutes hK.measurable hu ha η
  rw [(hcomm x).2,(hcomm x').2]
  apply χ.force_modulus hm hb η (m := fun r => C*(1+L)*r) _ x x'
  intro a b
  by_cases hab : a = b
  · simp [hab]
  by_cases h : ‖a-b‖ ≤ 1/4
  · let D (y : Space (n+1)) := localForce K (a-y)-localForce K (b-y)
    let F (y : Space (n+1)) := outerForce K (a-y)-outerForce K (b-y)
    obtain ⟨hi,hlocal⟩ := centered_local_bound (local_integrable hK) hu huf hL hf a b
      (hinc (a-b) (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) h)
    have ho (y : Space (n+1)) : ‖F y‖ ≤ E*‖a-b‖ := by
      simpa only [F,sub_sub_sub_cancel_right] using
        hout (a-y) (b-y) (by rwa [sub_sub_sub_cancel_right])
    have hle (y : Space (n+1)) : ‖u y • F y‖ ≤ u y*(E*‖a-b‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu.nonneg _)]
      exact mul_le_mul_of_nonneg_left (ho y) (hu.nonneg y)
    have hc : Measurable (unitCutoff (d := n+1)) := by unfold unitCutoff; fun_prop
    have hmF : Measurable (outerForce K) := (measurable_const.sub hc).smul hK.measurable
    have hfi : Integrable (fun y => u y • F y) := (hu.integrable.mul_const (E*‖a-b‖)).mono'
      (hu.measurable.smul ((hmF.comp (measurable_const.sub measurable_id)).sub
        (hmF.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable (ae_of_all _ hle)
    have houter := norm_integral_le_of_norm_le (hu.integrable.mul_const _) (ae_of_all _ hle)
    rw [integral_mul_const,hu.mass,one_mul] at houter
    have he (y : Space (n+1)) : u y • K (a-y)-u y • K (b-y) = u y • D y + u y • F y := by
      rw [← smul_add, ← smul_sub]
      congr 1
      dsimp only [D,F,localForce,outerForce]
      simp only [sub_smul,one_smul]; abel
    rw [densityForce,densityForce,← integral_sub (ha a).1 (ha b).1]
    simp_rw [he]
    rw [integral_add hi hfi]
    apply (norm_add_le _ _).trans ((add_le_add hlocal houter).trans ?_)
    calc
      _ = (L*B+E)*‖a-b‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [C]; nlinarith [mul_nonneg hA hL,mul_nonneg hE hL]
  · have hbig : 2*A ≤ 8*A*‖a-b‖ := by nlinarith [mul_nonneg hA (sub_nonneg.mpr (le_of_not_ge h))]
    apply (norm_sub_le _ _).trans ((add_le_add (hb a) (hb b)).trans ?_)
    calc
      A+A ≤ 8*A*‖a-b‖ := by linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith [show 8*A ≤ C by dsimp [C]; linarith, mul_nonneg hC hL]

theorem SequenceData.integrable_drift_slope {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    {ρ ν β σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ C ≥ (0:ℝ), let l := fun t : ℝ => C*(1+t^(-(1/4:ℝ)))
      IntegrableOn l (Ioc 0 T) ∧ (∀ t ∈ Ioc 0 T, 0 ≤ l t) ∧ ∀ k t, t ∈ Ioc 0 T →
        letI := S.measurableSpace k
        let b := meanForce (S.χ.force K ((S.N k:ℝ)^(-β))) (S.system k).density t
        ∀ x x', ‖b x-b x'‖ ≤ l t * ‖x-x'‖ := by
  obtain ⟨M,hM,hu⟩ := S.bounded_marginals
  obtain ⟨L,hL,hrep⟩ := S.density_holder hK hσ
  obtain ⟨B,hB,hgain⟩ := hK.drift_slope hM
  let C := B*(1+L+L*T^(1/4:ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_,fun t ht => mul_nonneg hC (add_nonneg zero_le_one (rpow_nonneg ht.1.le _)),?_⟩
  · have hi : IntervalIntegrable (fun t : ℝ => t^(-(1/4:ℝ))) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact ((integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hi)).const_mul C
  · intro k t ht
    let _ := S.measurableSpace k
    dsimp only
    intro x x'
    obtain ⟨f,huf,hf⟩ := hrep k t ht
    have ht₁ := rpow_le_rpow ht.1.le ht.2 (by norm_num : (0:ℝ) ≤ 1/4)
    have hn : 0 ≤ t^(-(1/4:ℝ)) := rpow_nonneg ht.1.le _
    have hbound := hgain (hu k t ⟨ht.1.le,ht.2⟩) huf
      (mul_nonneg hL (add_nonneg hn (rpow_nonneg ht.1.le _))) hf S.χ ((S.N k:ℝ)^(-β)) x x'
    apply hbound.trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
    dsimp only [C]
    calc
      _ ≤ B*(1+L*(t^(-(1/4:ℝ))+T^(1/4:ℝ))) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hB
        nlinarith [mul_nonneg (mul_nonneg hL (rpow_nonneg hT.le (1/4:ℝ))) hn]

end RBMProof
