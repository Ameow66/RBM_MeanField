module

public import RBMProof.NearForceMass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace RBMProof

/-- A normalized smooth bump in the unit ball realizes the mollifier assumptions. -/
theorem Mollifier.nonempty (d : ℕ) : Nonempty (Mollifier d) := by
  let bump : ContDiffBump (0 : Space d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨{ weight := bump.normed volume
            smooth := bump.contDiff_normed
            nonneg := bump.nonneg_normed
            outside_ball := ?_
            mass := bump.integral_normed }⟩
  intro z hz
  have hzero : bump z = 0 := bump.zero_of_le_dist (by simpa [bump] using hz.le)
  simp [ContDiffBump.normed_def, hzero]

private theorem weight_bounds {d : ℕ} (χ : Mollifier d) :
    ∃ B > (0:ℝ), (∀ z, ‖χ.weight z‖ ≤ B) ∧
      ∀ x y, ‖χ.weight x-χ.weight y‖ ≤ B*‖x-y‖ := by
  have hs : HasCompactSupport χ.weight := HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1)
    (fun z hz => χ.outside_ball z (by simpa using hz))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous χ.smooth.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs χ.smooth (by simp)
  let B := max M (L:ℝ)+1
  have hm : M ≤ B := (le_max_left ..).trans (by dsimp only [B]; linarith)
  have hl : (L:ℝ) ≤ B := (le_max_right ..).trans (by dsimp only [B]; linarith)
  refine ⟨B,by dsimp only [B]; linarith [le_max_right M (L:ℝ), L.coe_nonneg],fun z => (hM z).trans hm,?_⟩
  exact fun x y => (hL.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem Mollifier.force_physical {d : ℕ} (χ : Mollifier d) (K : Space d → Space d)
    {η : ℝ} (hη : 0 < η) (x : Space d) : χ.force K η x =
      (η^d)⁻¹ • ∫ y, χ.weight (η⁻¹ • (x-y)) • K y := by
  let g (u : Space d) := χ.weight (η⁻¹ • u) • K (x-u)
  calc
    _ = ∫ z, g (η • z) := by simp [Mollifier.force, g, smul_smul, hη.ne']
    _ = (η^d)⁻¹ • ∫ u, g u := by
      rw [Measure.integral_comp_smul_of_nonneg volume g η (hR := hη.le), finrank_euclideanSpace_fin]
    _ = _ := by
      congr 1
      simpa [g] using (integral_sub_left_eq_self g volume x).symm

private theorem force_ball {d : ℕ} (χ : Mollifier d) (K : Space d → Space d)
    {η L : ℝ} (hη : 0 < η) (x : Space d) (hx : ‖x‖ ≤ L*η) :
    χ.force K η x = (η^d)⁻¹ • ∫ y in ball 0 ((L+2)*η), χ.weight (η⁻¹ • (x-y)) • K y := by
  rw [χ.force_physical K hη]
  congr 1
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hy' : (L+2)*η ≤ ‖y‖ := by simpa using hy
  have hfar : 1 < ‖η⁻¹ • (x-y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη), ← div_eq_inv_mul, one_lt_div hη]
    linarith [norm_sub_norm_le y x, norm_sub_rev y x]
  simp [χ.outside_ball _ hfar]

private theorem near_bounds {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ η > 0, ∀ x y : Space (n+1), ‖x‖ ≤ L*η → ‖y‖ ≤ L*η →
      ‖χ.force K η x‖ * η^n ≤ C ∧
      ‖χ.force K η x-χ.force K η y‖ * η^(n+1) ≤ C*‖x-y‖ := by
  obtain ⟨B,hB,hweight,hinc⟩ := weight_bounds χ
  obtain ⟨M,hM,hball⟩ := hK.ball_mass
  refine ⟨B*M*(L+2),by positivity,?_⟩
  intro η hη x y hx hy
  let R := (L+2)*η
  obtain ⟨hint,hmass⟩ := hball R (by dsimp [R]; positivity)
  let q (x z : Space (n+1)) := χ.weight (η⁻¹ • (x-z))
  have hq (a : Space (n+1)) : IntegrableOn (fun z => q a z • K z) (ball 0 R) :=
    hint.bdd_smul B ((χ.smooth.continuous.measurable.comp
      ((measurable_const.sub measurable_id).const_smul η⁻¹)).aestronglyMeasurable)
      (ae_of_all _ fun z => hweight _)
  have hscaled (a : Space (n+1)) (ha : ‖a‖ ≤ L*η) :
      χ.force K η a = (η^(n+1))⁻¹ • ∫ z in ball 0 R, q a z • K z := force_ball χ K hη a ha
  have hsize : ‖∫ z in ball 0 R, q x z • K z‖ ≤ B*(M*R) := calc
    _ ≤ ∫ z in ball 0 R, B*‖K z‖ := norm_integral_le_of_norm_le (hint.norm.const_mul B)
      (ae_of_all _ fun z => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hweight _) (norm_nonneg _))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass hB.le
  have hdiff (z : Space (n+1)) : ‖q x z-q y z‖ ≤ B*η⁻¹*‖x-y‖ := by
    have heq : η⁻¹ • (x-z) - η⁻¹ • (y-z) = η⁻¹ • (x-y) := by rw [← smul_sub]; module
    simpa only [q, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη), mul_assoc]
      using hinc (η⁻¹ • (x-z)) (η⁻¹ • (y-z))
  have hds : ‖∫ z in ball 0 R, q x z • K z - q y z • K z‖ ≤ (B*η⁻¹*‖x-y‖)*(M*R) := calc
    _ ≤ ∫ z in ball 0 R, (B*η⁻¹*‖x-y‖)*‖K z‖ := norm_integral_le_of_norm_le
      (hint.norm.const_mul _) (ae_of_all _ fun z => by
        rw [← sub_smul, norm_smul]; exact mul_le_mul_of_nonneg_right (hdiff z) (norm_nonneg _))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass (by positivity)
  rw [hscaled x hx, hscaled y hy, ← smul_sub, ← integral_sub (hq x) (hq y)]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hη _))]
  constructor
  · calc
      _ ≤ ((η^(n+1))⁻¹*(B*(M*R)))*η^n := by gcongr
      _ = _ := by dsimp [R]; rw [pow_succ]; field_simp
  · calc
      _ ≤ ((η^(n+1))⁻¹*((B*η⁻¹*‖x-y‖)*(M*R)))*η^(n+1) := by gcongr
      _ = _ := by dsimp [R]; field_simp

private theorem weighted_bound {d : ℕ} (χ : Mollifier d) {f : Space d → Space d}
    (hm : Measurable f) {M : ℝ} (hb : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ M) :
    Integrable (fun w => χ.weight w • f w) ∧ ‖∫ w, χ.weight w • f w‖ ≤ M := by
  have h (w : Space d) : ‖χ.weight w • f w‖ ≤ χ.weight w*M := by
    by_cases hw : ‖w‖ ≤ 1
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb w hw) (χ.nonneg _)
    · simp [χ.outside_ball w (lt_of_not_ge hw)]
  have hi := χ.integrable_weight.mul_const M
  refine ⟨hi.mono' (χ.smooth.continuous.measurable.smul hm).aestronglyMeasurable (ae_of_all _ h),?_⟩
  simpa [integral_mul_const, χ.mass] using norm_integral_le_of_norm_le hi (ae_of_all _ h)

private theorem far_bounds {n : ℕ} {K : Space (n+1) → Space (n+1)} (hK : CriticalBounds n K)
    (χ : Mollifier (n+1)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0:ℝ), ∀ η > 0, ∀ z x y : Space (n+1), 2*(c+1)*η ≤ ‖z‖ →
      ‖x-z‖ ≤ c*η → ‖y-z‖ ≤ c*η →
      ‖χ.force K η x‖ * (‖z‖/2)^n ≤ C ∧
      ‖χ.force K η x-χ.force K η y‖ * (‖z‖/2)^(n+1) ≤ C*‖x-y‖ := by
  have hmK := hK.measurable
  obtain ⟨C,hC,hs,hd⟩ := hK
  refine ⟨C,hC.le,?_⟩
  intro η hη z x y hz hx hy
  have hr : 0 < ‖z‖/2 := by linarith [mul_pos (by linarith : 0 < 2*(c+1)) hη]
  have hsep {a : Space (n+1)} (ha : ‖a-z‖ ≤ c*η) {w : Space (n+1)} (hw : ‖w‖ ≤ 1) :
      ‖z‖/2 ≤ ‖a-η • w‖ := by
    have hw' : ‖η • w‖ ≤ η := by
      simpa [norm_smul, abs_of_pos hη] using mul_le_mul_of_nonneg_left hw hη.le
    have ht := norm_sub_norm_le a (η • w)
    linarith [norm_sub_norm_le z a, norm_sub_rev z a]
  let r := ‖z‖/2
  let f (a w : Space (n+1)) := K (a-η • w)
  have hm (a : Space (n+1)) : Measurable (f a) :=
    hmK.comp (measurable_const.sub (measurable_id.const_smul η))
  have hsize {a : Space (n+1)} (ha : ‖a-z‖ ≤ c*η) (w : Space (n+1)) (hw : ‖w‖ ≤ 1) :
      ‖f a w‖ ≤ C/r^n := by
    apply (le_div_iff₀ (pow_pos hr _)).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hsep ha hw) _) (norm_nonneg _)).trans
      (hs _ (hr.trans_le (hsep ha hw)))
  have hsx := weighted_bound χ (hm x) (hsize hx)
  have hsy := weighted_bound χ (hm y) (hsize hy)
  have hdiff (w : Space (n+1)) (hw : ‖w‖ ≤ 1) : ‖f x w-f y w‖ ≤ C*‖x-y‖/r^(n+1) := by
    apply (le_div_iff₀ (pow_pos hr _)).2
    have h := hd (x-η • w) (y-η • w) (hr.trans_le (hsep hx hw)) (hr.trans_le (hsep hy hw))
    simp only [sub_sub_sub_cancel_right] at h
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_min (hsep hx hw) (hsep hy hw)) _)
      (norm_nonneg _)).trans h
  have hD := (weighted_bound χ ((hm x).sub (hm y)) hdiff).2
  refine ⟨(le_div_iff₀ (pow_pos hr _)).1 hsx.2,?_⟩
  unfold Mollifier.force
  rw [← integral_sub hsx.1 hsy.1]
  simp_rw [← smul_sub]
  exact (le_div_iff₀ (pow_pos hr _)).1 hD

theorem CriticalBounds.mollified_envelopes {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0:ℝ), ∀ η > 0, ∀ z x y : Space (n+1), ‖x-z‖ ≤ c*η → ‖y-z‖ ≤ c*η →
      ‖χ.force K η x‖ * (η+‖z‖)^n ≤ C ∧
      ‖χ.force K η x-χ.force K η y‖ * (η+‖z‖)^(n+1) ≤ C*‖x-y‖ := by
  obtain ⟨A,hA,hnear⟩ := near_bounds hK χ (show 0 ≤ 3*c+2 by positivity)
  obtain ⟨B,hB,hfar⟩ := far_bounds hK χ hc
  let L := 2*c+3
  let C := max (A*(L^n+L^(n+1))) (B*((4:ℝ)^n+4^(n+1)))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have combine {u r s l D C₀ : ℝ} {a : ℕ} (hu : 0 ≤ u) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (hl : 0 ≤ l) (h : r ≤ l*s) (h₁ : u*s^a ≤ D) (h₂ : D*l^a ≤ C₀) : u*r^a ≤ C₀ := calc
    _ ≤ u*(l*s)^a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) hu
    _ = (u*s^a)*l^a := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hl _)).trans h₂
  have hCB₁ : B*4^n ≤ C := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB).trans (le_max_right ..)
  have hCB₂ : B*4^(n+1) ≤ C := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hB).trans (le_max_right ..)
  have hCA₁ : A*L^n ≤ C := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA).trans (le_max_left ..)
  have hCA₂ : A*L^(n+1) ≤ C := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hA).trans (le_max_left ..)
  refine ⟨C,(by positivity : 0 ≤ B*4^n).trans hCB₁,?_⟩
  intro η hη z x y hx hy
  have hrel {D l : ℝ} (hh : D*l^(n+1) ≤ C) :
      (D*‖x-y‖)*l^(n+1) ≤ C*‖x-y‖ := by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  by_cases hz : 2*(c+1)*η ≤ ‖z‖
  · obtain ⟨hs,hd⟩ := hfar η hη z x y hz hx hy
    have hcomp : η+‖z‖ ≤ 4*(‖z‖/2) := by nlinarith [mul_nonneg hc hη.le]
    exact ⟨combine (norm_nonneg _) (by positivity) (by positivity) (by norm_num) hcomp hs hCB₁,
      combine (norm_nonneg _) (by positivity) (by positivity) (by norm_num) hcomp hd (hrel hCB₂)⟩
  · have hsmall {a : Space (n+1)} (ha : ‖a-z‖ ≤ c*η) : ‖a‖ ≤ (3*c+2)*η := by
      linarith [norm_sub_norm_le a z, lt_of_not_ge hz]
    obtain ⟨hs,hd⟩ := hnear η hη x y (hsmall hx) (hsmall hy)
    have hcomp : η+‖z‖ ≤ L*η := by dsimp only [L]; linarith [lt_of_not_ge hz]
    exact ⟨combine (norm_nonneg _) (by positivity) hη.le hL hcomp hs hCA₁,
      combine (norm_nonneg _) (by positivity) hη.le hL hcomp hd (hrel hCA₂)⟩

theorem CriticalBounds.fixed_scale {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) {η : ℝ} (hη : 0 < η) :
    ∃ B ≥ (0:ℝ), ∃ L ≥ (0:ℝ), (∀ x, ‖χ.force K η x‖ ≤ B) ∧
      ∀ x y, ‖χ.force K η x-χ.force K η y‖ ≤ L*‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := hK.mollified_envelopes χ (c := 1) zero_le_one
  let B := C/η^n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs (x : Space (n+1)) : ‖χ.force K η x‖ ≤ B := by
    have hh := (h η hη x x x (by simp [hη.le]) (by simp [hη.le])).1
    exact (le_div_iff₀ (pow_pos hη _)).2 ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη.le (le_add_of_nonneg_right (norm_nonneg x)) n) (norm_nonneg _)).trans hh)
  let L := max (C/η^(n+1)) (2*B/η)
  refine ⟨B,hB,L,(div_nonneg hC (pow_nonneg hη.le _)).trans (le_max_left ..),hs,?_⟩
  intro x y
  by_cases hh : ‖x-y‖ ≤ η
  · have hd := (h η hη y x y (by simpa using hh) (by simp [hη.le])).2
    have hh' := (le_div_iff₀ (pow_pos hη (n+1))).2 ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη.le (le_add_of_nonneg_right (norm_nonneg y)) (n+1)) (norm_nonneg _)).trans hd)
    rw [mul_div_right_comm] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · calc
      _ ≤ ‖χ.force K η x‖+‖χ.force K η y‖ := norm_sub_le _ _
      _ ≤ 2*B := by linarith [hs x,hs y]
      _ = (2*B/η)*η := (div_mul_cancel₀ _ hη.ne').symm
      _ ≤ L*‖x-y‖ := mul_le_mul (le_max_right ..) (le_of_not_ge hh) hη.le (by dsimp [L]; positivity)

end RBMProof
