module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RBMProof

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

def picardIterate (s : ℝ) (W : ℝ → Z → E) (b : ℝ → Z → E → E) : ℕ → ℝ → Z → E
  | 0 => W
  | n+1 => fun t z => W t z + ∫ u in Ioc s t, b u z (picardIterate s W b n u z)

omit [CompleteSpace E] in
theorem measurable_picard (s : ℝ) {W : ℝ → Z → E} {b : ℝ → Z → E → E}
    (hW : Measurable (Function.uncurry W)) (hb : Measurable (fun q : (ℝ × Z) × E => b q.1.1 q.1.2 q.2))
    (n : ℕ) : Measurable (Function.uncurry (picardIterate s W b n)) := by
  induction n with
  | zero => exact hW
  | succ n ih =>
    let f (q : (ℝ × Z) × ℝ) := if s < q.2 ∧ q.2 ≤ q.1.1 then
      b q.2 q.1.2 (picardIterate s W b n q.2 q.1.2) else 0
    have hswitch : MeasurableSet {q : (ℝ × Z) × ℝ | s < q.2 ∧ q.2 ≤ q.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have hq : Measurable (fun q : (ℝ × Z) × ℝ => (q.2,q.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hf : Measurable f := (hb.comp (hq.prodMk (ih.comp hq))).ite hswitch measurable_const
    have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    apply hW.add
    convert hi using 1
    funext q
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp [Set.indicator, f, Set.mem_Ioc]

private theorem weighted_time_integral {s t L : ℝ} (hst : s ≤ t) (hL : 0 ≤ L) :
    L * ∫ v in Ioc s t, Real.exp ((2*L+1)*(v-s)) ≤ Real.exp ((2*L+1)*(t-s))/2 := by
  have hc : 0 < 2*L+1 := by linarith
  rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_comp_sub_right
    (fun v => Real.exp ((2*L+1)*v)), intervalIntegral.integral_comp_mul_left Real.exp hc.ne',
    sub_self, mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  have hr : L/(2*L+1) ≤ 1/2 := by apply (div_le_iff₀ hc).2; linarith
  calc
    _ = L/(2*L+1)*(Real.exp ((2*L+1)*(t-s))-1) := by ring
    _ ≤ L/(2*L+1)*Real.exp ((2*L+1)*(t-s)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hr (Real.exp_pos ((2*L+1)*(t-s))).le]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem drift_on_interval {s t : ℝ} {Y : ℝ → E} {b : ℝ → E → E}
    (hY : Measurable Y) (hm : Measurable (Function.uncurry b)) {B : ℝ} (hb : ∀ u x, ‖b u x‖ ≤ B) :
    IntegrableOn (fun u => b u (Y u)) (Ioc s t) :=
  (integrableOn_const measure_Ioc_lt_top.ne).mono' (hm.comp (measurable_id.prodMk hY)).aestronglyMeasurable
    (ae_of_all _ fun u => hb u (Y u))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem step_difference {s t L A : ℝ} (hst : s ≤ t) (hL : 0 ≤ L) (hA : 0 ≤ A)
    {Y Y' : ℝ → E} {b : ℝ → E → E}
    (hY : IntegrableOn (fun u => b u (Y u)) (Ioc s t))
    (hY' : IntegrableOn (fun u => b u (Y' u)) (Ioc s t))
    (hlip : ∀ u ∈ Ioc s t, ∀ x y, ‖b u x-b u y‖ ≤ L*‖x-y‖)
    (hd : ∀ u ∈ Ioc s t, ‖Y u-Y' u‖ ≤ A*Real.exp ((2*L+1)*(u-s))) :
    ‖(∫ u in Ioc s t, b u (Y u))-(∫ u in Ioc s t, b u (Y' u))‖ ≤
      (A/2)*Real.exp ((2*L+1)*(t-s)) := by
  rw [← integral_sub hY hY']
  have hc : Continuous (fun u : ℝ => Real.exp ((2*L+1)*(u-s))) := by fun_prop
  calc
    _ ≤ ∫ u in Ioc s t, (A*L)*Real.exp ((2*L+1)*(u-s)) := by
      apply norm_integral_le_of_norm_le ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
      calc
        _ ≤ L*(A*Real.exp ((2*L+1)*(u-s))) :=
          (hlip u hu _ _).trans (mul_le_mul_of_nonneg_left (hd u hu) hL)
        _ = _ := by ring
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      have h := mul_le_mul_of_nonneg_left (weighted_time_integral hst hL) hA
      linarith

omit [CompleteSpace E] in
private theorem picard_increment {s T : ℝ} (hsT : s ≤ T) {W : ℝ → Z → E} {b : ℝ → Z → E → E}
    (hW : Measurable (Function.uncurry W)) (hm : Measurable (fun q : (ℝ × Z) × E => b q.1.1 q.1.2 q.2))
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ t z x, ‖b t z x‖ ≤ B) (hlip : ∀ t z x y, ‖b t z x-b t z y‖ ≤ L*‖x-y‖)
    (z : Z) (n : ℕ) : ∀ t ∈ Icc s T,
    ‖picardIterate s W b (n+1) t z-picardIterate s W b n t z‖ ≤
      ((B*(T-s))*(1/2:ℝ)^n)*Real.exp ((2*L+1)*(t-s)) := by
  have hb' : Measurable (Function.uncurry (fun u x => b u z x)) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hint (n : ℕ) (t : ℝ) :=
    drift_on_interval (s := s) (t := t) ((measurable_picard s hW hm n).comp (measurable_id.prodMk
      (measurable_const (a := z)))) hb' (fun u x => hb u z x)
  induction n with
  | zero =>
    intro t ht
    simp only [picardIterate,pow_zero,mul_one,add_sub_cancel_left]
    have h := norm_integral_le_of_norm_le_const (f := fun u => b u z (W u z))
      (μ := volume.restrict (Ioc s t)) (ae_of_all _ fun u => hb u z (W u z))
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht.1] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) hB).trans
      (le_mul_of_one_le_right (mul_nonneg hB (sub_nonneg.mpr hsT))
        (Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)))))
  | succ n ih =>
    intro t ht
    simp only [picardIterate,add_sub_add_left_eq_sub]
    have h := step_difference ht.1 hL
      (mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hsT)) (by positivity : 0 ≤ (1/2:ℝ)^n))
      (hint (n+1) t) (hint n t) (fun u _ x y => hlip u z x y)
      (fun u hu => ih u ⟨hu.1.le,hu.2.trans ht.2⟩)
    convert h using 1 <;> first | rfl | ring

structure FixedDrift (b : ℝ → Z → E → E) (B L : ℝ) : Prop where
  measurable : Measurable (fun q : (ℝ × Z) × E => b q.1.1 q.1.2 q.2)
  size_nonneg : 0 ≤ B
  slope_nonneg : 0 ≤ L
  size : ∀ t z x, ‖b t z x‖ ≤ B
  slope : ∀ t z x y, ‖b t z x-b t z y‖ ≤ L*‖x-y‖

def additiveSolution (s : ℝ) (W : ℝ → Z → E) (b : ℝ → Z → E → E) (t : ℝ) (z : Z) :=
  limUnder atTop (fun n => picardIterate s W b n t z)

theorem FixedDrift.picard_tendsto {W : ℝ → Z → E} {b : ℝ → Z → E → E} {B L : ℝ}
    (hb : FixedDrift b B L) (hW : Measurable (Function.uncurry W)) (s t : ℝ) (z : Z) :
    Tendsto (fun n => picardIterate s W b n t z) atTop (𝓝 (additiveSolution s W b t z)) := by
  apply CauchySeq.tendsto_limUnder
  by_cases hst : s ≤ t
  · apply cauchySeq_of_le_geometric (1/2:ℝ) (B*(t-s)*Real.exp ((2*L+1)*(t-s))) (by norm_num)
    intro n
    rw [dist_comm,dist_eq_norm,mul_right_comm (B*(t-s))]
    exact picard_increment hst hW hb.measurable hb.size_nonneg hb.slope_nonneg hb.size hb.slope z n t ⟨hst,le_rfl⟩
  · have hh (n : ℕ) : picardIterate s W b n t z = W t z := by
      cases n <;> simp [picardIterate,Ioc_eq_empty (not_lt.mpr (le_of_not_ge hst))]
    simp_rw [hh]
    exact cauchySeq_const _

theorem FixedDrift.measurable_solution {W : ℝ → Z → E} {b : ℝ → Z → E → E} {B L : ℝ}
    (hb : FixedDrift b B L) (hW : Measurable (Function.uncurry W)) (s : ℝ) :
    Measurable (Function.uncurry (additiveSolution s W b)) :=
  measurable_of_tendsto_metrizable (fun n => measurable_picard s hW hb.measurable n)
    (tendsto_pi_nhds.2 (fun q => hb.picard_tendsto hW s q.1 q.2))

theorem FixedDrift.solution_equation {W : ℝ → Z → E} {b : ℝ → Z → E → E} {B L : ℝ}
    (hb : FixedDrift b B L) (hW : Measurable (Function.uncurry W)) (s t : ℝ) (z : Z) :
    additiveSolution s W b t z = W t z + ∫ u in Ioc s t, b u z (additiveSolution s W b u z) := by
  have hlip (u : ℝ) : LipschitzWith ⟨L,hb.slope_nonneg⟩ (b u z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]; exact hb.slope u z x y
  have hseq := (hb.picard_tendsto hW s t z).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hseq
  change Tendsto (fun n => W t z+∫ u in Ioc s t, b u z (picardIterate s W b n u z)) _ _
  apply tendsto_const_nhds.add
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro n
    have hY := (measurable_picard s hW hb.measurable n).comp (measurable_id.prodMk (measurable_const (a := z)))
    exact (hb.measurable.comp ((measurable_id.prodMk measurable_const).prodMk hY)).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun u => hb.size u z _
  · exact ae_of_all _ fun u => (hlip u).continuous.continuousAt.tendsto.comp (hb.picard_tendsto hW s u z)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z] in
theorem additiveSolution_causal {Z' : Type*} {s t : ℝ} {W : ℝ → Z → E} {W' : ℝ → Z' → E}
    {b : ℝ → Z → E → E} {b' : ℝ → Z' → E → E} {z : Z} {z' : Z'}
    (hW : ∀ v ∈ Icc s t, W v z = W' v z') (hb : ∀ v ∈ Ioc s t, ∀ x, b v z x = b' v z' x) :
    ∀ v ∈ Icc s t, additiveSolution s W b v z = additiveSolution s W' b' v z' := by
  have hi (n : ℕ) : ∀ v ∈ Icc s t, picardIterate s W b n v z = picardIterate s W' b' n v z' := by
    induction n with
    | zero => exact hW
    | succ n ih =>
      intro v hv
      simp only [picardIterate, hW v hv]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only
      rw [ih u ⟨hu.1.le,hu.2.trans hv.2⟩, hb u ⟨hu.1,hu.2.trans hv.2⟩]
  intro v hv
  simp only [additiveSolution, funext (fun n => hi n v hv)]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem additive_unique_on {s T B L : ℝ} (hsT : s ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    {W Y Y' : ℝ → E} {b : ℝ → E → E}
    (hb : ∀ u ∈ Ioc s T, ∀ x, ‖b u x‖ ≤ B)
    (hlip : ∀ u ∈ Ioc s T, ∀ x y, ‖b u x-b u y‖ ≤ L*‖x-y‖)
    (hI : IntegrableOn (fun u => b u (Y u)) (Ioc s T))
    (hI' : IntegrableOn (fun u => b u (Y' u)) (Ioc s T))
    (he : ∀ u ∈ Icc s T, Y u = W u+∫ v in Ioc s u, b v (Y v))
    (he' : ∀ u ∈ Icc s T, Y' u = W u+∫ v in Ioc s u, b v (Y' v)) :
    ∀ t ∈ Icc s T, Y t = Y' t := by
  let A := 2*B*(T-s)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (sub_nonneg.mpr hsT)
  have H (n : ℕ) : ∀ t ∈ Icc s T, ‖Y t-Y' t‖ ≤ (A*(1/2:ℝ)^n)*Real.exp ((2*L+1)*(t-s)) := by
    induction n with
    | zero =>
      intro t ht
      have hnorm (Y₁ : ℝ → E) : ‖∫ u in Ioc s t, b u (Y₁ u)‖ ≤ B*(T-s) := by
        have h := norm_integral_le_of_norm_le_const (C := B) (f := fun u => b u (Y₁ u))
          (μ := volume.restrict (Ioc s t)) ((ae_restrict_iff' measurableSet_Ioc).2
            (ae_of_all _ fun u hu => hb u ⟨hu.1,hu.2.trans ht.2⟩ _))
        rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht.1] at h
        exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hB)
      rw [he t ht,he' t ht,add_sub_add_left_eq_sub,pow_zero,mul_one]
      apply (norm_sub_le _ _).trans
      have hh : B*(T-s)+B*(T-s) = A := by dsimp [A]; ring
      rw [← hh]
      exact (add_le_add (hnorm Y) (hnorm Y')).trans (le_mul_of_one_le_right (hh ▸ hA)
        (Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))))
    | succ n ih =>
      intro t ht
      rw [he t ht,he' t ht,add_sub_add_left_eq_sub]
      have hsub : Ioc s t ⊆ Ioc s T := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
      have h := step_difference ht.1 hL (mul_nonneg hA (by positivity : 0 ≤ (1/2:ℝ)^n))
        (hI.mono_set hsub) (hI'.mono_set hsub) (fun u hu => hlip u (hsub hu))
        (fun u hu => ih u ⟨hu.1.le, (hsub hu).2⟩)
      convert h using 1; ring
  intro t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hh := (tendsto_const_nhds (x := A)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have he := hh.mul_const (Real.exp ((2*L+1)*(t-s)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using he) (fun n => H n t ht)

end RBMProof
