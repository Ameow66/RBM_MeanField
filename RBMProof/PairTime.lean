module

public import RBMProof.System
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace RBMProof

variable {d N p : ℕ}

local instance (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

def Batches.partnerIndicator (b : Batches N p) (i j : Fin N) (π : Equiv.Perm (Fin N)) : ℝ :=
  if j ∈ b.partners π i then 1 else 0

private theorem mem_partners (b : Batches N p) (i j : Fin N) (π : Equiv.Perm (Fin N)) :
    j ∈ b.partners π i ↔ j ≠ i ∧ π j ∈ b.block (π i) := by
  simp [Batches.partners, Finset.mem_erase]

private theorem indicator_sum (b : Batches N p) (i : Fin N) (π : Equiv.Perm (Fin N)) :
    ∑ j ∈ Finset.univ.erase i, b.partnerIndicator i j π = ((p-1 : ℕ) : ℝ) := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp [Batches.partnerIndicator]

private theorem indicator_swap (b : Batches N p) (i j k : Fin N) (hj : j ≠ i) (hk : k ≠ i)
    (π : Equiv.Perm (Fin N)) :
    b.partnerIndicator i j (π * Equiv.swap j k) = b.partnerIndicator i k π := by
  simp [Batches.partnerIndicator, mem_partners, hj, hk, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm]

private theorem uniform_indicator_integral (b : Batches N p) (i j : Fin N) (hji : j ≠ i) :
    ∫ π, b.partnerIndicator i j π ∂uniformOn univ =
      ((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ) := by
  classical
  let μ : Measure (Equiv.Perm (Fin N)) := uniformOn univ
  have hint (k : Fin N) : Integrable (b.partnerIndicator i k) μ := by
    simp
  have heq (k : Fin N) (hk : k ≠ i) :
      ∫ π, b.partnerIndicator i j π ∂μ = ∫ π, b.partnerIndicator i k π ∂μ := by
    simp only [integral_fintype (hint _), μ, measureReal_def, uniformOn_univ,
      Measure.count_singleton, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ π, b.partnerIndicator i j (π * Equiv.swap j k) :=
        (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k)) (b.partnerIndicator i j)).symm
      _ = _ := Finset.sum_congr rfl fun π _ => indicator_swap b i j k hji hk π
  have hcard : (Finset.univ.erase i).card = N-1 := by simp
  have hN : 0 < N-1 := by
    have := Finset.card_pos.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
    omega
  apply (eq_div_iff (by exact_mod_cast hN.ne' : ((N-1 : ℕ) : ℝ) ≠ 0)).2
  change (∫ π, b.partnerIndicator i j π ∂μ) * _ = _
  calc
    _ = ∑ k ∈ Finset.univ.erase i, ∫ π, b.partnerIndicator i j π ∂μ := by
      simp [hcard, mul_comm]
    _ = ∑ k ∈ Finset.univ.erase i, ∫ π, b.partnerIndicator i k π ∂μ :=
      Finset.sum_congr rfl fun k hk => heq k (Finset.ne_of_mem_erase hk)
    _ = ∫ π, ∑ k ∈ Finset.univ.erase i, b.partnerIndicator i k π ∂μ :=
      (integral_finsetSum _ (fun k _ => hint k)).symm
    _ = _ := by simp_rw [indicator_sum]; simp

theorem DrivingLaw.partner_mean {Ω : Type*} [MeasurableSpace Ω] {D : DrivingData d N Ω}
    {P : Measure Ω} {u : Measure (Space d)} (h : DrivingLaw D P u)
    (b : Batches N p) (i j : Fin N) (hji : j ≠ i) (r : ℕ) :
    ∫ w, b.partnerIndicator i j (D.shuffle r w) ∂P =
      ((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ) := by
  apply Eq.trans ((h.uniform_refresh r).integral_comp (f := b.partnerIndicator i j)
    (Measurable.of_discrete.aestronglyMeasurable))
  exact uniform_indicator_integral b i j hji

variable {Ω : Type*} [MeasurableSpace Ω] {D : DrivingData d N Ω}
  {P : Measure Ω} {u : Measure (Space d)}

def pairTime {m : ℕ} (b : Batches N p) (D : DrivingData d N Ω) (length : Fin m → ℝ)
    (i j : Fin N) (w : Ω) : ℝ :=
  (∑ r, length r * b.partnerIndicator i j (D.shuffle r w)) / ((p-1 : ℕ) : ℝ)

omit [MeasurableSpace Ω] in
theorem sum_pairTime {m : ℕ} (b : Batches N p) (hp : 2 ≤ p) (length : Fin m → ℝ)
    (i : Fin N) (w : Ω) :
    ∑ j ∈ Finset.univ.erase i, pairTime b D length i j w = ∑ r, length r := by
  have hpos : 0 < p-1 := by omega
  simp only [pairTime, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, indicator_sum]
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hpos.ne')]

omit [MeasurableSpace Ω] in
theorem pairTime_le {m : ℕ} (b : Batches N p) (length : Fin m → ℝ) (hl : ∀ r, 0 ≤ length r)
    (i j : Fin N) (w : Ω) :
    pairTime b D length i j w ≤ (∑ r, length r) / ((p-1 : ℕ) : ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun r _ => by
    by_cases hj : j ∈ b.partners (D.shuffle r w) i <;> simp [Batches.partnerIndicator, hj, hl]

private theorem exp_chord {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp a ≤ 1 + (Real.exp 1 - 1)*a := by
  have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ha') ha (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at he
  linarith

private theorem indicator_mgf (h : DrivingLaw D P u) (b : Batches N p)
    (i j : Fin N) (hj : j ≠ i) (r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∫ w, Real.exp (a * b.partnerIndicator i j (D.shuffle r w)) ∂P ≤
      Real.exp ((Real.exp 1 - 1)*a*(((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ))) := by
  let _ := h.independent_refresh.isProbabilityMeasure
  have hint := (h.uniform_refresh r).integrable_comp (f := b.partnerIndicator i j) (by simp)
  change Integrable (fun w => b.partnerIndicator i j (D.shuffle r w)) P at hint
  have heq (w : Ω) : Real.exp (a * b.partnerIndicator i j (D.shuffle r w)) =
      1 + (Real.exp a - 1)*b.partnerIndicator i j (D.shuffle r w) := by
    by_cases hj' : j ∈ b.partners (D.shuffle r w) i <;> simp [Batches.partnerIndicator, hj']
  simp_rw [heq]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul,
    h.partner_mean b i j hj, integral_const]
  simp only [probReal_univ, one_smul]
  have hchord := exp_chord ha ha'
  calc
    _ ≤ 1 + ((Real.exp 1-1)*a)*(((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ)) := by
      gcongr; linarith
    _ ≤ _ := by linarith [Real.add_one_le_exp ((Real.exp 1-1)*a*
      (((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ)))]

private theorem refresh_mgf (h : DrivingLaw D P u) (b : Batches N p) (i j : Fin N)
    (hj : j ≠ i) {m : ℕ} (a : Fin m → ℝ) (ha : ∀ r, 0 ≤ a r) (ha' : ∀ r, a r ≤ 1) :
    ∫ w, Real.exp (∑ r, a r * b.partnerIndicator i j (D.shuffle r w)) ∂P ≤
      Real.exp ((Real.exp 1-1)*(∑ r, a r)*(((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ))) := by
  let f (r : Fin m) (π : Equiv.Perm (Fin N)) := Real.exp (a r * b.partnerIndicator i j π)
  have hi := h.independent_refresh.precomp (Fin.val_injective : Function.Injective (Fin.val (n := m)))
  simp_rw [Real.exp_sum]
  rw [hi.integral_fun_prod_comp (f := f) (fun r => (h.uniform_refresh r).aemeasurable)
    (fun _ => Measurable.of_discrete.aestronglyMeasurable)]
  calc
    _ ≤ ∏ r, Real.exp ((Real.exp 1-1)*a r*(((p-1 : ℕ) : ℝ) / ((N-1 : ℕ) : ℝ))) :=
      Finset.prod_le_prod₀ (fun r _ => integral_nonneg fun w => (Real.exp_pos _).le)
        (fun r _ => indicator_mgf h b i j hj r (ha r) (ha' r))
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum]

theorem DrivingLaw.pairTime_tail (h : DrivingLaw D P u) (b : Batches N p) (hp : 2 ≤ p)
    {m : ℕ} (length : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hl : ∀ r, 0 ≤ length r) (hlτ : ∀ r, length r ≤ τ) (i j : Fin N) (hj : j ≠ i) (x : ℝ) :
    P.real {w | (Real.exp 1-1)*(∑ r, length r)/((N-1 : ℕ) : ℝ) +
      τ*x/((p-1 : ℕ) : ℝ) ≤ pairTime b D length i j w} ≤ Real.exp (-x) := by
  let _ := h.independent_refresh.isProbabilityMeasure
  have hp0 : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  let S (w : Ω) := ∑ r, (length r/τ)*b.partnerIndicator i j (D.shuffle r w)
  let B := (Real.exp 1-1)*((∑ r, length r)/τ)*(((p-1 : ℕ) : ℝ)/((N-1 : ℕ) : ℝ))
  have hSm : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun r _ =>
      aemeasurable_const.mul ((Measurable.of_discrete : Measurable (b.partnerIndicator i j)).comp_aemeasurable
        (h.uniform_refresh r).aemeasurable)
  have hSb (w : Ω) : S w ≤ ∑ r, length r/τ := by
    apply Finset.sum_le_sum
    intro r _
    by_cases hj' : j ∈ b.partners (D.shuffle r w) i <;>
      simp [Batches.partnerIndicator, hj', div_nonneg (hl r) hτ.le]
  have hInt : Integrable (fun w => Real.exp (1*S w)) P := by
    simp only [one_mul]
    apply (integrable_const (Real.exp (∑ r, length r/τ))).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable hSm).aestronglyMeasurable)
    exact ae_of_all _ fun w => by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr (hSb w)
  have hmgf : mgf S P 1 ≤ Real.exp B := by
    simpa [mgf, S, B, ← Finset.sum_div] using
      refresh_mgf h b i j hj (fun r => length r/τ) (fun r => div_nonneg (hl r) hτ.le)
        (fun r => (div_le_one hτ).2 (hlτ r))
  have hscale (w : Ω) : S w = pairTime b D length i j w * (((p-1 : ℕ) : ℝ)/τ) := by
    unfold S pairTime
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp
  have hset : {w | (Real.exp 1-1)*(∑ r, length r)/((N-1 : ℕ) : ℝ) +
      τ*x/((p-1 : ℕ) : ℝ) ≤ pairTime b D length i j w} ⊆ {w | B+x ≤ S w} := by
    intro w hw
    change B+x ≤ S w
    rw [hscale]
    have hb : B+x = ((Real.exp 1-1)*(∑ r, length r)/((N-1 : ℕ) : ℝ) +
        τ*x/((p-1 : ℕ) : ℝ)) * (((p-1 : ℕ) : ℝ)/τ) := by
      dsimp [B]
      field_simp [hp0.ne', hτ.ne']
    rw [hb]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  calc
    _ ≤ P.real {w | B+x ≤ S w} := measureReal_mono hset
    _ ≤ _ := measure_ge_le_exp_mul_mgf (B+x) (by norm_num : (0:ℝ) ≤ 1) hInt
    _ ≤ Real.exp (-(1:ℝ)*(B+x))*Real.exp B := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem DrivingLaw.all_pairTime_tail (h : DrivingLaw D P u) (b : Batches N p) (hp : 2 ≤ p)
    {m : ℕ} (length : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hl : ∀ r, 0 ≤ length r) (hlτ : ∀ r, length r ≤ τ) (x : ℝ) :
    P.real {w | ∃ i j : Fin N, j ≠ i ∧
      min ((∑ r, length r)/((p-1 : ℕ) : ℝ))
        ((Real.exp 1-1)*(∑ r, length r)/((N-1 : ℕ) : ℝ) + τ*x/((p-1 : ℕ) : ℝ)) <
          pairTime b D length i j w} ≤ (N : ℝ)^2 * Real.exp (-x) := by
  let _ := h.independent_refresh.isProbabilityMeasure
  let A (ij : Fin N × Fin N) := {w | ij.2 ≠ ij.1 ∧
    (Real.exp 1-1)*(∑ r, length r)/((N-1 : ℕ) : ℝ) + τ*x/((p-1 : ℕ) : ℝ) ≤
      pairTime b D length ij.1 ij.2 w}
  have hA (ij : Fin N × Fin N) : P.real (A ij) ≤ Real.exp (-x) := by
    by_cases hj : ij.2 ≠ ij.1
    · simpa [A, hj] using h.pairTime_tail b hp length hτ hl hlτ ij.1 ij.2 hj x
    · simp [A, hj, (Real.exp_pos _).le]
  calc
    _ ≤ P.real (⋃ ij, A ij) := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      rintro w ⟨i, j, hj, hij⟩
      apply mem_iUnion.mpr
      refine ⟨(i,j), hj, ?_⟩
      rcases min_lt_iff.mp hij with h₁ | h₂
      · exact False.elim ((not_lt_of_ge (pairTime_le b length hl i j w)) h₁)
      · exact h₂.le
    _ ≤ ∑ ij, P.real (A ij) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _ij : Fin N × Fin N, Real.exp (-x) := Finset.sum_le_sum fun ij _ => hA ij
    _ = _ := by simp [sq]

def refreshLength (T τ : ℝ) (r : ℕ) : ℝ :=
  min T ((r+1 : ℕ)*τ) - min T (r*τ)

theorem refreshLength_bounds (T : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    0 ≤ refreshLength T τ r ∧ refreshLength T τ r ≤ τ := by
  simp only [refreshLength, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ (le_add_of_nonneg_right hτ))
  · by_cases hr : T ≤ (r : ℝ)*τ
    · rw [min_eq_left hr, min_eq_left (hr.trans (le_add_of_nonneg_right hτ))]
      linarith
    · rw [min_eq_right (le_of_not_ge hr)]
      linarith [min_le_right T ((r:ℝ)*τ+τ)]

private theorem last_refresh {T τ : ℝ} (hτ : 0 < τ) :
    min T ((⌈T/τ⌉₊ : ℝ)*τ) = T :=
  min_eq_left ((div_le_iff₀ hτ).mp (Nat.le_ceil _))

theorem sum_refreshLength {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) :
    ∑ r : Fin ⌈T/τ⌉₊, refreshLength T τ r = T := by
  rw [Fin.sum_univ_eq_sum_range (refreshLength T τ)]
  unfold refreshLength
  rw [Finset.sum_range_sub (fun r : ℕ => min T ((r:ℝ)*τ))]
  simp [last_refresh hτ, hT]

def occupation {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (T τ : ℝ)
    (i j : Fin N) (w : Ω) : ℝ :=
  (∫ t in Ioc 0 T, b.partnerIndicator i j (D.shuffle ⌊t/τ⌋₊ w)) / ((p-1 : ℕ) : ℝ)

omit [MeasurableSpace Ω] in
theorem occupation_eq_pairTime (b : Batches N p) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (i j : Fin N) (w : Ω) : occupation b D T τ i j w =
      pairTime b D (fun r : Fin ⌈T/τ⌉₊ => refreshLength T τ r) i j w := by
  let a (r : ℕ) := min T ((r : ℝ)*τ)
  let g (t : ℝ) := b.partnerIndicator i j (D.shuffle ⌊t/τ⌋₊ w)
  have ha (r : ℕ) : a r ≤ a (r+1) := (sub_nonneg.mp (refreshLength_bounds T hτ.le r).1)
  have hcell (r : ℕ) {t : ℝ} (ht : t ∈ Ico (a r) (a (r+1))) :
      g t = b.partnerIndicator i j (D.shuffle r w) := by
    have ht' := lt_min_iff.mp ht.2
    have hr : (r:ℝ)*τ ≤ t := (min_le_iff.mp ht.1).resolve_left ht'.1.not_ge
    have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hτ.le).trans hr
    have hr' : ⌊t/τ⌋₊ = r := (Nat.floor_eq_iff (div_nonneg ht0 hτ.le)).2
      ⟨(le_div_iff₀ hτ).2 hr, (div_lt_iff₀ hτ).2 (by simpa using ht'.2)⟩
    simp [g, hr']
  have hint (r : ℕ) : IntervalIntegrable g volume (a r) (a (r+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (ha r),
      integrableOn_congr_fun (fun t ht => hcell r ht) measurableSet_Ico]
    exact integrableOn_const (by simp)
  have hval (r : ℕ) : ∫ t in a r..a (r+1), g t =
      refreshLength T τ r * b.partnerIndicator i j (D.shuffle r w) := by
    rw [intervalIntegral.integral_of_le (ha r), ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (fun t ht => hcell r ht), setIntegral_const,
      Real.volume_real_Ico_of_le (ha r)]
    rfl
  unfold occupation pairTime
  congr 1
  change (∫ t in Ioc 0 T, g t) = _
  rw [← intervalIntegral.integral_of_le hT, Fin.sum_univ_eq_sum_range (fun r =>
    refreshLength T τ r * b.partnerIndicator i j (D.shuffle r w))]
  simp_rw [← hval]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun r _ => hint r)]
  simp [a, hT, last_refresh hτ]

theorem DrivingLaw.occupation_tail (h : DrivingLaw D P u) (b : Batches N p)
    (hp : 2 ≤ p) (hN : 2 ≤ N) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (γ : ℝ) :
    P.real {w | ∃ i j : Fin N, j ≠ i ∧ min (T/((p-1 : ℕ) : ℝ))
      ((Real.exp 1-1)*T/((N-1 : ℕ) : ℝ) + τ*((γ+2)*Real.log N)/((p-1 : ℕ) : ℝ)) <
      occupation b D T τ i j w} ≤ (N : ℝ)^(-γ) := by
  have hl := h.all_pairTime_tail b hp (fun r : Fin ⌈T/τ⌉₊ => refreshLength T τ r) hτ
    (fun r => (refreshLength_bounds T hτ.le r).1) (fun r => (refreshLength_bounds T hτ.le r).2)
    ((γ+2)*Real.log N)
  simp only [sum_refreshLength hT hτ] at hl
  simp_rw [occupation_eq_pairTime b hT hτ]
  refine hl.trans (le_of_eq ?_)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← Real.rpow_natCast (N : ℝ) 2, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0,
    ← Real.exp_add]
  congr 1
  push_cast
  ring

omit [MeasurableSpace Ω] in
theorem sum_occupation (b : Batches N p) (hp : 2 ≤ p) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (i : Fin N) (w : Ω) : ∑ j ∈ Finset.univ.erase i, occupation b D T τ i j w = T := by
  simp_rw [occupation_eq_pairTime b hT hτ]
  rw [sum_pairTime b hp, sum_refreshLength hT hτ]

def activeTimes {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (τ : ℝ)
    (i j : Fin N) (w : Ω) : Set ℝ := {t | j ∈ b.partners (D.shuffle ⌊t/τ⌋₊ w) i}

private theorem activeTimes_measurable {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω)
    (τ : ℝ) (i j : Fin N) (w : Ω) : MeasurableSet (activeTimes b D τ i j w) := by
  have hm : Measurable (fun t : ℝ => ⌊t/τ⌋₊) := by fun_prop
  exact hm (MeasurableSet.of_discrete (s := {r : ℕ | j ∈ b.partners (D.shuffle r w) i}))

def partnerMeasure {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (T τ : ℝ)
    (i j : Fin N) (w : Ω) (J : Set ℝ) : Measure ℝ :=
  ENNReal.ofReal ((↑(p-1 : ℕ) : ℝ)⁻¹) •
    (volume.restrict (Ioc 0 T)).restrict (J ∩ activeTimes b D τ i j w)

instance {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (T τ : ℝ)
    (i j : Fin N) (w : Ω) (J : Set ℝ) : IsFiniteMeasure (partnerMeasure b D T τ i j w J) := by
  unfold partnerMeasure
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact measure_lt_top _ _

omit [MeasurableSpace Ω] in
theorem integral_partnerMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Batches N p) (T τ : ℝ) (i j : Fin N) (w : Ω) {J : Set ℝ} (hJ : MeasurableSet J)
    (g : ℝ → E) : ∫ t, g t ∂partnerMeasure b D T τ i j w J =
      ((↑(p-1 : ℕ) : ℝ)⁻¹) • ∫ t in Ioc 0 T,
        J.indicator (fun t => b.partnerIndicator i j (D.shuffle ⌊t/τ⌋₊ w) • g t) t := by
  rw [partnerMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← integral_indicator (hJ.inter (activeTimes_measurable b D τ i j w))]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ J <;> by_cases hj : j ∈ b.partners (D.shuffle ⌊t/τ⌋₊ w) i <;>
    simp [Set.indicator, activeTimes, ht, hj, Batches.partnerIndicator]

omit [MeasurableSpace Ω] in
theorem partnerMeasure_mass (b : Batches N p) (T τ : ℝ) (i j : Fin N) (w : Ω) :
    (partnerMeasure b D T τ i j w univ).real univ = occupation b D T τ i j w := by
  have h := integral_partnerMeasure (D := D) b T τ i j w MeasurableSet.univ (fun _ => (1:ℝ))
  simpa [occupation, smul_eq_mul, div_eq_inv_mul] using h

omit [MeasurableSpace Ω] in
theorem partnerMeasure_mass_le (b : Batches N p) (T τ : ℝ) (i j : Fin N) (w : Ω) (J : Set ℝ) :
    (partnerMeasure b D T τ i j w J).real univ ≤ occupation b D T τ i j w := by
  rw [← partnerMeasure_mass]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  simp only [partnerMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, univ_inter]
  gcongr 1
  exact measure_mono inter_subset_right

end RBMProof
