module

public import RBMProof.Bernstein
public import RBMProof.PairTime
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace RBMProof

private theorem sq_integral_bound {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {f : E → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun z => (f z)^2) ν) :
    (∫ z, f z ∂ν)^2 ≤ ν.real univ * ∫ z, (f z)^2 ∂ν := by
  by_cases hn : ν = 0
  · simp [hn]
  let _ : NeZero ν := ⟨hn⟩
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le
    (by fun_prop) isClosed_univ (ae_of_all _ (fun z => mem_univ (f z))) hf hf2
  simp only [average_eq, smul_eq_mul] at h
  have hm := measureReal_univ_pos (μ := ν)
  field_simp [hm.ne'] at h
  linarith

private theorem int_of_bound {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    Integrable f ν ∧ Integrable (fun z => (f z)^2) ν := by
  refine ⟨(integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hb),
    (integrable_const (B^2)).mono' ((hf.pow_const 2).aestronglyMeasurable) ?_⟩
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2

theorem integrated_partner_moments {E : Type*} [MeasurableSpace E] (Q : Measure E)
    [IsProbabilityMeasure Q] (ν : Measure ℝ) [IsFiniteMeasure ν] {f : ℝ × E → ℝ}
    (hm : Measurable f) {B v : ℝ} (hb : ∀ t z, |f (t,z)| ≤ B)
    (hc : ∀ᵐ t ∂ν, ∫ z, f (t,z) ∂Q = 0) (hv : ∀ᵐ t ∂ν, ∫ z, f (t,z)^2 ∂Q ≤ v) :
    (∀ z, |∫ t, f (t,z) ∂ν| ≤ B * ν.real univ) ∧
      (∫ z, ∫ t, f (t,z) ∂ν ∂Q) = 0 ∧
      (∫ z, (∫ t, f (t,z) ∂ν)^2 ∂Q) ≤ v*(ν.real univ)^2 := by
  have hprod := int_of_bound (ν := ν.prod Q) hm (fun z => hb z.1 z.2)
  have hbound (z : E) : |∫ t, f (t,z) ∂ν| ≤ B * ν.real univ :=
    norm_integral_le_of_norm_le_const (f := fun t => f (t,z)) (μ := ν) (ae_of_all _ fun t => hb t z)
  refine ⟨hbound, ?_, ?_⟩
  · rw [← integral_prod_symm f hprod.1, integral_prod f hprod.1, integral_congr_ae hc]
    simp
  · have hin := int_of_bound (ν := Q) hm.stronglyMeasurable.integral_prod_left'.measurable hbound
    have hsq (z : E) : (∫ t, f (t,z) ∂ν)^2 ≤ ν.real univ * ∫ t, f (t,z)^2 ∂ν := by
      have h := int_of_bound (ν := ν) (hm.comp (measurable_id.prodMk measurable_const)) (fun t => hb t z)
      exact sq_integral_bound h.1 h.2
    calc
      _ ≤ ∫ z, ν.real univ * ∫ t, f (t,z)^2 ∂ν ∂Q :=
        integral_mono hin.2 (hprod.2.integral_prod_right.const_mul _) hsq
      _ = ν.real univ * ∫ t, ∫ z, f (t,z)^2 ∂Q ∂ν := by
        rw [integral_const_mul, ← integral_prod_symm (fun z => (f z)^2) hprod.2,
          integral_prod _ hprod.2]
      _ ≤ ν.real univ * ∫ _t : ℝ, v ∂ν := by
        exact mul_le_mul_of_nonneg_left (integral_mono_ae hprod.2.integral_prod_left (integrable_const _) hv)
          measureReal_nonneg
      _ = _ := by rw [integral_const, smul_eq_mul]; ring

theorem sampled_partner_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {E : ι → Type*} [∀ j, MeasurableSpace (E j)]
    (Q : ∀ j, Measure (E j)) [∀ j, IsProbabilityMeasure (Q j)] {Z : ∀ j, Ω → E j}
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) (Q j) P)
    (ν : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)] (f : ∀ j, ℝ × E j → ℝ)
    (hm : ∀ j, Measurable (f j)) {B v A T : ℝ} (hB : 0 < B) (hv : 0 < v) (hA : 0 < A)
    (hT : 0 < T) (hb : ∀ j t z, |f j (t,z)| ≤ B)
    (hc : ∀ j, ∀ᵐ t ∂ν j, ∫ z, f j (t,z) ∂Q j = 0)
    (hvar : ∀ j, ∀ᵐ t ∂ν j, ∫ z, (f j (t,z))^2 ∂Q j ≤ v)
    (ha : ∀ j, (ν j).real univ ≤ A) (hs : ∑ j, (ν j).real univ ≤ T) {x : ℝ} (hx : 0 < x) :
    P.real {w | 2*Real.sqrt ((v*A*T)*x)+(B*A)*x ≤ |∑ j, ∫ t, f j (t,Z j w) ∂ν j|} ≤
      2*Real.exp (-x) := by
  let F (j : ι) (z : E j) := ∫ t, f j (t,z) ∂ν j
  have hF (j : ι) : Measurable (F j) := (hm j).stronglyMeasurable.integral_prod_left'.measurable
  have hmoment (j : ι) := integrated_partner_moments (Q j) (ν j) (hm j) (hb j) (hc j) (hvar j)
  refine bernstein_independent (hi.comp F hF) (fun j => (hF j).comp_aemeasurable (hZ j).aemeasurable)
    ?_ (B := B*A) (by positivity) ?_ (fun j => v*((ν j).real univ)^2) ?_ (V := v*A*T)
    (by positivity) ?_ hx
  · intro j
    exact ((hZ j).integral_comp (hF j).aestronglyMeasurable).trans (hmoment j).2.1
  · intro j
    exact ae_of_all _ fun w => ((hmoment j).1 (Z j w)).trans (mul_le_mul_of_nonneg_left (ha j) hB.le)
  · intro j
    have he := (hZ j).integral_comp (((hF j).pow_const 2).aestronglyMeasurable)
    exact he.le.trans (hmoment j).2.2
  · calc
      _ ≤ ∑ j, (v*A)*(ν j).real univ := by
        apply Finset.sum_le_sum
        intro j _
        rw [sq, mul_assoc v A]
        gcongr
        exact ha j
      _ = (v*A)*∑ j, (ν j).real univ := (Finset.mul_sum ..).symm
      _ ≤ _ := by gcongr

theorem sampled_batch_endpoint {Ω₀ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N p : ℕ} (b : Batches N p) (D : DrivingData d N Ω₀)
    {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) (hp : 2 ≤ p) (i : Fin N) (w₀ : Ω₀)
    (J : Set ℝ) (hJ : MeasurableSet J)
    {E : ↥(Finset.univ.erase i) → Type*} [∀ j, MeasurableSpace (E j)]
    (Q : ∀ j, Measure (E j)) [∀ j, IsProbabilityMeasure (Q j)] {Z : ∀ j, Ω → E j}
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) (Q j) P)
    (f : ∀ j, ℝ × E j → ℝ) (hm : ∀ j, Measurable (f j))
    {B v A : ℝ} (hB : 0 < B) (hv : 0 < v) (hA : 0 < A)
    (hb : ∀ j t z, |f j (t,z)| ≤ B)
    (hc : ∀ j, ∀ᵐ t ∂partnerMeasure b D T τ i j w₀ J, ∫ z, f j (t,z) ∂Q j = 0)
    (hvar : ∀ j, ∀ᵐ t ∂partnerMeasure b D T τ i j w₀ J, ∫ z, (f j (t,z))^2 ∂Q j ≤ v)
    (ha : ∀ j ∈ Finset.univ.erase i, occupation b D T τ i j w₀ ≤ A) {x : ℝ} (hx : 0 < x) :
    P.real {w | 2*Real.sqrt ((v*A*T)*x)+(B*A)*x ≤
      |∑ j : ↥(Finset.univ.erase i), ((↑(p-1 : ℕ) : ℝ)⁻¹) *
        ∫ t in Ioc 0 T, J.indicator (fun t =>
          b.partnerIndicator i j (D.shuffle ⌊t/τ⌋₊ w₀) * f j (t,Z j w)) t|} ≤ 2*Real.exp (-x) := by
  have hsum : ∑ j : ↥(Finset.univ.erase i), (partnerMeasure b D T τ i j w₀ J).real univ ≤ T := calc
    _ ≤ ∑ j : ↥(Finset.univ.erase i), occupation b D T τ i j w₀ :=
      Finset.sum_le_sum fun j _ => partnerMeasure_mass_le b T τ i j w₀ J
    _ = _ := ((Finset.univ.erase i).sum_coe_sort (fun j => occupation b D T τ i j w₀)).trans
      (sum_occupation b hp hT.le hτ i w₀)
  have h := sampled_partner_sum Q hi hZ (fun j => partnerMeasure b D T τ i j w₀ J) f hm hB hv hA
    hT hb hc hvar (fun j => (partnerMeasure_mass_le b T τ i j w₀ J).trans (ha j j.property)) hsum hx
  simpa only [integral_partnerMeasure b T τ i _ w₀ hJ, smul_eq_mul] using h

end RBMProof
