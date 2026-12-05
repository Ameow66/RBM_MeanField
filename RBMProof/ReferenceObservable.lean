module

public import RBMProof.RestartObservable

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
namespace RBMProof

theorem BoundedDensity.law_integral {d : ℕ} {u : Space d → ℝ} {M : ℝ} (hu : BoundedDensity u M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space d → E) :
    (∫ z, f z ∂densityLaw u) = ∫ z, u z • f z := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu.nonneg _)]

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.referenceCentered (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    (g : Space (n+1) → ℝ) (q : ℝ × (Space (n+1) × Space (n+1))) : ℝ :=
  letI := S.measurableSpace k
  g (q.2.1-q.2.2) - if q.1 ∈ Icc 0 T then ∫ y, (S.system k).density q.1 y*g (q.2.1-y) else 0

theorem SequenceData.measurable_referenceCentered (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) {g : Space (n+1) → ℝ} (hg : Measurable g) : Measurable (S.referenceCentered k g) := by
  let _ := S.measurableSpace k
  let f (z : (ℝ × (Space (n+1) × Space (n+1))) × Space (n+1)) :=
    (S.system k).density z.1.1 z.2*g (z.1.2.1-z.2)
  have hm : Measurable f := ((S.system k).density_measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hg.comp (by fun_prop))
  exact (hg.comp (by fun_prop)).sub (hm.stronglyMeasurable.integral_prod_right'.measurable.ite
    (measurableSet_Icc.preimage measurable_fst) measurable_const)

theorem SequenceData.centered_reference_tail (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : Space (n+1) → ℝ} (hg : Measurable g) {B V bound x : ℝ}
    (hB : 0 < B) (hV : 0 < V) (ha : 0 < bound) (hx : 0 < x) (hb : ∀ z, |g z| ≤ B)
    (hv : letI := S.measurableSpace k
      ∀ t ∈ Ioc 0 T ∩ J, ∀ a, (∫ y, (S.system k).density t y*(g (a-y))^2) ≤ V) :
    letI := S.measurableSpace k
    let sys := S.system k
    (S.P k).real {w | (∀ j : ↥(Finset.univ.erase i), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ bound) ∧
      2*sqrt ((V*bound*T)*x)+(2*B*bound)*x ≤ |sampledIntegral sys.layout sys.inputs T (S.τ k)
        sys.reference i J (S.referenceCentered k g) w|} ≤ 2*exp (-x) := by
  let _ := S.measurableSpace k
  let sys := S.system k
  obtain ⟨M,_,hu⟩ := S.bounded_marginals
  have aux (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space (n+1)) :=
    letI := (sys.marginal i t ht).isProbabilityMeasure_iff.1 (S.probability k)
    centered_moments (densityLaw (sys.density t)) (hg.comp (measurable_const.sub measurable_id)) (fun y => hb (a-y))
  have center (t : ℝ) (ht : t ∈ Icc 0 T) (a y : Space (n+1)) : S.referenceCentered k g (t,a,y) =
      g (a-y)-∫ z, g (a-z) ∂densityLaw (sys.density t) := by
    rw [(hu k t ht).law_integral]
    simp [SequenceData.referenceCentered,ht,smul_eq_mul]
  apply S.reference_endpoint_tail hK k i hJ _ (S.measurable_referenceCentered k hg) (by positivity) hV ha hx
  · intro t a y
    by_cases ht : t ∈ Icc 0 T
    · rw [center t ht]; exact (aux t ht a).1 y
    · simpa only [SequenceData.referenceCentered,ite_eq_right ht,sub_zero] using (hb (a-y)).trans (by linarith : B ≤ 2*B)
  · intro t ht a
    have ht' : t ∈ Icc 0 T := ⟨ht.1.1.le,ht.1.2⟩
    simp_rw [center t ht']
    exact (aux t ht' a).2.1
  · intro t ht a
    have ht' : t ∈ Icc 0 T := ⟨ht.1.1.le,ht.1.2⟩
    simp_rw [center t ht']
    apply (aux t ht' a).2.2.trans
    rw [(hu k t ht').law_integral]
    exact hv t ht a

theorem SequenceData.reference_force_bounds (hn : 1 ≤ n) (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ η > 0, η ≤ 1 → ∀ g : Space (n+1) → ℝ,
    (∀ z, |g z| ≤ ‖S.χ.force K η z‖) → (∀ z, |g z| ≤ B/η^n) ∧
      ∀ k t, t ∈ Icc 0 T → ∀ a, letI := S.measurableSpace k
        (∫ y, (S.system k).density t y*(g (a-y))^2) ≤ C*(1+forceSecondScale n η) := by
  obtain ⟨B,hB,hb⟩ := hK.uniform_force_size S.χ
  obtain ⟨C,hC,hf⟩ := hK.force_second_moment hn S.χ
  obtain ⟨M,hM,hu⟩ := S.bounded_marginals
  let A := M*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨B,hB,C*(1+A)+1,by positivity,?_⟩
  intro η hη hη' g hg
  refine ⟨fun z => (hg z).trans (hb η hη z),?_⟩
  intro k t ht a
  let _ := S.measurableSpace k
  let u := (S.system k).density t
  let F := S.χ.force K η
  have h := hf η hη hη' hM (hu k t ht) a (fun _ => 1) measurable_const (by simp)
  simp only [Mollifier.nearForce,one_smul] at h
  apply (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg ((hu k t ht).nonneg z) (sq_nonneg _)) h.1
    (ae_of_all _ fun z => mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg (a-z)) 2) ((hu k t ht).nonneg z))).trans
  apply h.2.trans
  change C*(1+A*forceSecondScale n η) ≤ _
  nlinarith only [mul_nonneg hC hA,mul_nonneg hC (forceSecondScale_nonneg n hη hη'),forceSecondScale_nonneg n hη hη']

theorem SequenceData.reference_slope_bounds (S : SequenceData (n+1) K ρ ν β σ T) :
    ∃ C > (0:ℝ), ∀ b > 0, b ≤ 1 → (∀ z : Space (n+1), |cappedPower b (n+1) z| ≤ (b^(n+1))⁻¹) ∧
    ∀ k t, t ∈ Icc 0 T → ∀ a, letI := S.measurableSpace k
      (∫ y, (S.system k).density t y*cappedPower b (n+1) (a-y)) ≤ C*(1+log 2-log b) ∧
      (∫ y, (S.system k).density t y*(cappedPower b (n+1) (a-y))^2) ≤ C*(1+(b^(n+1))⁻¹) := by
  obtain ⟨M,hM,hu⟩ := S.bounded_marginals
  let A := M*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1+A,by positivity,?_⟩
  intro b hb hb'
  constructor
  · intro z
    rw [cappedPower,abs_of_nonneg (by positivity)]
    exact inv_anti₀ (pow_pos hb _) (pow_le_pow_left₀ hb.le (le_add_of_nonneg_right (norm_nonneg _)) _)
  · intro k t ht a
    have hm := (hu k t ht).slope_mean hb hb' hM a
    have hv := (hu k t ht).slope_square hb hM a
    have hl := sub_nonneg.mpr (Real.log_le_log hb (show b ≤ 2 by linarith))
    have hp : 0 ≤ (b^(n+1))⁻¹ := by positivity
    change _ ≤ 1+A*(log 2-log b) at hm
    change _ ≤ 1+A*(b^(n+1))⁻¹ at hv
    exact ⟨hm.trans (by linarith only [hA,hl]),hv.trans (by linarith only [hA,hp])⟩

end RBMProof
