module

public import RBMProof.HeatTestLimit
public import RBMProof.HeatHessian
public import RBMProof.ReferenceStability

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {d n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def shiftMeasure (μ : Measure (Space d)) (a : Space d) := μ.map (fun x => a+x)

theorem shift_law (μ : Measure (Space d)) (a : Space d) : HasLaw (fun x => a+x) (shiftMeasure μ a) μ :=
  hasLaw_map ((measurable_const (a := a)).add measurable_id).aemeasurable

instance (μ : Measure (Space d)) [IsProbabilityMeasure μ] (a : Space d) :
    IsProbabilityMeasure (shiftMeasure μ a) := (shift_law μ a).isProbabilityMeasure_iff.1 inferInstance

theorem heatSmear_shift (μ : Measure (Space d)) (a y : Space d) (σ e : ℝ) :
    heatSmear (shiftMeasure μ a) σ e y = heatSmear μ σ e (y-a) := by
  have h := (shift_law μ a).integral_comp (f := fun z => heat d σ e (y-z))
    (((heat_smooth _ _ _).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  simpa only [heatSmear,Function.comp_apply,sub_add_eq_sub_sub] using h.symm

theorem SequenceData.referenceField_measurable (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) : Measurable (Function.uncurry (S.referenceField k)) := by
  obtain ⟨_,_,hb⟩ := S.reference_fixedDrift hK k Unit
  exact hb.measurable.comp ((measurable_fst.prodMk (measurable_const (a := ()))).prodMk measurable_snd)

theorem SequenceData.referenceField_continuous (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (v : ℝ) : Continuous (S.referenceField k v) := by
  obtain ⟨_,L,hb⟩ := S.reference_fixedDrift hK k Unit
  have hl : LipschitzWith (NNReal.mk L hb.slope_nonneg) (S.referenceField k v) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa only [dist_eq_norm,NNReal.coe_mk] using hb.slope v () x y
  exact hl.continuous

theorem SequenceData.reference_transition_law (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (i : Fin (S.N k)) (s : ℝ≥0) (v : ℝ) (x : Space (n+1)) :
    letI := S.measurableSpace k
    HasLaw (fun z => S.referenceMap k s v (x,z)) (S.transition k i s v x) ((S.P k).map ((S.system k).inputs.futureNoise s i)) :=
  hasLaw_map (((S.measurable_referenceMap hK k s).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable)

def heatFlux {d : ℕ} (μ : Measure (Space d)) (σ u : ℝ) (y : Space d) (b : Space d → Space d) : ℝ :=
  ∫ z, fderiv ℝ (heat d σ u) (y-z) (b z) ∂μ

private theorem continuous_flux (d : ℕ) (σ u : ℝ) (y : Space d) {b : Space d → Space d} (hb : Continuous b) :
    Continuous (fun z => fderiv ℝ (heat d σ u) (y-z) (b z)) :=
  ((heat_smooth d σ u).continuous_fderiv_apply (by simp)).comp ((continuous_const.sub continuous_id).prodMk hb)

private theorem flux_size (d : ℕ) {σ u C B : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hC : 0 ≤ C)
    {b : Space d → Space d} (hb : ∀ z, ‖b z‖ ≤ B)
    (hg : ∀ z, ‖fderiv ℝ (heat d σ u) z‖ ≤ C/sqrt u*heat d σ (2*u) z) (y z : Space d) :
    ‖fderiv ℝ (heat d σ u) (y-z) (b z)‖ ≤ (C*B/sqrt u)*heat d σ (2*u) (y-z) := by
  exact ((fderiv ℝ _ _).le_opNorm _).trans ((mul_le_mul (hg _) (hb _) (norm_nonneg _)
    (by positivity [heat_positive d hσ (by positivity : 0 < 2*u) (y-z)])).trans_eq (by ring))

theorem late_flux_shift {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ u C B L M : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hg : ∀ z, ‖fderiv ℝ (heat d σ u) z‖ ≤ C/sqrt u*heat d σ (2*u) z)
    {b : Space d → Space d} (hcont : Continuous b) (hb : ∀ z, ‖b z‖ ≤ B)
    (hl : ∀ z z', ‖b z-b z'‖ ≤ L*‖z-z'‖) (a y : Space d)
    (hs : ∀ e > 0, ∀ z, |heatSmear μ σ e z -heatSmear ν σ e (z-a)| ≤ M) :
    |heatFlux μ σ u y b -heatFlux ν σ u (y-a) b| ≤
      M*(C*B/sqrt u)+(C*L*‖a‖/sqrt u)*heatSmear ν σ (2*u) (y-a) := by
  let g (z : Space d) := fderiv ℝ (heat d σ u) (y-z) (b z)
  have hgc : Continuous g := continuous_flux d σ u y hcont
  let c := C*B/sqrt u
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hu' : 0 < 2*u := by positivity
  have hg' (z : Space d) : ‖g z‖ ≤ c*heat d σ (2*u) (y-z) := flux_size d hσ hu hC hb hg y z
  have hgB (z : Space d) : ‖g z‖ ≤ c*(4*Real.pi*σ*(2*u))^(-(d:ℝ)/2) :=
    (hg' z).trans (mul_le_mul_of_nonneg_left (heat_size d hσ hu' _) hc)
  have hI : Integrable (heat d σ (2*u)) := by
    by_contra hbad
    have hh := heat_mass d hσ hu'
    rw [integral_undef hbad] at hh
    norm_num at hh
  have hdom := (hI.comp_sub_left y).const_mul c
  have hgi := hdom.mono' hgc.aestronglyMeasurable (ae_of_all _ hg')
  have hd := test_difference_of_heat_bound μ (shiftMeasure ν a) hσ hgc hgB hgi
    (fun e he z => by rw [heatSmear_shift]; exact hs e he z)
  have hm : (∫ z, |g z|) ≤ c := by
    have h := integral_mono hgi.norm hdom hg'
    rwa [integral_const_mul,integral_sub_left_eq_self,heat_mass d hσ hu',mul_one] at h
  have h₁ := hd.trans (mul_le_mul_of_nonneg_left hm hM)
  rw [← (shift_law ν a).integral_comp hgc.aestronglyMeasurable] at h₁
  let g' (z : Space d) := fderiv ℝ (heat d σ u) (y-a-z) (b z)
  have hi₁ : Integrable (fun z => g (a+z)) ν := (integrable_const _).mono'
    (hgc.comp (continuous_const.add continuous_id)).aestronglyMeasurable (ae_of_all _ fun z => hgB _)
  have hi₂ : Integrable g' ν := (integrable_const (c*(4*Real.pi*σ*(2*u))^(-(d:ℝ)/2))).mono'
    (continuous_flux d σ u (y-a) hcont).aestronglyMeasurable (ae_of_all _ fun z =>
      (flux_size d hσ hu hC hb hg (y-a) z).trans (mul_le_mul_of_nonneg_left (heat_size d hσ hu' _) hc))
  have hz (z : Space d) : ‖g (a+z)-g' z‖ ≤ (C*L*‖a‖/sqrt u)*heat d σ (2*u) (y-a-z) := by
    dsimp [g,g']
    rw [sub_add_eq_sub_sub,← map_sub]
    have hb' : ‖b (a+z)-b z‖ ≤ L*‖a‖ := by simpa using hl (a+z) z
    exact ((fderiv ℝ _ _).le_opNorm _).trans ((mul_le_mul (hg _) hb' (norm_nonneg _)
      (by positivity [heat_positive d hσ hu' (y-a-z)])).trans_eq (by ring))
  have hIν : Integrable (fun z => heat d σ (2*u) (y-a-z)) ν := (integrable_const _).mono'
    (((heat_smooth _ _ _).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun z => (abs_of_pos (heat_positive d hσ hu' _)).le.trans (heat_size d hσ hu' _))
  have h₂ : |(∫ z, g (a+z) ∂ν)-(∫ z, g' z ∂ν)| ≤ (C*L*‖a‖/sqrt u)*heatSmear ν σ (2*u) (y-a) := by
    rw [← integral_sub hi₁ hi₂,heatSmear,← integral_const_mul]
    exact norm_integral_le_of_norm_le (hIν.const_mul _) (ae_of_all _ hz)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ z, g (a+z) ∂ν) _).trans (add_le_add h₁ h₂)

theorem early_flux_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure (Space d)} {X Y : Ω → Space d} (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {σ u G J B L D : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ z, ‖fderiv ℝ (heat d σ u) z‖ ≤ G)
    (hj : ∀ b x y : Space d, |fderiv ℝ (heat d σ u) x b-fderiv ℝ (heat d σ u) y b| ≤ J*‖b‖*‖x-y‖)
    {b : Space d → Space d} (hc : Continuous b) (hb : ∀ z, ‖b z‖ ≤ B)
    (hl : ∀ z z', ‖b z-b z'‖ ≤ L*‖z-z'‖) (a y : Space d) (ha : ‖a‖ ≤ D)
    (hxy : ∀ w, ‖X w-Y w‖ ≤ 2*D) :
    |heatFlux μ σ u y b -heatFlux ν σ u (y-a) b| ≤ (3*J*B+2*G*L)*D := by
  let F (z w : Space d) := fderiv ℝ (heat d σ u) z (b w)
  have hsize (z w : Space d) : ‖F z w‖ ≤ G*B :=
    ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul (hg _) (hb _) (norm_nonneg _) hG)
  let g (y : Space d) (z : Space d) := F (y-z) z
  have hgc (y : Space d) : Continuous (g y) := continuous_flux d σ u y hc
  have hI {Z : Ω → Space d} {Q : Measure (Space d)} (hZ : HasLaw Z Q P) (y : Space d) :
      Integrable (fun w => g y (Z w)) P := (integrable_const (G*B)).mono'
    ((hgc y).measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable (ae_of_all _ fun w => hsize _ _)
  change |(∫ z, g y z ∂μ)-(∫ z, g (y-a) z ∂ν)| ≤ _
  rw [← hX.integral_comp (hgc y).aestronglyMeasurable,← hY.integral_comp (hgc (y-a)).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [← integral_sub (hI hX y) (hI hY (y-a))]
  refine (norm_integral_le_of_norm_le_const (μ := P) (f := fun w => g y (X w)-g (y-a) (Y w))
    (C := (3*J*B+2*G*L)*D) ?_).trans_eq (by simp)
  refine ae_of_all _ fun w => ?_
  let z := y-X w
  let z' := y-a-Y w
  have hz : ‖z-z'‖ ≤ 3*D := by
    have he : z-z' = a-(X w-Y w) := by dsimp [z,z']; abel
    rw [he]
    linarith only [norm_sub_le a (X w-Y w),ha,hxy w]
  have h₁ : |F z (X w)-F z' (X w)| ≤ J*B*(3*D) :=
    (hj (b (X w)) z z').trans (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) hJ) hz
      (norm_nonneg _) (mul_nonneg hJ hB))
  have h₂ : |F z' (X w)-F z' (Y w)| ≤ G*(L*(2*D)) := by
    dsimp only [F]
    rw [← map_sub]
    exact ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul (hg _)
      ((hl _ _).trans (mul_le_mul_of_nonneg_left (hxy w) hL)) (norm_nonneg _) hG)
  change ‖F z (X w)-F z' (Y w)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F z' (X w)) _).trans
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [h₁,h₂]

end RBMProof
