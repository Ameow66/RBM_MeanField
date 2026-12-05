module

public import RBMProof.RestartLaw
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped NNReal
namespace RBMProof

private theorem product_gaussian_density (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun a => ENNReal.ofReal (∏ k, gaussianPDFReal 0 v (a k))) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  have hr := Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) S
  change (volume : Measure (Fin d → ℝ)).restrict (univ.pi S) = _ at hr
  rw [hr]
  have hi := Integrable.fintype_prod (ι := Fin d) (μ := fun j => volume.restrict (S j))
    (f := fun _ => gaussianPDFReal 0 v) (fun _ => (integrable_gaussianPDFReal 0 v).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun a => Finset.prod_nonneg
    (fun j _ => gaussianPDFReal_nonneg 0 v (a j)))),integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral 0 hv]
  exact ENNReal.ofReal_prod_of_nonneg fun j _ => integral_nonneg (gaussianPDFReal_nonneg 0 v)

theorem heat_eq_coordinate_product (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (a : Fin d → ℝ) :
    heat d σ t (WithLp.toLp 2 a) = ∏ j, gaussianPDFReal 0 (NNReal.mk (2*σ*t) (by positivity)) (a j) := by
  have hpos : 0 < 4*Real.pi*σ*t := by positivity
  simp only [gaussianPDFReal,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,NNReal.coe_mk,heat]
  congr 1
  · rw [show 2*Real.pi*(2*σ*t) = 4*Real.pi*σ*t by ring, ← Real.rpow_natCast,
      ← Real.rpow_neg_one,Real.sqrt_eq_rpow,← Real.rpow_mul hpos.le,← Real.rpow_mul hpos.le]
    congr 1
    ring
  · congr 1
    rw [EuclideanSpace.real_norm_sq_eq,← Finset.sum_div,← Finset.sum_neg_distrib]
    congr 1
    ring

theorem gaussian_heat_law (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → Space d) (densityLaw (heat d σ t))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 (NNReal.mk (2*σ*t) (by positivity)))) := by
  have hmap := PiLp.volume_preserving_toLp (Fin d)
  refine ⟨hmap.measurable.aemeasurable,?_⟩
  ext S hS
  rw [Measure.map_apply hmap.measurable hS,product_gaussian_density d (v := NNReal.mk (2*σ*t) (by positivity))
    (NNReal.coe_ne_zero.mp (ne_of_gt (show 0 < 2*σ*t by positivity))),
    withDensity_apply _ (hS.preimage hmap.measurable),densityLaw,withDensity_apply _ hS]
  simp_rw [← heat_eq_coordinate_product d hσ ht]
  exact hmap.setLIntegral_comp_preimage hS (f := fun x => ENNReal.ofReal (heat d σ t x))
    (by unfold heat; fun_prop)

theorem DrivingLaw.free_increment_law {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (i : Fin N) (s Δ : ℝ≥0) (hΔ : 0 < Δ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun w => Real.sqrt (2*σ) • (D.brownian i (s+Δ : ℝ≥0) w-D.brownian i s w))
      (densityLaw (heat d σ Δ)) P := by
  let X (k : Fin d) (w : Ω) := Real.sqrt (2*σ)*(D.noise i k (s+Δ) w-D.noise i k s w)
  have hσ' : 0 ≤ 2*σ := by positivity
  let v := NNReal.mk (2*σ*Δ) (by positivity)
  have hv : NNReal.mk ((Real.sqrt (2*σ))^2) (sq_nonneg _)*Δ = v := by
    apply NNReal.coe_injective
    change (sqrt (2*σ))^2*(Δ:ℝ) = 2*σ*(Δ:ℝ)
    rw [sq_sqrt hσ']
  have hm (k : Fin d) : HasLaw (X k) (gaussianReal 0 v) P := by
    simpa only [X,mul_zero,hv] using gaussianReal_const_mul
      (((h.brownian_coordinates i k).shift s).hasLaw_eval Δ) (Real.sqrt (2*σ))
  have hi : iIndepFun (fun k : Fin d => fun w t => D.noise i k t w) P :=
    iIndepFun.precomp (g := fun k : Fin d => (i,k)) (fun _ _ h => congrArg Prod.snd h) h.noises_independent
  have hi' : iIndepFun X P := hi.comp (fun _ f => sqrt (2*σ)*(f (s+Δ)-f s))
    (fun _ => ((measurable_pi_apply (s+Δ)).sub (measurable_pi_apply s)).const_mul _)
  have hall := (gaussian_heat_law d hσ (show 0 < (Δ:ℝ) from hΔ)).comp (hi'.hasLaw_pi hm)
  apply hall.congr
  exact ae_of_all _ fun w => by
    apply WithLp.ofLp_injective
    funext j
    simp [DrivingData.brownian,X]

theorem DrivingLaw.sampled_heat_law {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : DrivingData d N Ω} {u : Measure (Space d)}
    (h : DrivingLaw D P u) (i : Fin N) (s Δ : ℝ≥0) (hΔ : 0 < Δ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun z => Real.sqrt (2*σ) • sampledBrownian z Δ)
      (densityLaw (heat d σ Δ)) (P.map (D.futureNoise s i)) := by
  have hm : AEMeasurable (D.futureNoise s i) P := .of_eval fun k => .of_eval fun nk =>
    ((h.brownian_coordinates i k).aemeasurable (s+sampleTime nk)).sub ((h.brownian_coordinates i k).aemeasurable s)
  have hme : Measurable (fun z => Real.sqrt (2*σ) • sampledBrownian z Δ) :=
    ((measurable_sampledBrownian d).comp ((measurable_const (a := (Δ:ℝ))).prodMk measurable_id)).const_smul (Real.sqrt (2*σ))
  apply HasLaw.comp_of_hasLaw_comp hme.aemeasurable (hasLaw_map hm) HasLaw.id
  apply (h.free_increment_law i s Δ hΔ hσ).congr
  filter_upwards [h.sampled_future_eq s] with w hw
  have he := hw i (s+Δ : ℝ≥0) (by simp)
  simpa only [NNReal.coe_add,add_sub_cancel_left] using congrArg (fun z : Space d => Real.sqrt (2*σ) • z) he

end RBMProof
