module

public import RBMProof.ReferenceMap
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RBMProof

abbrev Configuration (d N : ℕ) := Fin N → Space d
abbrev BatchDriver (d N : ℕ) := (Fin N → SingleDriver d) × (ℕ → Equiv.Perm (Fin N))
local instance batchMapPermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

def configurationForce {d N p : ℕ} (b : Batches N p) (F : Space d → Space d)
    (π : Equiv.Perm (Fin N)) (x : Configuration d N) (i : Fin N) : Space d :=
  ((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners π i, F (x i-x j)

private theorem partner_average_bound {d N p : ℕ} (b : Batches N p) (hp : 2 ≤ p)
    (π : Equiv.Perm (Fin N)) (i : Fin N) (f : Fin N → Space d) {A : ℝ} (h : ∀ j, ‖f j‖ ≤ A) :
    ‖((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners π i, f j‖ ≤ A := by
  have hp0 : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp0),← div_eq_inv_mul]
  apply (div_le_iff₀ hp0).2
  calc
    _ ≤ ∑ j ∈ b.partners π i, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ b.partners π i, A := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [mul_comm]

private theorem configuration_bounds {d N p : ℕ} (b : Batches N p) (hp : 2 ≤ p)
    {F : Space d → Space d} {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ x, ‖F x‖ ≤ B) (hl : ∀ x y, ‖F x-F y‖ ≤ L*‖x-y‖)
    (π : Equiv.Perm (Fin N)) : (∀ x, ‖configurationForce b F π x‖ ≤ B) ∧
      ∀ x y, ‖configurationForce b F π x-configurationForce b F π y‖ ≤ (2*L)*‖x-y‖ := by
  refine ⟨fun x => (pi_norm_le_iff_of_nonneg hB).2 fun i => partner_average_bound b hp π i _ (fun j => hb _),?_⟩
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Pi.sub_apply, configurationForce, ← smul_sub, ← Finset.sum_sub_distrib]
  apply partner_average_bound b hp π i
  intro j
  have hr : ‖(x i-x j)-(y i-y j)‖ ≤ 2*‖x-y‖ := by
    rw [sub_sub_sub_comm]
    have h₁ := norm_le_pi_norm (x-y) i
    have h₂ := norm_le_pi_norm (x-y) j
    simp only [Pi.sub_apply] at h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  exact (hl _ _).trans (by rw [mul_right_comm 2 L, mul_comm 2 ‖x-y‖]; linarith [mul_le_mul_of_nonneg_left hr hL])

def batchSignal {d N : ℕ} (σ t : ℝ) (z : BatchDriver d N) (i : Fin N) : Space d :=
  referenceSignal σ 0 t (z.1 i)

private theorem measurable_batchSignal (d N : ℕ) (σ : ℝ) :
    Measurable (Function.uncurry (batchSignal (d := d) (N := N) σ)) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun z : ℝ × BatchDriver d N => z.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  exact (measurable_referenceSignal d σ 0).comp (measurable_fst.prodMk hi)

def batchField {d N p : ℕ} (b : Batches N p) (F : Space d → Space d) (τ t : ℝ) (z : BatchDriver d N)
    (x : Configuration d N) := configurationForce b F (z.2 ⌊t/τ⌋₊) x

private theorem configuration_measurable {d N p : ℕ} (b : Batches N p) {F : Space d → Space d}
    (hm : Measurable F) :
    Measurable (fun q : Equiv.Perm (Fin N) × Configuration d N => configurationForce b F q.1 q.2) := by
  apply measurable_from_prod_countable_right
  intro π
  apply Measurable.of_eval
  intro i
  have hpair (j : Fin N) : Measurable (fun x : Configuration d N => F (x i-x j)) :=
    hm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hsum : Measurable (fun x : Configuration d N => ∑ j ∈ b.partners π i, F (x i-x j)) :=
    Finset.measurable_fun_sum _ (fun j _ => hpair j)
  exact hsum.const_smul (((p-1 : ℕ) : ℝ)⁻¹)

private theorem batch_index_measurable (d N : ℕ) (τ : ℝ) :
    Measurable (fun q : (ℝ × BatchDriver d N) × Configuration d N => q.1.2.2 ⌊q.1.1/τ⌋₊) := by
  have hidx : Measurable fun q : (ℝ × BatchDriver d N) × Configuration d N => ⌊q.1.1/τ⌋₊ :=
    Nat.measurable_floor.comp ((measurable_fst.comp measurable_fst).div_const τ)
  have hseq : Measurable fun q : (ℝ × BatchDriver d N) × Configuration d N => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have heval : Measurable (fun q : ℕ × (ℕ → Equiv.Perm (Fin N)) => q.2 q.1) :=
    measurable_from_prod_countable_right (fun k => measurable_pi_apply k)
  exact heval.comp (hidx.prodMk hseq)

theorem batchField_control {d N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) {F : Space d → Space d}
    (hm : Measurable F) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ x, ‖F x‖ ≤ B)
    (hl : ∀ x y, ‖F x-F y‖ ≤ L*‖x-y‖) (τ : ℝ) :
    FixedDrift (Z := BatchDriver d N) (E := Configuration d N) (batchField b F τ) B (2*L) where
  measurable := by
    change Measurable ((fun q : Equiv.Perm (Fin N) × Configuration d N => configurationForce b F q.1 q.2) ∘
      fun q : (ℝ × BatchDriver d N) × Configuration d N => (q.1.2.2 ⌊q.1.1/τ⌋₊,q.2))
    exact (configuration_measurable b hm).comp ((batch_index_measurable d N τ).prodMk measurable_snd)
  size_nonneg := hB
  slope_nonneg := by positivity
  size t z x := by
    change ‖configurationForce b F (z.2 ⌊t/τ⌋₊) x‖ ≤ B
    exact (configuration_bounds b hp hB hL hb hl (z.2 ⌊t/τ⌋₊)).1 x
  slope t z x y := by
    change ‖configurationForce b F (z.2 ⌊t/τ⌋₊) x - configurationForce b F (z.2 ⌊t/τ⌋₊) y‖ ≤ _
    exact (configuration_bounds b hp hB hL hb hl (z.2 ⌊t/τ⌋₊)).2 x y

def DrivingData.batchDriver {d N : ℕ} {Ω : Type*} (D : DrivingData d N Ω) (w : Ω) : BatchDriver d N :=
  (fun i => D.singleDriver i w, fun k => D.shuffle k w)

def batchSolution {d N p : ℕ} (b : Batches N p) (F : Space d → Space d) (σ τ : ℝ) :
    ℝ → BatchDriver d N → Configuration d N :=
  additiveSolution 0 (batchSignal σ) (batchField b F τ)

theorem SequenceData.particle_realization {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
    (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) :
    letI := S.measurableSpace k
    let S₀ := S.system k
    let F := S.χ.force K ((S.N k : ℝ)^(-β))
    Measurable (Function.uncurry (batchSolution S₀.layout F σ (S.τ k))) ∧
      ∀ᵐ w ∂S.P k, ∀ t ∈ Icc 0 T, S₀.particle t w =
        batchSolution S₀.layout F σ (S.τ k) t (S₀.inputs.batchDriver w) := by
  let _ := S.measurableSpace k
  let S₀ := S.system k
  let F := S.χ.force K ((S.N k : ℝ)^(-β))
  have hp := (S.admissible k).1
  have hN : 0 < S.N k := by have := (S.admissible k).2.1; omega
  have hT : 0 ≤ T := ((S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2).le
  obtain ⟨B,hB,L,hL,hs,hl⟩ := hK.fixed_scale S.χ (η := (S.N k : ℝ)^(-β)) (by positivity)
  have hc := batchField_control S₀.layout hp (S.χ.measurable_force hK.measurable _) hB hL hs hl (S.τ k)
  have hW := measurable_batchSignal (n+1) (S.N k) σ
  refine ⟨hc.measurable_solution hW 0,?_⟩
  filter_upwards [S₀.equations,S₀.drift_integrable,S₀.law.sampledBrownian_eq] with w he hI hw
  let z := S₀.inputs.batchDriver w
  let Y := fun t => S₀.particle t w
  let Y' := fun t => batchSolution S₀.layout F σ (S.τ k) t z
  let b := fun t => batchField S₀.layout F (S.τ k) t z
  have hI₀ : IntegrableOn (fun t => b t (Y t)) (Ioc 0 T) := Integrable.of_eval (fun i => (hI i).1)
  have hI₁ : IntegrableOn (fun t => b t (Y' t)) (Ioc 0 T) := by
    have hm := (hc.measurable_solution hW 0).comp (measurable_id.prodMk (measurable_const (a := z)))
    apply (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hc.measurable.comp ((measurable_id.prodMk (measurable_const (a := z))).prodMk hm)).aestronglyMeasurable
    exact ae_of_all _ fun t => hc.size t z _
  apply additive_unique_on hT hB hc.slope_nonneg (W := fun t => batchSignal σ t z)
    (fun t _ x => hc.size t z x) (fun t _ x y => hc.slope t z x y) hI₀ hI₁
  · intro t ht
    funext i
    have hIt := hI₀.mono_set (show Ioc 0 t ⊆ Ioc 0 T from fun _ hu => ⟨hu.1,hu.2.trans ht.2⟩)
    change S₀.particle t w i = batchSignal σ t z i + (∫ u in Ioc 0 t, b u (Y u)) i
    rw [eval_integral (fun j => hIt.eval j), (he i t ht).1]
    simp only [b,Y,z,batchField,configurationForce,batchSignal,referenceSignal,
      DrivingData.batchDriver,DrivingData.singleDriver,sub_zero,hw i t,batchForce]
    abel
  · exact fun t _ => hc.solution_equation hW 0 t z

end RBMProof
