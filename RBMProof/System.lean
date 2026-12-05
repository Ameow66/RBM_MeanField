module

public import RBMProof.Radial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace RBMProof

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Batches (N p : ℕ) where
  block : Fin N → Finset (Fin N)
  mem_block : ∀ i, i ∈ block i
  same_block : ∀ i j, j ∈ block i → block j = block i
  size : ∀ i, (block i).card = p

def Batches.partners {N p : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N) :=
  ((b.block (π i)).erase (π i)).map π.symm.toEmbedding

@[simp] theorem Batches.card_partners {N p : ℕ} (b : Batches N p)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (b.partners π i).card = p-1 := by
  rw [Batches.partners, Finset.card_map, Finset.card_erase_of_mem (b.mem_block _), b.size]

@[simp] theorem Batches.self_not_partner {N p : ℕ} (b : Batches N p)
    (π : Equiv.Perm (Fin N)) (i : Fin N) : i ∉ b.partners π i := by
  simp [Batches.partners]

structure Mollifier (d : ℕ) where
  weight : Space d → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) weight
  nonneg : ∀ z, 0 ≤ weight z
  outside_ball : ∀ z, 1 < ‖z‖ → weight z = 0
  mass : ∫ z, weight z = 1

def Mollifier.force {d : ℕ} (χ : Mollifier d) (K : Space d → Space d)
    (η : ℝ) (x : Space d) : Space d :=
  ∫ z, χ.weight z • K (x - η • z)

local instance permMeasurableSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

structure DrivingData (d N : ℕ) (Ω : Type*) where
  initial : Fin N → Ω → Space d
  noise : Fin N → Fin d → ℝ≥0 → Ω → ℝ
  shuffle : ℕ → Ω → Equiv.Perm (Fin N)

def DrivingData.brownian {d N : ℕ} {Ω : Type*} (D : DrivingData d N Ω)
    (i : Fin N) (t : ℝ) (w : Ω) : Space d :=
  WithLp.toLp 2 fun k => D.noise i k t.toNNReal w

structure DrivingLaw {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : DrivingData d N Ω) (P : Measure Ω) (initialLaw : Measure (Space d)) : Prop where
  initial_law : ∀ i, HasLaw (D.initial i) initialLaw P
  initial_independent : iIndepFun D.initial P
  brownian_coordinates : ∀ i k, IsBrownianReal (D.noise i k) P
  noises_independent : iIndepFun
    (fun j : Fin N × Fin d => fun w t => D.noise j.1 j.2 t w) P
  initial_noise_independent : IndepFun (fun w i => D.initial i w)
    (fun w (j : Fin N × Fin d) t => D.noise j.1 j.2 t w) P
  uniform_refresh : ∀ k, HasLaw (D.shuffle k) (uniformOn (univ : Set (Equiv.Perm (Fin N)))) P
  independent_refresh : iIndepFun D.shuffle P
  batch_independent : IndepFun
    (fun w => ((fun i => D.initial i w), fun (j : Fin N × Fin d) t => D.noise j.1 j.2 t w))
    (fun w k => D.shuffle k w) P

abbrev Paths (d N : ℕ) (Ω : Type*) := ℝ → Ω → Fin N → Space d

def batchForce {d N p : ℕ} {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω)
    (τ : ℝ) (F : Space d → Space d) (Y : Paths d N Ω) (t : ℝ) (w : Ω) (i : Fin N) :
    Space d :=
  ((p-1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ b.partners (D.shuffle ⌊t/τ⌋₊ w) i, F (Y t w i - Y t w j)

def densityForce {d : ℕ} (F : Space d → Space d) (u : Space d → ℝ) (x : Space d) : Space d :=
  ∫ y, u y • F (x-y)

def meanForce {d : ℕ} (F : Space d → Space d) (density : ℝ → Space d → ℝ)
    (t : ℝ) : Space d → Space d := densityForce F (density t)

def densityLaw {d : ℕ} (f : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

structure CoupledSystem (d N p : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (initialLaw : Measure (Space d)) (F : Space d → Space d) (σ τ T : ℝ) where
  layout : Batches N p
  inputs : DrivingData d N Ω
  law : DrivingLaw inputs P initialLaw
  particle : Paths d N Ω
  reference : Paths d N Ω
  density : ℝ → Space d → ℝ
  density_measurable : Measurable (Function.uncurry density)
  density_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ density t x
  marginal : ∀ i t, t ∈ Icc 0 T → HasLaw (fun w => reference t w i) (densityLaw (density t)) P
  particle_measurable : ∀ i, Measurable (fun z : ℝ × Ω => particle z.1 z.2 i)
  reference_measurable : ∀ i, Measurable (fun z : ℝ × Ω => reference z.1 z.2 i)
  continuous_paths : ∀ᵐ w ∂P, ∀ i,
    ContinuousOn (fun t => particle t w i) (Icc 0 T) ∧
    ContinuousOn (fun t => reference t w i) (Icc 0 T)
  drift_integrable : ∀ᵐ w ∂P, ∀ i,
    IntegrableOn (fun s => batchForce layout inputs τ F particle s w i) (Ioc 0 T) ∧
    IntegrableOn (fun s => meanForce F density s (reference s w i)) (Ioc 0 T)
  equations : ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T →
    particle t w i = inputs.initial i w +
      (∫ s in Ioc 0 t, batchForce layout inputs τ F particle s w i) +
      Real.sqrt (2*σ) • inputs.brownian i t w ∧
    reference t w i = inputs.initial i w +
      (∫ s in Ioc 0 t, meanForce F density s (reference s w i)) +
      Real.sqrt (2*σ) • inputs.brownian i t w

variable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {initialLaw : Measure (Space d)} {F : Space d → Space d} {σ τ T : ℝ}

theorem CoupledSystem.displacement (S : CoupledSystem d N p Ω P initialLaw F σ τ T) :
    ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T →
      S.particle t w i - S.reference t w i =
        ∫ s in Ioc 0 t, batchForce S.layout S.inputs τ F S.particle s w i -
          meanForce F S.density s (S.reference s w i) := by
  filter_upwards [S.equations, S.drift_integrable] with w he hi
  intro i t ht
  have hsub : Ioc 0 t ⊆ Ioc (0 : ℝ) T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  rw [integral_sub ((hi i).1.mono_set hsub) ((hi i).2.mono_set hsub),
    (he i t ht).1, (he i t ht).2]
  abel

end RBMProof
