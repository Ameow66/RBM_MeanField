module

public import RBMProof.System
public import RBMProof.HeatResolvent

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace RBMProof

def heat (d : ℕ) (σ t : ℝ) (x : Space d) : ℝ :=
  (4 * Real.pi * σ * t) ^ (-(d : ℝ)/2) * Real.exp (-(‖x‖^2) / (4*σ*t))

def heatGradient (d : ℕ) (σ t : ℝ) (x : Space d) : Space d :=
  (-(heat d σ t x) / (2*σ*t)) • x

def MildDensity {d : ℕ} (σ T : ℝ) (u₀ : Space d → ℝ)
    (F : Space d → Space d) (u : ℝ → Space d → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂(volume : Measure (Space d)),
    let initial := fun y => heat d σ t (x-y) * u₀ y
    let flux := fun (s : ℝ) (y : Space d) =>
      u s y * inner ℝ (heatGradient d σ (t-s) (x-y)) (meanForce F u s y)
    Integrable initial ∧
    (∀ᵐ s ∂volume.restrict (Ioo 0 t), Integrable (flux s)) ∧
    IntegrableOn (fun s => ∫ y, flux s y) (Ioo 0 t) ∧
    u t x = (∫ y, initial y) - ∫ s in Ioo 0 t, ∫ y, flux s y

def Comparable (x y : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k in atTop, a*y k ≤ x k ∧ x k ≤ b*y k

universe u

structure SequenceData (d : ℕ) (K : Space d → Space d) (ρ ν β σ T : ℝ) where
  N : ℕ → ℕ
  p : ℕ → ℕ
  τ : ℕ → ℝ
  grows : Tendsto N atTop atTop
  admissible : ∀ k, 2 ≤ p k ∧ p k ≤ N k ∧ p k ∣ N k ∧ 0 < τ k ∧ τ k < T
  batch_scale : Comparable (fun k => (p k : ℝ)) (fun k => (N k : ℝ)^ρ)
  refresh_scale : Comparable τ (fun k => (N k : ℝ)^(-ν))
  χ : Mollifier d
  initialDensity : Space d → ℝ
  initial_measurable : Measurable initialDensity
  initial_nonneg : ∀ x, 0 ≤ initialDensity x
  initial_mass : ∫ x, initialDensity x = 1
  Ω : ℕ → Type u
  measurableSpace : ∀ k, MeasurableSpace (Ω k)
  P : ∀ k, @Measure (Ω k) (measurableSpace k)
  probability : ∀ k, @IsProbabilityMeasure (Ω k) (measurableSpace k) (P k)
  system : ∀ k, @CoupledSystem d (N k) (p k) (Ω k) (measurableSpace k) (P k)
    (densityLaw initialDensity) (χ.force K ((N k : ℝ)^(-β))) σ (τ k) T
  mild : ∀ k, MildDensity σ T initialDensity (χ.force K ((N k : ℝ)^(-β))) (system k).density
  density_bound : ∃ M : ℝ, ∀ᵐ x ∂(volume : Measure (Space d)), initialDensity x ≤ M
  uniform_density_bound : ∃ M : ℝ, ∀ k t, t ∈ Icc 0 T →
    ∀ᵐ x ∂(volume : Measure (Space d)), (system k).density t x ≤ M

def hitEvent {d : ℕ} {K : Space d → Space d} {ρ ν β σ T : ℝ}
    (S : SequenceData d K ρ ν β σ T) (α : ℝ) (k : ℕ) : Set (S.Ω k) :=
  letI := S.measurableSpace k
  {w | ∃ t ∈ Icc 0 T, ∃ i : Fin (S.N k),
    (S.N k : ℝ)^(-α) ≤ ‖(S.system k).particle t w i - (S.system k).reference t w i‖}

def CriticalRate (n : ℕ) (K : Space (n+1) → Space (n+1)) : Prop :=
  ∀ (ρ ν β α σ T : ℝ), 0 < σ → 0 < T → 0 < ρ → ρ ≤ 1 → 0 ≤ ν →
    0 < β → β < min 1 (ρ+ν) / (n+1 : ℝ) →
    0 < α → α < (min 1 (ρ+ν) - ((n : ℝ)-1)*β)/2 →
  ∀ (S : SequenceData.{u} (n+1) K ρ ν β σ T), ∀ γ : ℝ, 0 < γ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      @Measure.real _ (S.measurableSpace k) (S.P k) (hitEvent S α k) ≤ C * (S.N k : ℝ)^(-γ)

def CriticalRBMTheorem : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ,
    CriticalRate.{u} n (fun x => c • integratedHeatGradient n 0 x) ∧
    CriticalRate.{u} n (fun x => c • integratedHeatGradient n 1 x)

def CriticalRBMExtension : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K, CriticalBounds n K → CriticalRate.{u} n K

theorem elliptic_of_extension (h : CriticalRBMExtension.{u}) : CriticalRBMTheorem.{u} := by
  intro n hn c
  obtain ⟨h₀, h₁⟩ := integratedGreenForces_critical (E := Space (n+1)) n c
  exact ⟨h n hn _ h₀, h n hn _ h₁⟩

theorem critical_margins {n : ℕ} {ω β : ℝ} (h : β < ω / (n+1 : ℝ)) :
    β < (ω-((n : ℝ)-1)*β)/2 ∧
    (ω-((n : ℝ)-1)*β)/2 < ω - (n : ℝ)*β := by
  have h' := (lt_div_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mp h
  constructor <;> linarith

end RBMProof
