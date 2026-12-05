module

public import RBMProof.System
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace RBMProof

abbrev NoiseSamples := ℕ × ℕ → ℝ

def sampleTime (nk : ℕ × ℕ) : ℝ≥0 := (nk.2 : ℝ≥0)/nk.1

def samplePath (w : ℝ≥0 → ℝ) : NoiseSamples := fun nk => w (sampleTime nk)

theorem measurable_samplePath : Measurable samplePath :=
  Measurable.of_eval fun nk => measurable_pi_apply (sampleTime nk)

def sampleIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t : ℝ)*(n:ℝ)⌋₊

theorem sampleTime_le (t : ℝ≥0) (n : ℕ) : sampleTime (n,sampleIndex n t) ≤ t := by
  by_cases hn : n = 0
  · simp [hn,sampleTime]
  change (↑(sampleIndex n t) : ℝ≥0)/n ≤ t
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
  exact_mod_cast Nat.floor_le (mul_nonneg t.coe_nonneg (Nat.cast_nonneg (α := ℝ) n))

theorem sampleTime_tendsto (t : ℝ≥0) :
    Tendsto (fun n => sampleTime (n,sampleIndex n t)) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  simpa [sampleTime,sampleIndex,Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp (tendsto_natCast_atTop_atTop (R := ℝ))

def sampleEval (t : ℝ≥0) (a : NoiseSamples) : ℝ :=
  limsup (fun n => a (n,sampleIndex n t)) atTop

theorem measurable_sampleEval : Measurable (Function.uncurry sampleEval) := by
  apply Measurable.limsup
  intro n
  have hm : Measurable (fun q : ℕ × NoiseSamples => q.2 (n,q.1)) :=
    measurable_from_prod_countable_right (fun k => measurable_pi_apply (n,k))
  have hi : Measurable (sampleIndex n) := by unfold sampleIndex; fun_prop
  exact hm.comp ((hi.comp measurable_fst).prodMk measurable_snd)

theorem sampleEval_eq {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    sampleEval t (samplePath w) = w t :=
  (hw.continuousAt.tendsto.comp (sampleTime_tendsto t)).limsup_eq

theorem sampleEval_causal {w w' : ℝ≥0 → ℝ} {s : ℝ≥0} (hw : ∀ t ≤ s, w t = w' t) :
    ∀ t ≤ s, sampleEval t (samplePath w) = sampleEval t (samplePath w') := by
  intro t ht
  unfold sampleEval samplePath
  congr 1
  funext n
  exact hw _ ((sampleTime_le t n).trans ht)

def DrivingData.sampledNoise {d N : ℕ} {Ω : Type*} (D : DrivingData d N Ω)
    (i : Fin N) (w : Ω) (k : Fin d) : NoiseSamples :=
  samplePath (fun t => D.noise i k t w)

def sampledBrownian {d : ℕ} (a : Fin d → NoiseSamples) (t : ℝ) : Space d :=
  WithLp.toLp 2 fun k => sampleEval t.toNNReal (a k)

theorem measurable_sampledBrownian (d : ℕ) :
    Measurable (fun q : ℝ × (Fin d → NoiseSamples) => sampledBrownian q.2 q.1) := by
  have hg : Measurable (fun q : ℝ × (Fin d → NoiseSamples) => fun k : Fin d =>
      sampleEval q.1.toNNReal (q.2 k)) := by
    apply Measurable.of_eval
    intro k
    have ht : Measurable (fun q : ℝ × (Fin d → NoiseSamples) => q.1.toNNReal) :=
      continuous_real_toNNReal.measurable.comp measurable_fst
    have hk : Measurable (fun q : ℝ × (Fin d → NoiseSamples) => q.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact measurable_sampleEval.comp (ht.prodMk hk)
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp hg

theorem DrivingLaw.sampledNoise_aemeasurable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {D : DrivingData d N Ω} {P : Measure Ω} {u : Measure (Space d)} (h : DrivingLaw D P u) (i : Fin N) :
    AEMeasurable (D.sampledNoise i) P :=
  AEMeasurable.of_eval fun k => AEMeasurable.of_eval fun nk =>
    (h.brownian_coordinates i k).aemeasurable (sampleTime nk)

theorem DrivingLaw.sampledBrownian_eq {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {D : DrivingData d N Ω} {P : Measure Ω} {u : Measure (Space d)} (h : DrivingLaw D P u) :
    ∀ᵐ w ∂P, ∀ i t, sampledBrownian (D.sampledNoise i w) t = D.brownian i t w := by
  have hcont : ∀ᵐ w ∂P, ∀ i k, Continuous (fun t => D.noise i k t w) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (h.brownian_coordinates i k).cont
  filter_upwards [hcont] with w hw
  intro i t
  exact congrArg (WithLp.toLp 2) (funext fun k => sampleEval_eq (hw i k) t.toNNReal)

end RBMProof
