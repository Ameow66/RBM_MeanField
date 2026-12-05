module

public import RBMProof.ReferenceBlock

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}
local instance blockPermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

def SequenceData.restartCentered (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (g : Space (n+1) → ℝ) (i j : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let Z := (S.system k).inputs.futureNoise s
  centeredPartner ((S.P k).map (Z j)) (S.restartDifference k s i j g)
    (t,(S.restartStarts k s w,Z i w),Z j w)

def SequenceData.restartBatchError (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (g : Space (n+1) → ℝ) (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) :=
  letI := S.measurableSpace k
  let sys := S.system k
  batchScalar sys.layout (sys.inputs.shuffle ⌊t/S.τ k⌋₊ w) i (fun j => S.restartCentered k s g i j t w)

theorem SequenceData.restartCentered_bounds (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    {g : Space (n+1) → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ a, |g a| ≤ B)
    (i j : Fin (S.N k)) (w : S.Ω k) :
    Measurable (fun t => S.restartCentered k s g i j t w) ∧ (∀ t, |S.restartCentered k s g i j t w| ≤ 4*B) := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  let Z := (S.system k).inputs.futureNoise s
  let Q := (S.P k).map (Z j)
  let _ : IsProbabilityMeasure Q := (hasLaw_map ((S.system k).law.futureNoise_aemeasurable s j)).isProbabilityMeasure_iff.1 inferInstance
  let A := (S.restartStarts k s w,Z i w)
  let f := S.restartDifference k s i j g
  have hm := S.measurable_restartDifference hK k s i j hg
  refine ⟨(measurable_centeredPartner Q hm).comp (measurable_id.prodMk measurable_const),?_⟩
  intro t
  have hsize (z : Fin (n+1) → NoiseSamples) : |f (t,A,z)| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul _).symm)
  have h := (centered_moments Q (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    hsize).1 (Z j w)
  exact h.trans_eq (by ring)

theorem SequenceData.restart_force_block_tail (hn : 1 ≤ n) (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ k (s : ℝ≥0) {a b m δ η : ℝ},
    0 < δ → δ ≤ a-s → a ≤ b → b ≤ T → b-s ≤ H → 0 < m → 0 < η → η ≤ 1 →
    ∀ θ : Space (n+1) → ℝ, Measurable θ → (∀ z, ‖θ z‖ ≤ 1) →
    ∀ g : Space (n+1) → ℝ, Measurable g → (∀ z, |g z| ≤ ‖S.χ.nearForce K η θ z‖) →
    ∀ {bound x : ℝ}, 0 < bound → 0 < x →
    letI := S.measurableSpace k
    let V := C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)
    let κ := 2*sqrt ((V*bound*T)*x)+(B/η^n*bound)*x+(B/η^n)/m
    (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ∃ i t, t ∈ Icc a b ∧
      κ ≤ |∫ v in Ioc a t, S.restartBatchError k s g i v w|} ≤
      ((S.N k:ℝ)*(⌊(b-a)*m⌋₊+1:ℕ))*(2*exp (-x)) := by
  obtain ⟨H,hH,B,hB,C,hC,hend⟩ := S.restart_force_endpoint hn hK hσ
  obtain ⟨A,hA,hAB⟩ := hK.uniform_force_size S.χ
  let L := max B (4*A)
  have hL : 0 < L := hB.trans_le (le_max_left ..)
  refine ⟨H,hH,L,hL,C,hC,?_⟩
  intro k s a b m δ η hδ hlag hab hbT hlen hm hη hη' θ hmθ hθ g hg hsize bound x hbound hx
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let V := C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)
  let F (i : Fin (S.N k)) (t : ℝ) (w : S.Ω k) := ∫ v in Ioc a t, S.restartBatchError k s g i v w
  have ha : (s:ℝ) ≤ a := by linarith
  have hs : (s:ℝ) ≤ T := ha.trans (hab.trans hbT)
  have hp := pow_pos hη n
  have hgb (z : Space (n+1)) : |g z| ≤ A/η^n := (hsize z).trans (by
    rw [Mollifier.nearForce,norm_smul]; simpa using mul_le_mul (hθ z) (hAB η hη z) (norm_nonneg _) zero_le_one)
  have hcen i j w := S.restartCentered_bounds hK k s hg hgb i j w
  have hcb (i j : Fin (S.N k)) w t : |S.restartCentered k s g i j t w| ≤ L/η^n :=
    ((hcen i j w).2 t).trans ((show 4*(A/η^n) = (4*A)/η^n by ring).le.trans
      (div_le_div_of_nonneg_right (le_max_right ..) hp.le))
  have hI i w : IntegrableOn (fun t => S.restartBatchError k s g i t w) (Ioc a b) := by
    apply (integrableOn_const (C := L/η^n) measure_Ioc_lt_top.ne).mono'
      (measurable_batchScalar_schedule sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) i
        (fun j => (hcen i j w).1)).aestronglyMeasurable
    exact ae_of_all _ fun t => batchScalar_bound sys.layout (S.admissible k).1 _ i (fun j _ => hcb i j w t)
  have hinc (w : S.Ω k) (i : Fin (S.N k)) u (hu : u ∈ Icc a b) v (hv : v ∈ Icc u b) :
      ‖F i v w-F i u w‖ ≤ (L/η^n)*(v-u) := primitive_increment hu.1 hv.1 hv.2 (hI i w)
    (fun t _ => batchScalar_bound sys.layout (S.admissible k).1 _ i (fun j _ => hcb i j w t))
  have hh := all_times_of_grid_tail (P := S.P k) hm (div_nonneg hL.le hp.le) (S.occupationGood k bound)
    F (ae_of_all _ hinc) (θ := 2*sqrt ((V*bound*T)*x)+(L/η^n*bound)*x) (q := 2*exp (-x))
  simp only [Fintype.card_fin] at hh
  apply hh
  intro i j
  let t := a+(j.val:ℝ)/m
  have hle : (j.val:ℝ) ≤ (b-a)*m := (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans
    (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hm.le))
  have ht : t ≤ b := by dsimp [t]; linarith only [(div_le_iff₀ hm).2 hle]
  have hsub : Ioc a t ⊆ Ioc 0 T := fun _ h => ⟨(s.coe_nonneg.trans ha).trans_lt h.1,h.2.trans (ht.trans hbT)⟩
  have htail := hend k i s hs hδ hη hη' (J := Ioc a t) measurableSet_Ioc
    (fun v hv => ⟨hlag.trans (sub_le_sub_right hv.2.1.le _),(sub_le_sub_right (hv.2.2.trans ht) _).trans hlen⟩)
    θ hmθ hθ g hg hsize hbound hx
  apply le_trans _ htail
  apply measureReal_mono _ (measure_ne_top (S.P k) _)
  rintro w ⟨hw,hw'⟩
  refine ⟨hw i,?_⟩
  have he := batchScalar_integral sys.layout (fun r => sys.inputs.shuffle r w) (S.τ k) T i measurableSet_Ioc hsub
    (fun j => (hcen i j w).1) (fun j t => hcb i j w t)
  change _ ≤ |F i t w| at hw'
  change F i t w = _ at he
  exact ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left B (4*A)) hp.le) hbound.le) hx.le)).trans hw').trans_eq (congrArg abs he)

end RBMProof
