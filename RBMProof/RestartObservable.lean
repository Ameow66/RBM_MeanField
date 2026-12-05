module

public import RBMProof.RestartSampling
public import RBMProof.RestartConditionalMean

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
open scoped NNReal
namespace RBMProof

local instance observablePermSpace (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

theorem CriticalBounds.uniform_force_size {n : ℕ} {K : Space (n+1) → Space (n+1)}
    (hK : CriticalBounds n K) (χ : Mollifier (n+1)) :
    ∃ B > (0:ℝ), ∀ η > 0, ∀ z, ‖χ.force K η z‖ ≤ B/η^n := by
  obtain ⟨C,hC,h⟩ := hK.mollified_envelopes χ (c := 0) le_rfl
  refine ⟨C+1,by linarith,?_⟩
  intro η hη z
  apply (le_div_iff₀ (pow_pos hη _)).2
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le (le_add_of_nonneg_right (norm_nonneg z)) n)
    (norm_nonneg _)).trans
  exact (h η hη z z z (by simp) (by simp)).1.trans (by linarith)

theorem forceSecondScale_nonneg (n : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) : 0 ≤ forceSecondScale n η := by
  unfold forceSecondScale
  split
  · exact sub_nonneg.mpr (Real.log_le_log hη (by linarith))
  · positivity

theorem square_difference_moment {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V]
    {Q : Measure E} {F G : E → V} {f g : E → ℝ} {M : ℝ}
    (hf : ∀ z, |f z| ≤ ‖F z‖) (hg : ∀ z, |g z| ≤ ‖G z‖)
    (hF : Integrable (fun z => ‖F z‖^2) Q) (hG : Integrable (fun z => ‖G z‖^2) Q)
    (hp : (∫ z, ‖F z‖^2 ∂Q) ≤ M) (hq : (∫ z, ‖G z‖^2 ∂Q) ≤ M) :
    (∫ z, (f z-g z)^2 ∂Q) ≤ 4*M := by
  have hi : Integrable (fun z => 2*(‖F z‖^2+‖G z‖^2)) Q := (hF.add hG).const_mul 2
  have hh := integral_mono_of_nonneg (ae_of_all Q (fun z => sq_nonneg (f z-g z))) hi (ae_of_all Q fun z => by
    change (f z-g z)^2 ≤ 2*(‖F z‖^2+‖G z‖^2)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁,h₂,sq_nonneg (f z+g z)])
  rw [integral_const_mul,integral_add hF hG] at hh
  linarith

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.restartDifference (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) (s : ℝ≥0)
    (i j : Fin (S.N k)) (g : Space (n+1) → ℝ)
    (q : ℝ × (TaggedStarts (n+1) (S.N k) × (Fin (n+1) → NoiseSamples))) : ℝ :=
  let a := q.2.1
  let Y := S.referenceMap k s q.1
  g (Y (a.1.1.1 i,a.2)-Y (a.1.1.1 j,q.2.2)) -
  g (Y (a.1.1.2 i,a.2)-Y (a.1.1.2 j,q.2.2))

theorem SequenceData.measurable_restartDifference (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T)
    (k : ℕ) (s : ℝ≥0) (i j : Fin (S.N k)) {g : Space (n+1) → ℝ} (hg : Measurable g) :
    Measurable (S.restartDifference k s i j g) := by
  have hY := S.measurable_referenceMap hK k s
  unfold SequenceData.restartDifference
  exact (hg.comp ((hY.comp (measurable_fst.prodMk (by fun_prop))).sub
    (hY.comp (measurable_fst.prodMk (by fun_prop))))).sub
    (hg.comp ((hY.comp (measurable_fst.prodMk (by fun_prop))).sub (hY.comp (measurable_fst.prodMk (by fun_prop)))))

theorem SequenceData.restart_force_endpoint {n : ℕ} (hn : 1 ≤ n) {K : Space (n+1) → Space (n+1)}
    {ρ ν β σ T : ℝ} (hK : CriticalBounds n K) (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ k (i : Fin (S.N k)) (s : ℝ≥0), (s:ℝ) ≤ T →
    ∀ {δ η : ℝ}, 0 < δ → 0 < η → η ≤ 1 → ∀ {J : Set ℝ}, MeasurableSet J →
    (∀ t ∈ Ioc 0 T ∩ J, δ ≤ t-s ∧ t-s ≤ H) →
    ∀ (θ : Space (n+1) → ℝ), Measurable θ → (∀ z, ‖θ z‖ ≤ 1) →
    ∀ (g : Space (n+1) → ℝ), Measurable g → (∀ z, |g z| ≤ ‖S.χ.nearForce K η θ z‖) →
    ∀ {bound x : ℝ}, 0 < bound → 0 < x →
    letI := S.measurableSpace k
    let sys := S.system k
    let Z := sys.inputs.futureNoise s
    let Q := fun j : ↥(Finset.univ.erase i) => (S.P k).map (Z j)
    let f := fun j : ↥(Finset.univ.erase i) => centeredPartner (Q j) (S.restartDifference k s i j g)
    let Hdata := fun w => (S.restartStarts k s w,Z i w)
    let V := C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)
    (S.P k).real {w | (∀ j : ↥(Finset.univ.erase i), occupation sys.layout sys.inputs T (S.τ k) i j w ≤ bound) ∧
      2*sqrt ((V*bound*T)*x)+(B/η^n*bound)*x ≤ |endpointSum sys.layout (fun a => a.1.2)
        T (S.τ k) i J f (Hdata w,fun j => Z j w)|} ≤ 2*exp (-x) := by
  obtain ⟨H,hH,C,hC,hM⟩ := S.restart_force_moment hn hK hσ
  obtain ⟨B,hB,hb⟩ := hK.uniform_force_size S.χ
  let D := 2*(4*Real.pi*σ)^(-((n+1:ℕ):ℝ)/2)*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C' := 4*C*(1+D)+1
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨H,hH,4*B,by positivity,C',hC',?_⟩
  intro k i s hs δ η hδ hη hη' J hJ hlag θ hmθ hθ g hmg hg bound x hbound hx
  let _ := S.measurableSpace k
  let V := C'*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)
  let b := 2*(B/η^n)
  have hscale := forceSecondScale_nonneg n hη hη'
  have hV : 0 < V := by dsimp only [V]; positivity
  have hsize z : |g z| ≤ B/η^n := (hg z).trans (by
    rw [Mollifier.nearForce,norm_smul]; simpa using mul_le_mul (hθ z) (hb η hη z) (norm_nonneg _) zero_le_one)
  have hsz (j : ↥(Finset.univ.erase i)) t a z : |S.restartDifference k s i j g (t,a,z)| ≤ b := by
    unfold SequenceData.restartDifference
    exact (abs_sub _ _).trans ((add_le_add (hsize _) (hsize _)).trans_eq (two_mul _).symm)
  have hvar (j : ↥(Finset.univ.erase i)) (t : ℝ) (ht : t ∈ Ioc 0 T ∩ J) (a : TaggedStarts (n+1) (S.N k)) :
      (∫ z, (S.restartDifference k s i j g (t,a,z))^2 ∂(S.P k).map ((S.system k).inputs.futureNoise s j)) ≤ V := by
    let t' := NNReal.mk t ht.1.1.le
    have hh := hδ.trans_le (hlag t ht).1
    have hst : s < t' := (show (s:ℝ) < t from sub_pos.mp hh)
    let Y := S.referenceMap k s t
    let F := S.χ.nearForce K η θ
    let a₁ := Y (a.1.1.1 i,a.2)
    let a₂ := Y (a.1.1.2 i,a.2)
    have hp := hM k j s t' hst (hlag t ht).2 hη hη' θ hmθ hθ (a.1.1.1 j) a₁
    have hq := hM k j s t' hst (hlag t ht).2 hη hη' θ hmθ hθ (a.1.1.2 j) a₂
    apply (square_difference_moment (fun z => hg (a₁-Y (a.1.1.1 j,z))) (fun z => hg (a₂-Y (a.1.1.2 j,z)))
      hp.1 hq.1 hp.2 hq.2).trans
    let q := -((n+1:ℕ):ℝ)/2
    have hr := Real.rpow_le_rpow_of_nonpos hδ (hlag t ht).1
      (show q ≤ 0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
    have hpos := Real.rpow_nonneg hδ.le q
    change 4*(C*(1+(2*(4*Real.pi*σ)^q*(t-s)^q*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1)))*forceSecondScale n η)) ≤ _
    have he : 2*(4*Real.pi*σ)^q*(t-s)^q*((n+1:ℝ)*volume.real (ball (0:Space (n+1)) 1)) = D*(t-s)^q := by dsimp only [D,q]; ring
    rw [he]
    change _ ≤ (4*C*(1+D)+1)*(1+δ^q*forceSecondScale n η)
    have hr' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hD) hscale) hC
    nlinarith only [hr',mul_nonneg hC hD,mul_nonneg hpos hscale,mul_nonneg hC (mul_nonneg hpos hscale)]
  have h := S.restart_endpoint_tail hK k hs i hJ (fun j => S.restartDifference k s i j g)
    (fun j => S.measurable_restartDifference hK k s i j hmg) (show 0 < b by dsimp [b]; positivity)
    hV hbound hx hsz hvar
  simpa only [show 2*b = (4*B)/η^n by dsimp only [b]; ring] using h

end RBMProof
