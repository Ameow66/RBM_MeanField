import RBMProof

open RBMProof MeasureTheory Set Filter
noncomputable section
namespace PaperC1

private theorem reaches_iff_sup {N d : ℕ} (i₀ : Fin N) {T a : ℝ} (hT : 0 ≤ T)
    (x : ℝ → Fin N → Space d) (hc : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 T)) :
    (a ≤ sSup {v : ℝ | ∃ t ∈ Icc 0 T, ∃ i, v = ‖x t i‖}) ↔
      ∃ t ∈ Icc 0 T, ∃ i, a ≤ ‖x t i‖ := by
  classical
  choose t ht hmax using fun i => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hc i).norm
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖x (t i) i‖) ⟨i₀,Finset.mem_univ _⟩
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin N) : ‖x s i‖ ≤ ‖x (t j) j‖ :=
    ((hmax i) hs).trans (hj i (Finset.mem_univ _))
  have hg : IsGreatest {v : ℝ | ∃ s ∈ Icc 0 T, ∃ i, v = ‖x s i‖} ‖x (t j) j‖ :=
    ⟨⟨t j,ht j,j,rfl⟩,by rintro _ ⟨s,hs,i,rfl⟩; exact hb s hs i⟩
  rw [hg.csSup_eq]
  exact ⟨fun h => ⟨t j,ht j,j,h⟩,by rintro ⟨s,hs,i,hi⟩; exact hi.trans (hb s hs i)⟩

theorem paper_C1 (d : ℕ) (hd : 2 ≤ d) (κ m ρ ν β α σ T : ℝ) (hm : m = 0 ∨ m = 1)
    (hσ : 0 < σ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hβ' : β < min 1 (ρ+ν)/(d:ℝ))
    (hα : 0 < α) (hα' : α < (min 1 (ρ+ν)-((d:ℝ)-2)*β)/2)
    (S : SequenceData d (fun x => κ • integratedHeatGradient (d-1) m x) ρ ν β σ T)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0:ℝ), ∃ N₀ : ℕ, ∀ k, N₀ ≤ S.N k →
      letI := S.measurableSpace k
      (S.P k).real {w | (S.N k:ℝ)^(-α) ≤
        sSup {v : ℝ | ∃ t ∈ Icc 0 T, ∃ i : Fin (S.N k),
          v = ‖(S.system k).particle t w i - (S.system k).reference t w i‖}} ≤
        C * (S.N k:ℝ)^(-γ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 1 ≤ n := by omega
  have hcut : β < min 1 (ρ+ν)/((n:ℝ)+1) := by simpa only [Nat.cast_succ] using hβ'
  have hrate : α < (min 1 (ρ+ν)-((n:ℝ)-1)*β)/2 := by
    rw [Nat.cast_succ,show (n:ℝ)+1-2 = (n:ℝ)-1 by ring] at hα'
    exact hα'
  have helliptic : CriticalRate n (fun x => κ • integratedHeatGradient n m x) := by
    rcases hm with rfl | rfl
    · exact (critical_rbm n hn κ).1
    · exact (critical_rbm n hn κ).2
  obtain ⟨C,hC,h⟩ := helliptic ρ ν β α σ T hσ hT hρ hρ₁ hν hβ hcut hα hrate S γ hγ
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 h
  refine ⟨C,hC,(∑ j ∈ Finset.range k₀, S.N j)+1,?_⟩
  intro k hk
  have hlarge : k₀ ≤ k := by
    by_contra! hsmall
    have hsum : S.N k ≤ ∑ j ∈ Finset.range k₀, S.N j :=
      Finset.single_le_sum (f := S.N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hsmall)
    omega
  let _ := S.measurableSpace k
  let sys := S.system k
  let i₀ : Fin (S.N k) := ⟨0,by have hadm := S.admissible k; omega⟩
  have heq : {w | (S.N k:ℝ)^(-α) ≤ sSup {v : ℝ | ∃ t ∈ Icc 0 T, ∃ i,
      v = ‖sys.particle t w i-sys.reference t w i‖}} =ᵐ[S.P k] hitEvent S α k := by
    filter_upwards [sys.continuous_paths] with w hw
    exact reaches_iff_sup i₀ hT.le (fun t i => sys.particle t w i-sys.reference t w i)
      (fun i => (hw i).1.sub (hw i).2)
  exact (congrArg ENNReal.toReal (measure_congr heq)).le.trans (hk₀ k hlarge)

#print axioms PaperC1.paper_C1
end PaperC1
