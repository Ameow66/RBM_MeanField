module

public import RBMProof.ShortGrid

@[expose] public section
noncomputable section
open Set
namespace RBMProof

theorem remove_continuous_barrier {d N : ℕ} (x : ℝ → Fin N → Space d) (i₀ : Fin N)
    {T η E : ℝ} (hT : 0 ≤ T) (hη : 0 < η) (hE : E < η)
    (hc : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 T)) (hzero : ∀ i, x 0 i = 0)
    (hbound : ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, ∀ i, ‖x t i‖ ≤ η) → windowSup x 0 b ≤ E) :
    ∀ t ∈ Icc 0 T, ∀ i, ‖x t i‖ ≤ E := by
  let F (t : ℝ) := ‖x t‖
  have hF : ContinuousOn F (Icc 0 T) := (continuousOn_pi.2 hc).norm
  have hz : F 0 = 0 := by
    have h : x 0 = 0 := funext hzero
    simp [F,h]
  have hcross (t : ℝ) (ht : t ∈ Icc 0 T) (h : η ≤ F t) :
      ∃ s ∈ Icc 0 t, F s = η := by
    apply intermediate_value_Icc ht.1 (hF.mono (Icc_subset_Icc_right ht.2))
    exact ⟨hz.le.trans hη.le,h⟩
  have hall (t : ℝ) (ht : t ∈ Icc 0 T) : F t < η := by
    by_contra! h
    let A : Set (Icc 0 T) := {v | F v = η}
    have hclosed : IsClosed A := isClosed_eq hF.domRestrict continuous_const
    obtain ⟨s,hs,hsη⟩ := hcross t ht h
    have hne : A.Nonempty := ⟨⟨s,hs.1,hs.2.trans ht.2⟩,hsη⟩
    obtain ⟨b,hb,hmin⟩ := hclosed.isCompact.exists_isMinOn hne
      (continuous_subtype_val.continuousOn : ContinuousOn (fun v : Icc 0 T => (v:ℝ)) A)
    have hbη : F b = η := hb
    have hp (v : ℝ) (hv : v ∈ Icc 0 (b:ℝ)) : F v ≤ η := by
      by_contra! hlarge
      obtain ⟨z,hz',he⟩ := hcross v ⟨hv.1,hv.2.trans b.property.2⟩ hlarge.le
      have hsmall : (b:ℝ) ≤ z := hmin (show (⟨z,hz'.1,hz'.2.trans (hv.2.trans b.property.2)⟩ : Icc 0 T) ∈ A from he)
      exact (ne_of_gt hlarge) ((congrArg F (le_antisymm hv.2 (hsmall.trans hz'.2))).trans hbη)
    have hp' v (hv : v ∈ Icc 0 (b:ℝ)) (i : Fin N) : ‖x v i‖ ≤ η := (norm_le_pi_norm _ i).trans (hp v hv)
    have hbounds := windowSup_bounds x b.property.1 i₀ hp'
    have hend := hbound b b.property hp'
    have hmax : F b ≤ E := (pi_norm_le_iff_of_nonneg (hbounds.1.trans hend)).2
      (fun i => (hbounds.2.1 b ⟨b.property.1,le_rfl⟩ i).trans hend)
    exact (not_le_of_gt hE) (hbη ▸ hmax)
  have hp t (ht : t ∈ Icc 0 T) (i : Fin N) : ‖x t i‖ ≤ η := (norm_le_pi_norm _ i).trans (hall t ht).le
  have hb := hbound T ⟨hT,le_rfl⟩ hp
  exact fun t ht i => ((windowSup_bounds x hT i₀ hp).2.1 t ht i).trans hb

end RBMProof
