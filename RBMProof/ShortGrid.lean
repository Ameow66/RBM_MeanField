module

public import RBMProof.PhysicalRestart
public import RBMProof.BlockIteration

@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset
namespace RBMProof

def blockTime (T δ : ℝ) (j : ℕ) := min T ((j:ℝ)*δ)

theorem block_geometry {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    blockTime T δ 0 = 0 ∧ blockTime T δ ⌈T/δ⌉₊ = T ∧
      ((⌈T/δ⌉₊:ℕ):ℝ)*δ ≤ T+δ ∧
      (∀ j, 0 ≤ blockTime T δ j ∧ blockTime T δ j ≤ T) ∧
      (∀ j, blockTime T δ j ≤ blockTime T δ (j+1) ∧ blockTime T δ (j+1)-blockTime T δ j ≤ δ) ∧
      ∀ j < ⌈T/δ⌉₊, blockTime T δ j = (j:ℝ)*δ := by
  have hend : T ≤ (⌈T/δ⌉₊:ℝ)*δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hcount := Nat.ceil_lt_add_one (div_nonneg hT hδ.le)
  have hcount' := mul_le_mul_of_nonneg_right hcount.le hδ.le
  refine ⟨by simp [blockTime,hT],min_eq_left hend,?_,fun j => ⟨le_min hT (by positivity),min_le_left ..⟩,?_,?_⟩
  · rwa [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at hcount'
  · intro j
    have he : ((j+1:ℕ):ℝ)*δ = (j:ℝ)*δ+δ := by push_cast; ring
    refine ⟨min_le_min_left _ (by rw [he]; linarith),?_⟩
    unfold blockTime
    rw [he]
    rcases le_total T ((j:ℝ)*δ) with hj | hj
    · rw [min_eq_left hj,min_eq_left (by linarith)]; linarith
    · rw [min_eq_right hj]
      linarith only [min_le_right T ((j:ℝ)*δ+δ)]
  · intro j hj
    have hj' : (j:ℝ) < T/δ := (Nat.lt_ceil.mp hj)
    exact min_eq_right ((lt_div_iff₀ hδ).1 hj').le

theorem sum_block_integrals {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) {l : ℝ → ℝ}
    (hi : IntegrableOn l (Ioc 0 T)) (m : ℕ) :
    (∑ j ∈ range m, ∫ r in Ioc (blockTime T δ j) (blockTime T δ (j+1)), l r) =
      ∫ r in Ioc 0 (blockTime T δ m), l r := by
  obtain ⟨hz,_,_,ht,hstep,_⟩ := block_geometry hT hδ
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [sum_range_succ,ih,split_Ioc_integral (ht m).1 (hstep m).1]
    exact hi.mono_set fun _ h => ⟨h.1,h.2.trans (ht _).2⟩

def windowSup {d N : ℕ} (f : ℝ → Fin N → Space d) (a b : ℝ) :=
  sSup {v : ℝ | ∃ t ∈ Icc a b, ∃ i, v = ‖f t i‖}

theorem windowSup_bounds {d N : ℕ} (f : ℝ → Fin N → Space d) {a b M : ℝ}
    (hab : a ≤ b) (i₀ : Fin N) (hm : ∀ t ∈ Icc a b, ∀ i, ‖f t i‖ ≤ M) :
    0 ≤ windowSup f a b ∧ (∀ t ∈ Icc a b, ∀ i, ‖f t i‖ ≤ windowSup f a b) ∧
      ∀ C, (∀ t ∈ Icc a b, ∀ i, ‖f t i‖ ≤ C) → windowSup f a b ≤ C := by
  let A := {v : ℝ | ∃ t ∈ Icc a b, ∃ i, v = ‖f t i‖}
  have hA : A.Nonempty := ⟨‖f a i₀‖,a,⟨le_rfl,hab⟩,i₀,rfl⟩
  have hb : BddAbove A := ⟨M,by rintro _ ⟨t,ht,i,rfl⟩; exact hm t ht i⟩
  have hle t (ht : t ∈ Icc a b) (i : Fin N) : ‖f t i‖ ≤ sSup A := le_csSup hb ⟨t,ht,i,rfl⟩
  exact ⟨(norm_nonneg _).trans (hle a ⟨le_rfl,hab⟩ i₀),hle,fun C hc =>
    csSup_le hA (by rintro _ ⟨t,ht,i,rfl⟩; exact hc t ht i)⟩

end RBMProof
