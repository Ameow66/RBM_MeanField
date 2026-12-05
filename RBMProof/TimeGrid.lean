module

public import RBMProof.ReferenceSampling

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace RBMProof

theorem primitive_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {F : ℝ → E} {B : ℝ}
    (hi : IntegrableOn F (Ioc a b)) (hb : ∀ t ∈ Ioc a b, ‖F t‖ ≤ B) :
    ‖(∫ t in Ioc a v, F t)-(∫ t in Ioc a u, F t)‖ ≤ B*(v-u) := by
  have hdis : Disjoint (Ioc a u) (Ioc u v) := disjoint_left.2 fun _ h h' => h'.1.not_ge h.2
  have hsu : Ioc a u ⊆ Ioc a b := fun _ h => ⟨h.1,h.2.trans (huv.trans hvb)⟩
  have hsv : Ioc u v ⊆ Ioc a b := fun _ h => ⟨hau.trans_lt h.1,h.2.trans hvb⟩
  rw [← Ioc_union_Ioc_eq_Ioc hau huv,setIntegral_union hdis measurableSet_Ioc (hi.mono_set hsu) (hi.mono_set hsv),
    add_sub_cancel_left]
  have h := norm_integral_le_of_norm_le_const (f := F) (C := B) (μ := volume.restrict (Ioc u v))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hb t (hsv ht)))
  rwa [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le huv] at h

theorem floor_grid {a b m t : ℝ} (hm : 0 < m) (ht : t ∈ Icc a b) :
    ∃ j : Fin (⌊(b-a)*m⌋₊+1), a+(j.val:ℝ)/m ∈ Icc a t ∧ t-(a+(j.val:ℝ)/m) < 1/m := by
  let j := ⌊(t-a)*m⌋₊
  have hj : j ≤ ⌊(b-a)*m⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hm.le)
  have h₁ : (j:ℝ) ≤ (t-a)*m := Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht.1) hm.le)
  have h₂ : (t-a)*m < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hm.le),?_⟩,?_⟩
  · linarith only [(div_le_iff₀ hm).2 h₁]
  · change t-(a+(j:ℝ)/m) < 1/m
    rw [lt_div_iff₀ hm]
    field_simp [hm.ne'] at *
    linarith

theorem all_times_of_grid_tail {Ω I E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype I] [NormedAddCommGroup E] {a b m B θ q : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (good : Set Ω) (F : I → ℝ → Ω → E)
    (full : ∀ᵐ w ∂P, ∀ i : I, ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ‖F i v w-F i u w‖ ≤ B*(v-u))
    (htail : ∀ i (j : Fin (⌊(b-a)*m⌋₊+1)), P.real {w | w ∈ good ∧ θ ≤ ‖F i (a+(j.val:ℝ)/m) w‖} ≤ q) :
    P.real {w | w ∈ good ∧ ∃ i t, t ∈ Icc a b ∧ θ+B/m ≤ ‖F i t w‖} ≤
      ((Fintype.card I:ℝ)*(⌊(b-a)*m⌋₊+1:ℕ))*q := by
  let J := Fin (⌊(b-a)*m⌋₊+1)
  let A (p : I × J) := {w | w ∈ good ∧ θ ≤ ‖F p.1 (a+(p.2.val:ℝ)/m) w‖}
  have hsub : {w | w ∈ good ∧ ∃ i t, t ∈ Icc a b ∧ θ+B/m ≤ ‖F i t w‖} ≤ᵐ[P] ⋃ p, A p := by
    filter_upwards [full] with w hw
    rintro ⟨hg,i,t,ht,hθ⟩
    obtain ⟨j,hj,hgap⟩ := floor_grid hm ht
    let u := a+(j.val:ℝ)/m
    have h := hw i u ⟨hj.1,hj.2.trans ht.2⟩ t ⟨hj.2,ht.2⟩
    refine mem_iUnion.mpr ⟨(i,j),hg,?_⟩
    have hr := norm_sub_norm_le (F i t w) (F i u w)
    have hg' := mul_le_mul_of_nonneg_left hgap.le hB
    change θ ≤ ‖F i u w‖
    change B*(t-u) ≤ B*(1/m) at hg'
    rw [← mul_div_assoc,mul_one] at hg'
    linarith only [hθ,hr,h,hg']
  have hle := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  apply hle.trans (le_trans (measureReal_iUnion_fintype_le A) ?_)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => htail p.1 p.2)).trans_eq
  simp [J,nsmul_eq_mul]

end RBMProof
