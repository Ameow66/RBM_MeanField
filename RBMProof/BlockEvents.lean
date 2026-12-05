module

public import RBMProof.RestartBlock
public import RBMProof.ShortGrid

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

theorem finite_failure {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Fintype I]
    {good : Set Ω} (ok : I → Ω → Prop) {q : ℝ} (h : ∀ i, P.real {w | w ∈ good ∧ ¬ok i w} ≤ q) :
    P.real {w | w ∈ good ∧ ¬∀ i, ok i w} ≤ (Fintype.card I:ℝ)*q := by
  classical
  let A (i : I) := {w | w ∈ good ∧ ¬ok i w}
  have hsub : {w | w ∈ good ∧ ¬∀ i, ok i w} ⊆ ⋃ i, A i := by
    rintro w ⟨hw,hbad⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp hbad
    exact mem_iUnion.mpr ⟨i,hw,hi⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp [nsmul_eq_mul])))

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

def SequenceData.referenceAccurate (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    (g : Space (n+1) → ℝ) (δ ε : ℝ) (w : S.Ω k) : Prop :=
  ∀ r < ⌈T/δ⌉₊, ∀ i t, t ∈ Icc (blockTime T δ r) (blockTime T δ (r+1)) →
    |∫ v in Ioc (blockTime T δ r) t, S.referenceBatchError k g i v w| ≤ ε

def SequenceData.restartAccurate (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ)
    (g : Space (n+1) → ℝ) (δ ε : ℝ) (w : S.Ω k) : Prop :=
  ∀ r : ℕ, r+1 < ⌈T/δ⌉₊ → ∀ i t, t ∈ Icc (blockTime T δ (r+1)) (blockTime T δ (r+2)) →
    |∫ v in Ioc (blockTime T δ (r+1)) t, S.restartBatchError k (blockTime T δ r).toNNReal g i v w| ≤ ε

def blockTailFactor (N : ℕ) (T δ m x : ℝ) :=
  (⌈T/δ⌉₊:ℝ)*(((N:ℝ)*(⌊T*m⌋₊+1:ℕ))*(2*exp (-x)))

theorem SequenceData.all_reference_blocks (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (k : ℕ) {g : Space (n+1) → ℝ} (hg : Measurable g)
    {δ m B V bound x ε : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hB : 0 < B) (hV : 0 < V)
    (hbound : 0 < bound) (hx : 0 < x) (hb : ∀ z, |g z| ≤ B)
    (hv : letI := S.measurableSpace k
      ∀ t ∈ Icc 0 T, ∀ z, (∫ y, (S.system k).density t y*(g (z-y))^2) ≤ V)
    (he : 2*sqrt ((V*bound*T)*x)+(2*B*bound)*x+2*B/m ≤ ε) :
    letI := S.measurableSpace k
    (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ¬S.referenceAccurate k g δ ε w} ≤
      blockTailFactor (S.N k) T δ m x := by
  let _ := S.measurableSpace k
  let _ := S.probability k
  have hT := (S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2
  obtain ⟨_,_,_,ht,hstep,_⟩ := block_geometry hT.le hδ
  let ok (r : Fin ⌈T/δ⌉₊) (w : S.Ω k) := ∀ i t, t ∈ Icc (blockTime T δ r) (blockTime T δ (r.val+1)) →
    |∫ v in Ioc (blockTime T δ r) t, S.referenceBatchError k g i v w| ≤ ε
  let q := ((S.N k:ℝ)*(⌊T*m⌋₊+1:ℕ))*(2*exp (-x))
  have hf (r : Fin ⌈T/δ⌉₊) : (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ¬ok r w} ≤ q := by
    let a := blockTime T δ r
    let b := blockTime T δ (r.val+1)
    have h₁ := S.reference_block_tail hK k hg (ht r).1 (hstep r).1 (ht (r.val+1)).2 hm hB hV hbound hx hb
      (fun t h => hv t ⟨(ht r).1.trans h.1.le,h.2.trans (ht _).2⟩)
    refine le_trans ?_ (le_trans h₁ ?_)
    · apply measureReal_mono _ (measure_ne_top (S.P k) _)
      rintro w ⟨hw,hbad⟩
      unfold ok at hbad
      push Not at hbad
      obtain ⟨i,t,ht,hbad⟩ := hbad
      exact ⟨hw,i,t,ht,he.trans hbad.le⟩
    · have hsize : (b-a)*m ≤ T*m := mul_le_mul_of_nonneg_right (by dsimp only [a,b]; linarith [(ht r).1,(ht (r.val+1)).2]) hm.le
      have hgrid := Nat.succ_le_succ (Nat.floor_mono hsize)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgrid) (Nat.cast_nonneg _)) (by positivity)
  have h := finite_failure ok hf
  simp only [Fintype.card_fin] at h
  apply le_trans _ h
  apply measureReal_mono _ (measure_ne_top (S.P k) _)
  rintro w ⟨hgood,hbad⟩
  exact ⟨hgood,fun hall => hbad (fun r hr => hall ⟨r,hr⟩)⟩

theorem SequenceData.all_restart_blocks (hn : 1 ≤ n) (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ k {δ η m : ℝ}, 0 < δ → 2*δ ≤ H →
      0 < η → η ≤ 1 → 0 < m → ∀ θ : Space (n+1) → ℝ, Measurable θ → (∀ z, ‖θ z‖ ≤ 1) →
      ∀ g : Space (n+1) → ℝ, Measurable g → (∀ z, |g z| ≤ ‖S.χ.nearForce K η θ z‖) →
      ∀ {bound x ε : ℝ}, 0 < bound → 0 < x →
      let V := C*(1+δ^(-((n+1:ℕ):ℝ)/2)*forceSecondScale n η)
      2*sqrt ((V*bound*T)*x)+(B/η^n*bound)*x+(B/η^n)/m ≤ ε →
      letI := S.measurableSpace k
      (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ¬S.restartAccurate k g δ ε w} ≤
        blockTailFactor (S.N k) T δ m x := by
  obtain ⟨H,hH,B,hB,C,hC,h⟩ := S.restart_force_block_tail hn hK hσ
  refine ⟨H,hH,B,hB,C,hC,?_⟩
  intro k δ η m hδ hlen hη hη' hm θ hmθ hθ g hg hsize bound x ε hbound hx
  dsimp only
  intro he
  let _ := S.measurableSpace k
  let _ := S.probability k
  have hT := (S.admissible k).2.2.2.1.trans (S.admissible k).2.2.2.2
  obtain ⟨_,_,_,ht,hstep,hbefore⟩ := block_geometry hT.le hδ
  let ok (r : Fin ⌈T/δ⌉₊) (w : S.Ω k) := r.val+1 < ⌈T/δ⌉₊ → ∀ i t,
    t ∈ Icc (blockTime T δ (r.val+1)) (blockTime T δ (r.val+2)) →
    |∫ v in Ioc (blockTime T δ (r.val+1)) t, S.restartBatchError k (blockTime T δ r).toNNReal g i v w| ≤ ε
  let q := ((S.N k:ℝ)*(⌊T*m⌋₊+1:ℕ))*(2*exp (-x))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hf (r : Fin ⌈T/δ⌉₊) : (S.P k).real {w | w ∈ S.occupationGood k bound ∧ ¬ok r w} ≤ q := by
    by_cases hr : r.val+1 < ⌈T/δ⌉₊
    · let s := (blockTime T δ r).toNNReal
      let a := blockTime T δ (r.val+1)
      let b := blockTime T δ (r.val+2)
      have hs : (s:ℝ) = blockTime T δ r := by simp [s,Real.toNNReal_of_nonneg (ht r).1]
      have hlag : δ ≤ a-s := by dsimp only [a]; rw [hs,hbefore _ hr,hbefore _ r.isLt,Nat.cast_succ]; linarith
      have hh : b-s ≤ H := by rw [hs]; dsimp only [b]; linarith [(hstep r).2,(hstep (r.val+1)).2]
      have h₁ := h k s hδ hlag (hstep (r.val+1)).1 (ht (r.val+2)).2 hh hm hη hη' θ hmθ hθ g hg hsize hbound hx
      refine le_trans ?_ (le_trans h₁ ?_)
      · apply measureReal_mono _ (measure_ne_top (S.P k) _)
        rintro w ⟨hw,hbad⟩
        unfold ok at hbad
        push Not at hbad
        obtain ⟨_,i,t,ht,hbad⟩ := hbad
        exact ⟨hw,i,t,ht,he.trans hbad.le⟩
      · have hsize : (b-a)*m ≤ T*m := mul_le_mul_of_nonneg_right (by dsimp only [a,b]; linarith [(ht (r.val+1)).1,(ht (r.val+2)).2]) hm.le
        have hgrid := Nat.succ_le_succ (Nat.floor_mono hsize)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgrid) (Nat.cast_nonneg _)) (by positivity)
    · simpa [ok,hr] using hq
  have h' := finite_failure ok hf
  simp only [Fintype.card_fin] at h'
  apply le_trans _ h'
  apply measureReal_mono _ (measure_ne_top (S.P k) _)
  rintro w ⟨hw,hbad⟩
  exact ⟨hw,fun hall => hbad (fun r hr => hall ⟨r,by omega⟩ hr)⟩

end RBMProof
