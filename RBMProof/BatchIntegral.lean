module

public import RBMProof.TimeGrid

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RBMProof

variable {d N p : ℕ}

def batchScalar (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N) (f : Fin N → ℝ) :=
  ((p-1:ℕ):ℝ)⁻¹ * ∑ j ∈ b.partners π i, f j

theorem batchScalar_indicator (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N) (f : Fin N → ℝ) :
    batchScalar b π i f = ∑ j : ↥(Finset.univ.erase i), ((p-1:ℕ):ℝ)⁻¹*(b.partnerIndicator i j π * f j) := by
  classical
  rw [batchScalar,← Finset.mul_sum]
  congr 1
  change _ = ∑ j ∈ (Finset.univ.erase i).attach, b.partnerIndicator i j π*f j
  rw [Finset.sum_attach (Finset.univ.erase i) (fun j => b.partnerIndicator i j π*f j)]
  have he : (Finset.univ.erase i).filter (fun j => j ∈ b.partners π i) = b.partners π i := by
    ext j
    by_cases hj : j=i
    · subst j; simp
    · simp [hj]
  simp only [Batches.partnerIndicator,ite_mul,one_mul,zero_mul,← Finset.sum_filter,he]

theorem batchScalar_bound (b : Batches N p) (hp : 2 ≤ p) (π : Equiv.Perm (Fin N)) (i : Fin N)
    {f : Fin N → ℝ} {B : ℝ} (hb : ∀ j ∈ b.partners π i, |f j| ≤ B) :
    |batchScalar b π i f| ≤ B := by
  have hp' : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [batchScalar,abs_mul,abs_of_pos (inv_pos.mpr hp'),← div_eq_inv_mul,div_le_iff₀ hp']
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hb).trans_eq (by simp [mul_comm]))

theorem batchScalar_sub (b : Batches N p) (π : Equiv.Perm (Fin N)) (i : Fin N) (f g : Fin N → ℝ) :
    batchScalar b π i (fun j => f j-g j) = batchScalar b π i f-batchScalar b π i g := by
  simp only [batchScalar,Finset.sum_sub_distrib,mul_sub]

theorem batchScalar_const (b : Batches N p) (hp : 2 ≤ p) (π : Equiv.Perm (Fin N)) (i : Fin N) (x : ℝ) :
    batchScalar b π i (fun _ => x) = x := by
  have h : ((p-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  simp [batchScalar,nsmul_eq_mul,h]

theorem measurable_batchScalar_schedule (b : Batches N p) (π : ℕ → Equiv.Perm (Fin N)) (τ : ℝ) (i : Fin N)
    {f : Fin N → ℝ → ℝ} (hm : ∀ j, Measurable (f j)) :
    Measurable (fun t : ℝ => batchScalar b (π ⌊t/τ⌋₊) i (fun j => f j t)) := by
  have h : Measurable (fun q : ℝ × ℕ => batchScalar b (π q.2) i (fun j => f j q.1)) := by
    apply measurable_from_prod_countable_left
    intro r
    exact (Finset.measurable_fun_sum (b.partners (π r) i) (fun j _ => hm j)).const_mul (((p-1:ℕ):ℝ)⁻¹)
  exact h.comp (measurable_id.prodMk ((measurable_id.div_const τ).nat_floor))

theorem batchScalar_integral (b : Batches N p) (π : ℕ → Equiv.Perm (Fin N)) (τ T : ℝ) (i : Fin N)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioc 0 T) {f : Fin N → ℝ → ℝ} {B : ℝ}
    (hm : ∀ j, Measurable (f j)) (hb : ∀ j t, |f j t| ≤ B) :
    (∫ t in J, batchScalar b (π ⌊t/τ⌋₊) i (fun j => f j t)) =
      ∑ j : ↥(Finset.univ.erase i), ((p-1:ℕ):ℝ)⁻¹*(∫ t in Ioc 0 T,
        J.indicator (fun t : ℝ => b.partnerIndicator i j (π ⌊t/τ⌋₊)*f j t) t) := by
  classical
  let g (j : Fin N) (t : ℝ) := b.partnerIndicator i j (π ⌊t/τ⌋₊)*f j t
  have hmg (j : Fin N) : Measurable (g j) :=
    ((measurable_of_countable (fun r => b.partnerIndicator i j (π r))).comp
      ((measurable_id.div_const τ).nat_floor)).mul (hm j)
  have hi (j : Fin N) : IntegrableOn (g j) J := by
    apply ((integrableOn_const (C := B) (s := Ioc 0 T) measure_Ioc_lt_top.ne).mono_set hsub).mono'
      (hmg j).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    dsimp only [g,Batches.partnerIndicator]
    split
    · simpa using hb j t
    · simpa using (abs_nonneg (f j t)).trans (hb j t)
  simp_rw [batchScalar_indicator]
  rw [integral_finsetSum _ (fun (j : ↥(Finset.univ.erase i)) _ => (hi j).const_mul (((p-1:ℕ):ℝ)⁻¹))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_indicator hJ,Measure.restrict_restrict hJ,inter_eq_left.mpr hsub]

theorem sampledIntegral_eq_batch {Ω : Type*} (b : Batches N p) (D : DrivingData d N Ω) (T τ : ℝ)
    (Y : Paths d N Ω) (i : Fin N) {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioc 0 T)
    {g : ℝ × (Space d × Space d) → ℝ} (hm : Measurable g) {B : ℝ} (hb : ∀ t a z, |g (t,a,z)| ≤ B)
    (w : Ω) (hY : ∀ j, Measurable (fun t => Y t w j)) :
    sampledIntegral b D T τ Y i J g w =
      ∫ t in J, batchScalar b (D.shuffle ⌊t/τ⌋₊ w) i (fun j => g (t,Y t w i,Y t w j)) :=
  (batchScalar_integral b (fun r => D.shuffle r w) τ T i hJ hsub
    (fun j => hm.comp (measurable_id.prodMk ((hY i).prodMk (hY j)))) (fun _ t => hb t _ _)).symm

end RBMProof
