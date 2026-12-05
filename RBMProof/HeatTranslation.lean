module

public import RBMProof.Statement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace RBMProof

private def bell {d : ℕ} (x : Space d) := exp (-‖x‖^2)
private def first {d : ℕ} (x : Space d) := bell x • x
private def envelope {d : ℕ} (x : Space d) := (2+3*‖x‖+2*‖x‖^2)*bell x

private theorem envelope_nonneg {d : ℕ} (x : Space d) : 0 ≤ envelope x := by
  dsimp [envelope,bell]; positivity

private theorem bell_moment (n k : ℕ) :
    Integrable (fun x : Space (n+1) => ‖x‖^k * bell x) := by
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := finrank_euclideanSpace_fin
  apply (integrable_fun_norm_addHaar volume (f := fun u => u^k * exp (-u^2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
    (s := ((n+k : ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (n+k)])
  simpa only [hdim, Nat.add_sub_cancel, smul_eq_mul, ← mul_assoc, ← pow_add,
    Real.rpow_natCast, neg_one_mul] using h

private theorem envelope_integrable (n : ℕ) : Integrable (envelope (d := n+1)) := by
  have h₀ := (bell_moment n 0).const_mul 2
  have h₁ := (bell_moment n 1).const_mul 3
  have h₂ := (bell_moment n 2).const_mul 2
  convert! (h₀.add h₁).add h₂ using 1
  ext x
  simp [envelope, add_mul, mul_assoc]

private theorem bell_size {d : ℕ} (x : Space d) :
    ‖bell x‖+‖first x‖ ≤ envelope x := by
  have h : 0 ≤ bell x := (exp_pos _).le
  simp only [first, norm_smul, Real.norm_eq_abs, abs_of_nonneg h, envelope]
  nlinarith [mul_nonneg h (sq_nonneg ‖x‖), mul_nonneg h (norm_nonneg x)]

private theorem bell_increment_ordered {d : ℕ} (x y : Space d) (hxy : ‖x‖ ≤ ‖y‖) :
    ‖bell x-bell y‖ + ‖first x-first y‖ ≤ sqrt ‖x-y‖*(envelope x+envelope y) := by
  let r := ‖x‖
  let s := ‖y‖
  let h := ‖x-y‖
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hrs : r ≤ s := hxy
  have hd : s-r ≤ h := by simpa [r,s,h, norm_sub_rev y x] using norm_sub_norm_le y x
  have gx : 0 ≤ bell x := (exp_pos _).le
  have gy : 0 ≤ bell y := (exp_pos _).le
  have hsq := pow_le_pow_left₀ hr hrs 2
  have horder : bell y ≤ bell x := exp_le_exp.mpr (neg_le_neg hsq)
  by_cases h₁ : h ≤ 1
  · have hgauss : bell y = bell x * exp (-(s^2-r^2)) := by
      rw [bell, bell, ← exp_add]; congr 1; dsimp [r,s]; ring
    have hdiff : bell x-bell y ≤ bell x * ((s-r)*(s+r)) := by
      rw [hgauss]
      have he := one_sub_le_exp_neg (s^2-r^2)
      nlinarith [mul_le_mul_of_nonneg_left he gx]
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hd (by linarith : s+r ≤ 2*r+1) (by linarith) hh) gx)
    have hv : first x-first y = (bell x-bell y) • x + bell y • (x-y) := by
      simp only [first, sub_smul, smul_sub]; abel
    have hvnorm := norm_add_le ((bell x-bell y) • x) (bell y • (x-y))
    rw [← hv, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr horder),
      Real.norm_eq_abs, abs_of_nonneg gy] at hvnorm
    change ‖first x-first y‖ ≤ (bell x-bell y)*r + bell y*h at hvnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr horder)]
    have hsmall : h ≤ sqrt h := by
      nlinarith [sq_sqrt hh, sqrt_nonneg h, mul_nonneg hh (sub_nonneg.mpr h₁)]
    calc
      _ ≤ h*envelope x := by
        change _ ≤ h*((2+3*r+2*r^2)*bell x)
        linarith [mul_le_mul_of_nonneg_right hdiff' hr, mul_le_mul_of_nonneg_right horder hh]
      _ ≤ sqrt h * envelope x := mul_le_mul_of_nonneg_right hsmall (envelope_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (envelope_nonneg _)) (sqrt_nonneg _)
  · have hl : 1 ≤ sqrt h := by nlinarith [sq_sqrt hh, sqrt_nonneg h]
    calc
      _ ≤ envelope x + envelope y := by
        linarith [norm_sub_le (bell x) (bell y), norm_sub_le (first x) (first y), bell_size x, bell_size y]
      _ ≤ _ := le_mul_of_one_le_left (add_nonneg (envelope_nonneg _) (envelope_nonneg _)) hl

private theorem bell_increment {d : ℕ} (x y : Space d) :
    ‖bell x-bell y‖ + ‖first x-first y‖ ≤ sqrt ‖x-y‖*(envelope x+envelope y) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact bell_increment_ordered x y h
  · simpa only [norm_sub_rev (bell y) (bell x), norm_sub_rev (first y) (first x),
      norm_sub_rev y x, add_comm (envelope y) (envelope x)] using bell_increment_ordered y x h

structure HeatL1 {d : ℕ} {E : Type*} [NormedAddCommGroup E] (F : Space d → E) (A B : ℝ) : Prop where
  integrable : Integrable F
  size : (∫ z, ‖F z‖) ≤ A
  translation : ∀ x x', (∫ y, ‖F (x-y)-F (x'-y)‖) ≤ B*sqrt ‖x-x'‖

private theorem envelope_to_heatL1 {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : Space (n+1) → E} (hm : StronglyMeasurable F) (hsize : ∀ x, ‖F x‖ ≤ envelope x)
    (htr : ∀ x y, ‖F x-F y‖ ≤ sqrt ‖x-y‖*(envelope x+envelope y)) :
    HeatL1 F (∫ z : Space (n+1), envelope z) (2*∫ z : Space (n+1), envelope z) := by
  have hW := envelope_integrable n
  have hi := hW.mono' hm.aestronglyMeasurable (ae_of_all _ hsize)
  refine ⟨hi,integral_mono hi.norm hW hsize,?_⟩
  intro x x'
  let c := sqrt ‖x-x'‖
  have hmaj : Integrable (fun y => c*(envelope (x-y)+envelope (x'-y))) :=
    ((hW.comp_sub_left x).add (hW.comp_sub_left x')).const_mul c
  calc
    _ ≤ ∫ y, c*(envelope (x-y)+envelope (x'-y)) := by
      apply integral_mono (((hi.comp_sub_left x).sub (hi.comp_sub_left x')).norm) hmaj
      intro y
      change ‖F (x-y)-F (x'-y)‖ ≤ _
      simpa only [sub_sub_sub_cancel_right,c] using htr (x-y) (x'-y)
    _ = _ := by
      rw [integral_const_mul, integral_add (hW.comp_sub_left x) (hW.comp_sub_left x'),
        integral_sub_left_eq_self, integral_sub_left_eq_self]
      dsimp [c]; ring

private theorem bell_bounds (n : ℕ) :
    let A := ∫ z : Space (n+1), envelope z
    HeatL1 (bell (d := n+1)) A (2*A) ∧ HeatL1 (first (d := n+1)) A (2*A) := by
  have hc : Continuous (bell (d := n+1)) := by unfold bell; fun_prop
  have hc' : Continuous (first (d := n+1)) := hc.smul continuous_id
  constructor
  · apply envelope_to_heatL1 hc.stronglyMeasurable
      (fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans (bell_size x))
    exact fun x y => (le_add_of_nonneg_right (norm_nonneg _)).trans (bell_increment x y)
  · apply envelope_to_heatL1 hc'.stronglyMeasurable
      (fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (bell_size x))
    exact fun x y => (le_add_of_nonneg_left (norm_nonneg _)).trans (bell_increment x y)

theorem HeatL1.scaled {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space d → E} {A B b : ℝ} (h : HeatL1 F A B) (k : ℝ) (hb : 0 < b) :
    HeatL1 (fun z => k • F (b • z)) (|k| * (b^d)⁻¹*A) (|k| * (b^d)⁻¹*B*sqrt b) := by
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hscale (f : Space d → ℝ) : (∫ y, f (b • y)) = (b^d)⁻¹ * ∫ z, f z := by
    rw [Measure.integral_comp_smul_of_nonneg volume f b (hR := hb.le), hdim, smul_eq_mul]
  refine ⟨(h.integrable.comp_smul hb.ne').smul k, ?_, ?_⟩
  · simp only [norm_smul, Real.norm_eq_abs, integral_const_mul]
    rw [hscale (fun z => ‖F z‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h.size (by positivity)
  · intro x x'
    let f (z : Space d) := ‖F (b • x-z)-F (b • x'-z)‖
    have hpoint (y : Space d) :
        ‖k • F (b • (x-y))-k • F (b • (x'-y))‖ = |k| * f (b • y) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]; simp only [smul_sub, f]
    simp_rw [hpoint]
    rw [integral_const_mul, hscale, ← mul_assoc]
    have ht := h.translation (b • x) (b • x')
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb, sqrt_mul hb.le] at ht
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

private def heatScale (σ t : ℝ) := (4*σ*t)^(-(1/2:ℝ))

private theorem heat_rescale (d : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    let b := heatScale σ t
    let c := π^(-(d:ℝ)/2)
    heat d σ t x = c*b^d*bell (b • x) ∧
      heatGradient d σ t x = (-2*c*b^(d+1)) • first (b • x) := by
  dsimp only
  let b := heatScale σ t
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hs : b^2 = (4*σ*t)⁻¹ := by
    change ((4*σ*t)^(-(1/2:ℝ)))^2 = _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    rw [show -(1/2:ℝ)*(2:ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hd : (4*σ*t)^(-(d:ℝ)/2) = b^d := by
    dsimp [b,heatScale]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hheat : heat d σ t x = π^(-(d:ℝ)/2)*b^d*bell (b • x) := by
    unfold heat bell
    rw [show 4*π*σ*t = π*(4*σ*t) by ring, Real.mul_rpow pi_pos.le (by positivity), hd,
      norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow, hs]
    congr 2
    ring
  refine ⟨hheat,?_⟩
  rw [heatGradient, hheat, first, smul_smul, smul_smul]
  change _ • x = (-2*(π^(-(d:ℝ)/2))*b^(d+1)*bell (b • x)*b) • x
  congr 1
  rw [pow_succ]
  have hb2 : (2*σ*t)⁻¹ = 2*b^2 := by rw [hs]; field_simp; ring
  rw [div_eq_mul_inv, hb2]
  ring

theorem HeatL1.mono {d : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Space d → E}
    {A B A' B' : ℝ} (h : HeatL1 F A B) (hA : A ≤ A') (hB : B ≤ B') : HeatL1 F A' B' :=
  ⟨h.integrable,h.size.trans hA,fun x x' => (h.translation x x').trans
    (mul_le_mul_of_nonneg_right hB (sqrt_nonneg _))⟩

theorem heatL1_bounds (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > (0:ℝ), ∀ t > 0,
      HeatL1 (heat (n+1) σ t) C (C*t^(-(1/4:ℝ))) ∧
      HeatL1 (heatGradient (n+1) σ t) (C*t^(-(1/2:ℝ))) (C*t^(-(3/4:ℝ))) := by
  let d := n+1
  let c := π^(-(d:ℝ)/2)
  let b₀ := (4*σ)^(-(1/2:ℝ))
  let A := ∫ z : Space d, envelope z
  have hc : 0 < c := rpow_pos_of_pos pi_pos _
  have hb₀ : 0 < b₀ := rpow_pos_of_pos (by positivity) _
  have hA : 0 ≤ A := integral_nonneg envelope_nonneg
  let C := 1 + max (max (c*A) (c*(2*A)*sqrt b₀)) (max (2*c*b₀*A) (2*c*b₀*(2*A)*sqrt b₀))
  have hC₁ : c*A ≤ C := by dsimp only [C]; grind
  have hC₂ : c*(2*A)*sqrt b₀ ≤ C := by dsimp only [C]; grind
  have hC₃ : 2*c*b₀*A ≤ C := by dsimp only [C]; grind
  have hC₄ : 2*c*b₀*(2*A)*sqrt b₀ ≤ C := by dsimp only [C]; grind
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro t ht
  let b := heatScale σ t
  have hb : 0 < b := rpow_pos_of_pos (by positivity) _
  have hbt : b = b₀*t^(-(1/2:ℝ)) := Real.mul_rpow (by positivity) ht.le
  have hroot : sqrt b = sqrt b₀*t^(-(1/4:ℝ)) := by
    rw [hbt, sqrt_mul hb₀.le, sqrt_eq_rpow (t^_), ← Real.rpow_mul ht.le]
    norm_num
  have hden : b^d ≠ 0 := (pow_pos hb _).ne'
  have e₀ : (fun z : Space d => (c*b^d) • bell (b • z)) = heat d σ t :=
    funext fun z => (heat_rescale d hσ ht z).1.symm
  have e₁ : (fun z : Space d => (-2*c*b^(d+1)) • first (b • z)) = heatGradient d σ t :=
    funext fun z => (heat_rescale d hσ ht z).2.symm
  obtain ⟨p,q⟩ := bell_bounds n
  have p' := p.scaled (c*b^d) hb
  have q' := q.scaled (-2*c*b^(d+1)) hb
  change HeatL1 _ (|c*b^d| * (b^d)⁻¹*A) (|c*b^d| * (b^d)⁻¹*(2*A)*sqrt b) at p'
  change HeatL1 _ (|-2*c*b^(d+1)| * (b^d)⁻¹*A) (|-2*c*b^(d+1)| * (b^d)⁻¹*(2*A)*sqrt b) at q'
  have h₀ : |c*b^d| * (b^d)⁻¹ = c := by rw [abs_of_pos (by positivity)]; field_simp
  have h₁ : |-2*c*b^(d+1)| * (b^d)⁻¹ = 2*c*b := by
    rw [abs_of_neg (by nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hc) (pow_pos hb (d+1))]), pow_succ]
    field_simp
  rw [e₀,h₀,hroot] at p'
  rw [e₁,h₁,hroot,hbt] at q'
  constructor
  · exact p'.mono hC₁ (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hC₂ (rpow_nonneg ht.le (-(1/4:ℝ))))
  · apply q'.mono
    · calc
        _ = (2*c*b₀*A)*t^(-(1/2:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₃ (rpow_nonneg ht.le _)
    · calc
        _ = (2*c*b₀*(2*A)*sqrt b₀)*(t^(-(1/2:ℝ))*t^(-(1/4:ℝ))) := by ring
        _ = (2*c*b₀*(2*A)*sqrt b₀)*t^(-(3/4:ℝ)) := by rw [← rpow_add ht]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₄ (rpow_nonneg ht.le _)

end RBMProof
