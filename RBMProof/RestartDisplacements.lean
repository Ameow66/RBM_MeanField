module

public import RBMProof.PhysicalRestart

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RBMProof

variable {n : ℕ} {K : Space (n+1) → Space (n+1)} {ρ ν β σ T : ℝ}

theorem SequenceData.restart_displacements (hK : CriticalBounds n K)
    (S : SequenceData (n+1) K ρ ν β σ T) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ (l : ℝ → ℝ) (H : ℝ), 0 < H ∧ IntegrableOn l (Ioc 0 T) ∧ (∀ t ∈ Ioc 0 T, 0 ≤ l t) ∧
      (∀ k t, t ∈ Ioc 0 T → ∀ x y, ‖S.referenceField k t x-S.referenceField k t y‖ ≤ l t*‖x-y‖) ∧
      ∀ k (s u : ℝ≥0), s ≤ u → (u:ℝ) ≤ T →
      letI := S.measurableSpace k
      let sys := S.system k
      let Z := S.physicalRestart k s
      let U := S.physicalRestart k u
      ∀ᵐ w ∂S.P k, ∀ b : ℝ, (u:ℝ) ≤ b → b ≤ T → b-s ≤ H →
        let ℓ := 2*∫ r in Ioc (u:ℝ) b, l r
        0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ∀ v ∈ Icc (u:ℝ) b, ∀ i,
          ‖U v w i-sys.reference v w i‖ ≤ exp ℓ*‖sys.particle u w i-sys.reference u w i‖ ∧
          ‖Z v w i-sys.reference v w i‖ ≤ 2*‖sys.particle s w i-sys.reference s w i‖ ∧
          ‖U v w i-Z v w i‖ ≤ exp ℓ*‖sys.particle u w i-Z u w i‖ := by
  obtain ⟨l,H,hH,hi,hl,hf,hflow⟩ := S.short_flow_control hK hσ hT
  refine ⟨l,H,hH,hi,hl,hf,?_⟩
  intro k s u hsu hu
  let _ := S.measurableSpace k
  let sys := S.system k
  let Z := S.physicalRestart k s
  let U := S.physicalRestart k u
  filter_upwards [S.reference_after_restart hK k ((show (s:ℝ) ≤ u from hsu).trans hu),S.reference_after_restart hK k hu,
    S.restart_cocycle hK k hsu hu] with w hs' hu' hjoin
  intro b hub hb hlen
  let ℓ := 2*∫ r in Ioc (u:ℝ) b, l r
  have hsu' : (s:ℝ) ≤ u := hsu
  have hfu := hflow k u b u.coe_nonneg hub hb (by linarith)
  have hfs := hflow k s b s.coe_nonneg (hsu'.trans hub) hb hlen
  have hnon : 0 ≤ ∫ r in Ioc (u:ℝ) b, l r := setIntegral_nonneg measurableSet_Ioc
    (fun r hr => hl r ⟨u.coe_nonneg.trans_lt hr.1,hr.2.trans hb⟩)
  refine ⟨mul_nonneg (by norm_num) hnon,by linarith only [hfu.1],?_⟩
  intro v hv i
  let N := sys.inputs.futureNoise
  have hvT : v ≤ T := hv.2.trans hb
  have huR := hu' i v ⟨hv.1,hvT⟩
  have hsR := hs' i v ⟨hsu'.trans hv.1,hvT⟩
  have hc : Z v w i = S.referenceMap k u v (Z u w i,N u i w) :=
    hjoin i (sys.particle s w i) v ⟨hv.1,hvT⟩
  have he : 1+ℓ ≤ exp ℓ := by simpa [add_comm] using add_one_le_exp ℓ
  constructor
  · rw [huR]
    exact (hfu.2 _ _ _ v hv).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  constructor
  · rw [hsR]
    exact (hfs.2 _ _ _ v ⟨hsu'.trans hv.1,hv.2⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hfs.1]) (norm_nonneg _))
  · change ‖U v w i-Z v w i‖ ≤ _
    rw [hc]
    exact (hfu.2 _ _ _ v hv).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end RBMProof
