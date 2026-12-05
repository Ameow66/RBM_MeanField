module

public import RBMProof.StoppedIteration
public import RBMProof.ClosingScales
public import RBMProof.ContinuousBarrier

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace RBMProof
universe u

theorem critical_rbm_extension : CriticalRBMExtension.{u} := by
  intro n hn K hK ρ ν β α σ T hσ hT _ _ _ hβ hcut _ hα S γ hγ
  obtain ⟨q,hgap,hq⟩ := exists_between (max_lt hα (critical_margins hcut).1)
  obtain ⟨Cbad,hCbad,hprob⟩ := S.critical_accuracy_probability hn hK hσ hT hβ hcut hq hγ
  obtain ⟨H,C,A,L,hH,hC,_,_,hiter⟩ := S.stopped_iteration hK hσ hT
  have hsc := closing_scales (n+1) (A := A) (L := L) hβ hgap hT hH hC
  refine ⟨Cbad,hCbad,?_⟩
  filter_upwards [hprob,S.grows.eventually hsc] with k hb hs
  let _ := S.measurableSpace k
  let _ := S.probability k
  let sys := S.system k
  let z := (S.N k:ℝ)
  let δ := proofStep (S.N k)
  let R := proofRadius (n+1) (S.N k)
  let η := z^(-β)
  let ε := z^(-q)
  let E := (T/δ+1)*(8*sqrt ((n+1:ℕ):ℝ)*ε)*exp ((8*C*(1+log 2-log R)*exp 1+4*A)*(T+1)+L)
  obtain ⟨hδ,hδ₁,hlen,hηR,hR₁,hradius,hlocal,hmemory,hE⟩ := hs
  have hN : 1 ≤ S.N k := by have h := S.admissible k; omega
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hN
  have hz' := zero_lt_one.trans_le hz
  have hη : 0 < η := rpow_pos_of_pos hz' _
  have hε : 0 ≤ ε := rpow_nonneg hz'.le _
  have hstop : E < η := hE.trans_le (rpow_le_rpow_of_exponent_le hz (neg_le_neg (le_max_right α β)))
  have htarget : E < z^(-α) := hE.trans_le (rpow_le_rpow_of_exponent_le hz (neg_le_neg (le_max_left α β)))
  let i₀ : Fin (S.N k) := ⟨0,lt_of_lt_of_le Nat.zero_lt_one hN⟩
  have hi := hiter k hδ hδ₁ hlen hε hηR hR₁ hradius hlocal hmemory
  have hsub : hitEvent S α k ≤ᵐ[S.P k] {w | ¬S.criticalAccuracy k δ η R ε w} := by
    filter_upwards [hi,sys.continuous_paths,sys.displacement] with w hw hc he
    intro hhit hgood
    let x (t : ℝ) (i : Fin (S.N k)) := sys.particle t w i-sys.reference t w i
    have hzero i : x 0 i = 0 := by simpa [x] using he i 0 ⟨le_rfl,hT.le⟩
    have hsafe := remove_continuous_barrier x i₀ hT.le hη hstop
      (fun i => (hc i).1.sub (hc i).2) hzero (hw hgood)
    obtain ⟨t,ht,i,hh⟩ := hhit
    exact (not_lt_of_ge hh) ((hsafe t ht i).trans_lt htarget)
  exact (ENNReal.toReal_mono (measure_ne_top (S.P k) _) (measure_mono_ae hsub)).trans hb

theorem critical_rbm : CriticalRBMTheorem.{u} := elliptic_of_extension critical_rbm_extension

end RBMProof
