# Mean-Field Error Bounds for Random Batch Particle Systems with Mollified Coulomb-Type Forces

**Authors:** Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN

Copyright © 2026 Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN.

If you use this Lean formalization in your research, please cite the version you used. [Citation metadata](CITATION.cff)

## 1. From the continuum equation to random-batch particles

Consider a cloud of particles that diffuse and exert a force on one another in ℝᵈ, with d ≥ 2. At the continuum level the unknown is the probability density u. At time t, the force at position x is the average of K(x − y) against the current density at y. With diffusion coefficient σ > 0 and initial probability density u₀, the equation is

$$
\begin{aligned}
\partial_t u_t
  &= \sigma\Delta u_t - \nabla\cdot\bigl(u_t(K\ast u_t)\bigr),
& u(0,\cdot) &= u_0, \\
(K\ast u_t)(x)
  &= \int_{\mathbb{R}^d} K(x-y)u_t(y)dy .
\end{aligned}
$$

Here K maps displacements to force vectors, Δ is the spatial Laplacian, ∇· is the divergence, and ∗ denotes spatial convolution. All spatial integrals use Lebesgue measure. The corresponding fully interacting particle model replaces the density average by an average over the other N − 1 particles. Writing Xᵢ for the position of particle i gives

$$
dX_i(t)=\frac{1}{N-1}\sum_{j\ne i}K\bigl(X_i(t)-X_j(t)\bigr)dt
       +\sqrt{2\sigma}dW_i(t),\qquad X_i(0)=\xi_i .
$$

The labels range from 1 to N. The initial positions ξᵢ are independent with common density u₀. The Wᵢ are independent standard d-dimensional Brownian motions, independent of the initial positions.

**Random-batch method (RBM).** To reduce the cost of evaluating all pairwise forces, each particle interacts only with the other members of its current batch. Choose a batch size p dividing N, with 2 ≤ p ≤ N, and a refresh interval τ > 0. At times 0, τ, 2τ, … draw independent uniform partitions into batches of size p, independently of the positions at time zero and of the Brownian motions. Write Bₜ(i) for the batch containing i at time t. Positions evolve continuously between draws and across each refresh. With the original force the model reads formally

$$
d\widetilde X_i(t)
 =\frac{1}{p-1}\sum_{j\in B_t(i)\setminus\{i\}}
   K\bigl(\widetilde X_i(t)-\widetilde X_j(t)\bigr)dt
   +\sqrt{2\sigma}dW_i(t),\qquad \widetilde X_i(0)=\xi_i .
$$

One evaluation of the drift for all particles uses N(p − 1) directed pair interactions, compared with N(N − 1) for the full system.

**Smoothed RBM.** The particle system in the theorem smooths the force at a length η determined by the particle count. Fix a smooth, nonnegative function χ supported in the unit ball with integral one. For a smoothing exponent β > 0, set

$$
\eta=N^{-\beta},\qquad
K^\eta(x)=\int_{\mathbb R^d}\chi(z)K(x-\eta z)dz .
$$

The resulting particle trajectories satisfy

$$
d\widetilde X_i^\eta(t)
 =\frac{1}{p-1}\sum_{j\in B_t(i)\setminus\{i\}}
 K^\eta\bigl(\widetilde X_i^\eta(t)-\widetilde X_j^\eta(t)\bigr)dt
 +\sqrt{2\sigma}dW_i(t),\qquad \widetilde X_i^\eta(0)=\xi_i .
$$

## 2. The smoothed continuum equation, its particles and the trajectory bound

Smooth the continuum equation at the same length η used by the RBM particles. Denote the resulting density by u and its drift by b, both with superscript η. They satisfy

$$
\begin{aligned}
 \partial_t u_t^\eta&=\sigma\Delta u_t^\eta-\nabla\cdot(u_t^\eta b_t^\eta),
 &u^\eta(0,\cdot)&=u_0,\\
 b_t^\eta&=K^\eta*u_t^\eta .
\end{aligned}
$$

For each label i, couple a mean-field particle to the RBM particle by using the **same initial position and the same Brownian path**. The mean-field particle feels the deterministic continuum drift at its own position,

$$
\begin{aligned}
 d\overline X_i^\eta(t)&=b_t^\eta\bigl(\overline X_i^\eta(t)\bigr)dt
                   +\sqrt{2\sigma}dW_i(t),\qquad \overline X_i^\eta(0)=\xi_i,\\
 \text{Law}\bigl(\overline X_i^\eta(t)\bigr)(dx)&=u_t^\eta(x)dx .
\end{aligned}
$$

For each system in the sequence, the **mean-field particle paths are independent and identically distributed (i.i.d.) across labels**. Each path is the same measurable function of its own initial position and Brownian motion, and these input pairs are i.i.d. The RBM particles interact through their batches. Within each coupled pair the Brownian increments cancel on subtraction, so the trajectory error accumulates from the difference between the batch drift and the continuum drift. [Reference path representation](RBMProof/ReferenceMap.lean) · [Independence of the reference paths](RBMProof/DriverLaw.lean) · [Coupled equations and displacement identity](RBMProof/System.lean)

**Theorem (trajectory error on a finite time interval).** Fix T > 0. Consider any sequence of the coupled systems above satisfying the kernel and solution hypotheses given below, with N → ∞ and 0 < τ < T. Suppose the batch size and the time between draws scale as

$$
p\asymp N^\rho,\qquad \tau\asymp N^{-\nu},
\qquad 0<\rho\le1,\quad \nu\ge0 .
$$

Here ≍ means that the ratio stays between two positive constants along the sequence for all sufficiently large N. A fixed refresh interval is included by taking ν = 0. Set ω = min{1, ρ + ν}. Choose the smoothing exponent β and the trajectory accuracy exponent α in the ranges

$$
0<\beta<\frac{\omega}{d},\qquad
0<\alpha<\frac{\omega-(d-2)\beta}{2}.
$$

For every probability decay exponent γ > 0 there are a constant C > 0 and a particle count threshold N₀ such that every member of the sequence with N ≥ N₀ satisfies

$$
\mathbb P\left(
  \sup_{0\le t\le T}\max_{1\le i\le N}
  \bigl|\widetilde X_i^\eta(t)-\overline X_i^\eta(t)\bigr|
  \ge N^{-\alpha}
\right)\le C N^{-\gamma},\qquad \eta=N^{-\beta}.
$$

The probability ℙ is over the initial positions, Brownian motions and batch draws of that system, and |·| is the Euclidean norm. The same C and N₀ work along the given sequence for the chosen T, exponents and model data. Thus, with probability tending to one, **every** RBM particle stays within the stated distance of its own smoothed mean-field particle **throughout** [0, T].

**Kernel hypothesis (Coulomb-type forces).** We call a vector force K *Coulomb-type* if there is a constant A > 0 such that, for all nonzero x, y ∈ ℝᵈ,

$$
 |K(x)||x|^{d-1}\le A,\qquad
 |K(x)-K(y)|\min\{|x|,|y|\}^{d}\le A|x-y| .
$$

Both inequalities are global. They allow a critical singularity of order d − 1 in the force at the origin and place no restriction on the value assigned to K(0). [Exact predicate in Lean](RBMProof/Radial.lean)

**Solution hypotheses.** The initial density u₀ is a bounded measurable probability density. Assume the coupled solutions exist on [0, T], are jointly measurable in time and outcome, and almost surely have continuous paths and integrable drifts satisfying the displayed particle equations in integral form. For each member of the sequence, the reference density is nonnegative, jointly measurable in time and space and solves the smoothed continuum equation in the mild sense. The spatial essential suprema of these densities have a common bound,

$$
\sup_{\text{systems in the sequence}}\ \sup_{0\le t\le T}
  \|u_t^\eta\|_{L^\infty(\mathbb R^d)}<\infty .
$$

In Lean, `MildDensity` states the heat-kernel integral form of the continuum equation, including integrability of its initial and drift terms. `SequenceData` contains the mild-solution and density-bound hypotheses. [Solution and sequence assumptions](RBMProof/Statement.lean)

## 3. Verifying the Coulomb-type bounds for the Newtonian and screened Newtonian forces

The two global bounds in Section 2 define the class of **Coulomb-type forces**. They control the magnitude of the original force K and its change between two nonzero displacements. A **mollified Coulomb-type force** is obtained by smoothing such a K at the particle-count scale defined in Section 1. Both the RBM particles and their mean-field references use this same mollified force.

The Newtonian (Coulomb) force and the screened Newtonian (screened Coulomb) force are two members of this class before mollification. They are the spatial gradients of the Green kernels of (−Δ)⁻¹ and (I − Δ)⁻¹, respectively, multiplied by a real coupling constant κ. Here I is the identity operator. With gₛ denoting the heat kernel of unit diffusivity at time s > 0, the two forces have the heat representation

$$
\begin{aligned}
 g_s(x)&=(4\pi s)^{-d/2}\exp\left(-\frac{|x|^2}{4s}\right),\\
 K_m(x)&=\kappa\int_0^\infty e^{-ms}\nabla g_s(x)\,ds
 \quad(x\ne0),\qquad K_m(0)=0 .
\end{aligned}
$$

Lean uses `integratedHeatGradient` for the integrated heat gradient with n = d − 1. The lemma `integratedHeatGradient_eq` expresses it as a constant times a radial force. The identities `heatForce_zero` and `heatForce_one` identify the Newtonian profile (m = 0) and the screened Newtonian profile (m = 1). The two conjuncts of `integratedGreenForces_critical` then give the Coulomb-type bounds (`CriticalBounds`) for K₀ and K₁, respectively, for every κ. [Heat-integral proof](RBMProof/HeatResolvent.lean) · [Newtonian bound](RBMProof/Radial.lean) · [Screened bound](RBMProof/GreenForces.lean)

From the project directory, run the following in PowerShell. The output shows the two inequalities defining `CriticalBounds` and the theorem applying them to both forces.

```powershell
lake build RBMProof.HeatResolvent
@'
import RBMProof.HeatResolvent
#print RBMProof.CriticalBounds
#check RBMProof.integratedGreenForces_critical
#print axioms RBMProof.integratedGreenForces_critical
'@ | lake env lean --stdin
```

## 4. Checking the theorem statement and the proof

**Check what the general theorem says.** Start at `critical_rbm_extension`. Its type `CriticalRBMExtension` quantifies over every force satisfying `CriticalBounds`. Unfold `CriticalRate` to read the ranges of β and α and the quantifiers “for every γ > 0, there is a C > 0.” Then read `hitEvent`. It asks whether there exist a time in [0, T] and a label whose displacement reaches or exceeds the threshold. In `SequenceData.system` the force supplied to both equations is `χ.force K` evaluated at the particle-count smoothing length. Follow `CoupledSystem.equations` to see `particle` (the smoothed RBM trajectory) and `reference` (the mean-field trajectory) driven by the same `inputs.initial` and `inputs.brownian`. In VS Code, F12 on a declaration opens its definition. [General theorem](RBMProof/CriticalTheorem.lean) · [Rate, event and hypotheses](RBMProof/Statement.lean) · [Particle equations](RBMProof/System.lean)

To check the mollifier assumption, open `Mollifier.nonempty`. It constructs a nonnegative smooth bump supported in the unit ball with integral one in every dimension. The field `Mollifier.smooth` uses `(⊤ : ℕ∞)` for infinite differentiability. [Mollifier definition](RBMProof/System.lean) · [Construction](RBMProof/MollifiedForce.lean)

**Compare the displayed probability bound with Lean.** In `PaperC1.paper_C1`, read the declaration down to `:= by`. It spells out the bound for the two elliptic forces with d ≥ 2. The sequence index is k, `S.N k` is its particle count, and `S.P k` is its probability law. Check that `∃ C` and `∃ N₀` precede `∀ k`, that `sSup` ranges over all times and labels, and that equality at the threshold is included. The proof just above this declaration shows that continuous paths on the compact time interval attain their maximum over finitely many labels. This identifies the supremum event with `hitEvent`. The proof of `paper_C1` also converts “for all sufficiently large k” in the general theorem to the particle count threshold used here. [Explicit statement and proof of the equivalence](checks/CriticalRBMTrajectoryBounds.lean)

**Check that Lean accepts the proofs.** Run each command from the project directory in PowerShell.

```powershell
lake build
lake env leanchecker -v RBMProof.CriticalTheorem
lake env lean checks/CriticalRBMTrajectoryBounds.lean
```

The first command builds the proof library. The second replays the general theorem module against its compiled imports. Its usual success message is `replaying RBMProof.CriticalTheorem`. The third type-checks the explicit elliptic theorem and prints its transitive axiom dependencies. Each command should exit with code 0, available immediately afterward as `$LASTEXITCODE`. The last command prints

```text
'PaperC1.paper_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A `sorry` used anywhere in this theorem’s proof dependencies would appear as `sorryAx`. The assumptions on the coupled solutions appear separately as arguments of the theorem and as fields of `SequenceData`.

## 5. Reference and contribution of this project

Li Chen, Alexandra Holzinger and Ansgar Jüngel, “Fluctuations Around the Mean-Field Limit for Attractive Riesz Potentials in the Moderate Regime,” *Archive for Rational Mechanics and Analysis* **250**, article 5 (2026). Their Theorem 1 compares a fully interacting system with independent mean-field particles for mollified Riesz potentials with exponent λ in the range 0 < λ < d − 2. It bounds the probability of a large maximum displacement at each fixed time, with a constant uniform over the time interval. Their Remark 2 discusses the Coulomb endpoint with an additional cutoff. [Published article](https://link.springer.com/article/10.1007/s00205-025-02161-5) · [Local PDF](../2612/s00205-025-02161-5.pdf)

This project proves a trajectory bound for particles whose interaction partners are redrawn during the evolution. The rate makes the dependence on both batch size and refresh interval explicit through ω = min{1, ρ + ν}. The probability controls a threshold crossing at any time by any label. Under the uniform density hypothesis in Section 2, the Lean proof covers forces with the two stated critical bounds, including the Newtonian and screened Newtonian forces under polynomial mollification.

**Tool use.** OpenAI Codex assisted with writing the Lean formalization and drafting the documentation.
