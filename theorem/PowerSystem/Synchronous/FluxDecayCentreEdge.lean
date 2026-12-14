import theorem.PowerSystem.Synchronous.FluxDecayPumpedCases
import theorem.Periodic.MarginalCubic
import theorem.ParametricResonance.CoreCentreEdge
import theorem.PowerSystem.Synchronous.FluxDecayDecoupled

/-! # The pumped flux-decay machine at zero first-order damping on the centre's edge

`theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` decides the driven-field and the
converse machines (`FluxDecayParametric.Driven`, `FluxDecayConverse.Converse`) at zero first-order
damping `s' = 0` off the centre's edge: below the centre, `d'² < (η̂ν)²/16`, first-order
instability (`Synchronous.FluxDecayPumped.driven_mem_den_unstable`, also for `d' = 0`,
`η̂ν ≠ 0`); inside it, `(η̂ν)²/16 < d'²`, the sign of `Re a₂ = −2κντ³d'/m`
(`FluxDecayPumpedCases.driven_zeroDamping_mem_den_iff`); a vanishing flux-decay gain `κ = 0` is
never attractive (`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`). This file decides
the edge `d'² = (η̂ν)²/16`.

* Its degenerate point `d' = 0`, `η̂ = 0` (`driven_degenerate_mem_den`,
  `converse_degenerate_mem_den`): without pump the machine is the unpumped machine, whose Routh
  quantity `ε(8H²m s' + ε D̂τ(D̂ − 4Hν²d̂τ))` (`FluxDecay.driven_routhQuantity`) vanishes for every
  `ε`, since `D̂ − 4Hν²d̂τ = 4H(s' − ντd')`. A flux-decay machine with a vanishing Routh quantity
  and `a₂, a₁ > 0` has the characteristic polynomial `(a₃s + a₂)(s² + a₁/a₃)`, so its state matrix
  is annihilated by `(s + c)(s² + w²)`, `c = a₂/a₃ > 0`, `w² = a₁/a₃`: its flow is bounded and
  `jw` is an eigenvalue (`marginal_of_routhQuantity`, through
  `Periodic.powerBoundedSpectrum_monodromy_of_cubic`). Read through the pumped family, the machine
  is Lyapunov stable and satisfies no attractive sentence (`unpumped_marginal_mem_den`), for all
  small `ε > 0`, whatever the flux-decay gain `κ`.
* The edge with `d' ≠ 0` (`driven_edge_secondM`, `driven_edge_floquet`,
  `driven_edge_mem_den_iff` and the converse analogues): the first-order slow flow
  `G₁ = realify2(−jd', b₁)`, `|b₁| = |η̂ν|/4 = |d'|`, is nilpotent, and the `ε²` terms of the
  discriminant of the critical block tie. The critical block of the monodromy to third order is
  `M = −(I + εT G₁ + ε² T G₂) + O(ε³)`, `T = π/ν`, so `det(I + M) = 2T² secondM ε³ + O(ε⁴)`
  (`CentreEdge.block_edge`), and the closed forms of `secondM = blockMixed/2`
  (`BlockCoreClosedForm.sameRow_blockMixed`, `FluxDecayConverse.Converse.blockMixed_eq`) give
  `secondM = −d'(η̂ν)²/(64ν)` on the edge. Hence `d' > 0` is unstable (a real multiplier `< −1`),
  `d' < 0` with `κ < 0` (`Re a₂ = −2κντ³d'/m < 0`) Schur stable, and `d' < 0` with `κ > 0`
  unstable (`Re a₂ > 0`, `FluxDecayPumpedCases.driven_zeroDamping_floquet`). As sentences, with
  `κ ≠ 0`: attractive exactly when `d' < 0` and `κ < 0`, unstable otherwise. With `κ = 0` the
  machine satisfies no attractive sentence
  (`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`).
* The edge with `κ = 0` (`driven_edge_decoupled_mem_den`, `converse_edge_decoupled_mem_den`):
  `d' > 0` is unstable as above. For `d' < 0`, `secondM > 0` makes the multipliers on or outside
  the unit circle one simple non-real pair (`driven_edge_floquet`, through
  `CentreEdge.block_edge`: `tr² < 4 det` of the decoupled critical block), and `κ = 0` means
  `D̂ = 0` with a one-way field coupling, so the conservative swing subsystem (`det Φ_S = 1`)
  contributes a multiplier `|μ| ≥ 1`, of modulus one when non-real
  (`FluxDecayDecoupled.decoupled_multiplier`): the pair lies on the unit circle, the spectrum is
  power bounded (`CentreEdge.powerBoundedSpectrum_of_pair`) and the machine is Lyapunov stable
  and not attractive.
  Numerically (monodromy by DOP853, `H = ω₀ = ν = K₃ = T'_{d0} = 1`, `K̂₂ = 0.8`, `η̂ = 0.6`,
  `K₄ = ±0.5`, `d' = ±0.15`): `det(I + M)/ε³ → −T²d'(η̂ν)²/(32ν)`, and only `κ, d' < 0` is stable.

Model boundary.
* One synchronous machine, the linearized one-axis model of Heffron–Phillips at an operating
  point in the state `(Δδ, Δω, ΔE'_q)`, in this order; continuous time, linear, periodic; constant
  field voltage and mechanical torque (no AVR, exciter, PSS, damper windings, stator transients,
  saturation, network or multi-machine dynamics); `K₁` pumped as `K₁ + κ cos Ωt`
  (`Synchronous.FluxDecayPumped.Model`, `H, ω₀, K₃, T'_{d0}, Ω > 0`), read stroboscopically over
  the pump period (discrete time, no ports).
* The distinguished limits `Driven`, `Converse` at `ε`, pump frequency `2ν`, for all sufficiently
  small `ε > 0`, with `H, ω₀, K₃, T'_{d0}, ν > 0`; zero first-order damping `s' = 0` on the
  centre's edge `d'² = (η̂ν)²/16`. The marginal machine (`marginal_of_routhQuantity`,
  `unpumped_marginal_mem_den`): every flux-decay machine with `H, K₃, T'_{d0} > 0`, a vanishing
  Routh quantity and `a₂, a₁ > 0`, read over any period.

Source: the open items of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Model
boundary: "`s' = 0`, `κ ≠ 0`, `d' = 0`, `η̂ = 0`, and the centre's edge `d'² = (η̂ν)²/16`") and of
`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean` (`κ = 0` on the edge: Lyapunov
stability versus instability); `CentreEdge.physical_centre_edge`,
`CentreEdge.powerBoundedSpectrum_of_pair`, `FluxDecayDecoupled.decoupled_multiplier`,
`FluxDecayPumpedCases.driven_zeroDamping_data`, `FluxDecay.det_characteristicMatrix`,
`FluxDecay.driven_routhQuantity`, `FluxDecay.converse_routhQuantity`,
`Periodic.powerBoundedSpectrum_monodromy_of_cubic`, `Periodic.unimodular_multiplier_of_eigen`,
`Periodic.floquet_lyapunovStable_not_attractive`; W. G. Heffron, R. A. Phillips, AIEE Trans.
PAS-71 (1952); F. P. deMello, C. Concordia, IEEE Trans. PAS-88 (1969); P. Kundur, *Power System
Stability and Control* (1994) §12.3.

Results.
* `marginal_of_routhQuantity` — a vanishing Routh quantity with `a₂, a₁ > 0`: a power-bounded
  monodromy with a unimodular multiplier over every period.
* `driven_edge_secondM`, `converse_edge_secondM` — `secondM = −d'(η̂ν)²/(64ν)` on the edge.
* `driven_edge_floquet`, `converse_edge_floquet` — the Floquet verdicts on the edge; for
  `d' < 0` the multipliers on or outside the unit circle are one simple non-real pair.

Corrections.
None: an extension (the centre's edge at zero first-order damping).

Family and connection conclusions.
* `unpumped_marginal_mem_den`: an unpumped member with a vanishing Routh quantity and
  `a₂, a₁ > 0` is Lyapunov stable and satisfies no attractive sentence (nor sampled contraction)
  of `Synchronous.FluxDecayPumped.family`.
* `driven_degenerate_mem_den`, `converse_degenerate_mem_den`: `s' = 0`, `d' = 0`, `η̂ = 0`.
* `driven_edge_mem_den_iff`, `converse_edge_mem_den_iff`: the edge with `d' ≠ 0`, `κ ≠ 0` as
  sentences.
* `driven_edge_decoupled_mem_den`, `converse_edge_decoupled_mem_den`: the edge with `κ = 0`: no
  attractive sentence; Lyapunov stable for `d' < 0`, unstable for `d' > 0`.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayCentreEdge

open Matrix TMIO Filter Topology Complex
open powerlib.Synchronous.FluxDecayParametric (Params Weak Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecay (coeff3 coeff2 coeff1 coeff0 routhQuantity)
open powerlib.Synchronous.FluxDecayPumped (family Model drivenPumped conversePumped)
open powerlib.Dynamics (exists_forall_of_eventually_nhdsGT_zero)
open powerlib.Synchronous.FluxDecayThirdOrder (drivenKappa)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.BlockAveraging (physJ modalP modalQ)
open powerlib.ParametricResonance.BlockThirdOrderClosedForm (coreData secondM)
open powerlib.ParametricResonance.ZeroDamping (add_fromBlocks_slowFlow_zero)

/-! ## A vanishing Routh quantity: the marginal machine -/

/-- The state matrix satisfies its characteristic equation
`A³ + (a₂/a₃)A² + (a₁/a₃)A + (a₀/a₃)I = 0` (`FluxDecay.det_characteristicMatrix`). -/
@[tmio M, powerlib_domain] private theorem stateMatrix_cubic (p : Params) (hH : p.H ≠ 0)
    (hK : p.K₃ ≠ 0) (hT : p.Td0 ≠ 0) :
    p.stateMatrix * p.stateMatrix * p.stateMatrix +
        (coeff2 p / coeff3 p) • (p.stateMatrix * p.stateMatrix) +
          (coeff1 p / coeff3 p) • p.stateMatrix + (coeff0 p / coeff3 p) • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.stateMatrix, coeff3, coeff2, coeff1, coeff0] <;>
    field_simp <;> ring

/-- **A flux-decay machine with a vanishing Routh quantity is exactly marginal.** For
`H, K₃, T'_{d0} > 0`, `a₂a₁ = a₃a₀` and `a₂, a₁ > 0` the state matrix is annihilated by
`(s + c)(s² + w²)`, `c = a₂/a₃`, `w² = a₁/a₃`; over every period `T > 0` its monodromy matrix
`e^{TA}` has a power-bounded spectrum and the unimodular multiplier `e^{jwT}`. -/
@[tmio M, powerlib_domain] theorem marginal_of_routhQuantity (p : Params) (hH : 0 < p.H)
    (hK : 0 < p.K₃) (hT : 0 < p.Td0) (hR : routhQuantity p = 0) (h2 : 0 < coeff2 p)
    (h1 : 0 < coeff1 p) {τ : ℝ} (hτ : 0 < τ) :
    LTI.PowerBoundedSpectrum (Periodic.monodromy (fun _ => p.stateMatrix) τ 0) ∧
      ∃ μ ∈ spectrum ℂ ((Periodic.monodromy (fun _ => p.stateMatrix) τ 0).map
        (algebraMap ℝ ℂ)), ‖μ‖ = 1 := by
  have h3 : 0 < coeff3 p := by unfold coeff3; positivity
  set A := p.stateMatrix with hAdef
  set c := coeff2 p / coeff3 p with hc
  set w := Real.sqrt (coeff1 p / coeff3 p) with hwdef
  have hw2 : w ^ 2 = coeff1 p / coeff3 p := Real.sq_sqrt (div_pos h1 h3).le
  have hw : w ≠ 0 := (Real.sqrt_pos.2 (div_pos h1 h3)).ne'
  have hc0 : 0 ≤ c := (div_pos h2 h3).le
  have hR' : coeff2 p * coeff1 p = coeff3 p * coeff0 p := by
    unfold routhQuantity at hR; linarith
  have hcw : c * w ^ 2 = coeff0 p / coeff3 p := by
    rw [hw2, hc]; field_simp; linarith
  have hA : (A + c • 1) * (A * A + w ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    have e : (A + c • 1) * (A * A + w ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        A * A * A + c • (A * A) + (coeff1 p / coeff3 p) • A + (coeff0 p / coeff3 p) • 1 := by
      rw [← hcw, ← hw2]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, Matrix.mul_assoc]
      module
    rw [e]
    exact stateMatrix_cubic p hH.ne' hK.ne' hT.ne'
  refine ⟨Periodic.powerBoundedSpectrum_monodromy_of_cubic hc0 hw hA hτ, ?_⟩
  have h3' : (coeff3 p : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hroot : (Linear.characteristicMatrix A ((w : ℂ) * I)).det = 0 := by
    have h := FluxDecay.det_characteristicMatrix p hH.ne' hK.ne' hT.ne' ((w : ℂ) * I)
    have hs2 : ((w : ℂ) * I) ^ 2 + (w : ℂ) ^ 2 = 0 := by
      rw [mul_pow, I_sq]; ring
    have ha1 : coeff1 p - coeff3 p * w ^ 2 = 0 := by rw [hw2]; field_simp; ring
    have ha0 : coeff0 p - coeff2 p * w ^ 2 = 0 := by
      have : coeff2 p * w ^ 2 = coeff3 p * (c * w ^ 2) := by rw [hc]; field_simp
      rw [this, hcw, mul_div_cancel₀ _ h3.ne', sub_self]
    have hrhs : ((p.K₃ * p.Td0 : ℝ) * ((w : ℂ) * I) + 1) *
          (2 * p.H * ((w : ℂ) * I) ^ 2 + p.D * ((w : ℂ) * I) + p.ω₀ * p.K₁) -
        p.ω₀ * p.K₂ * p.K₃ * p.K₄ =
        ((coeff1 p - coeff3 p * w ^ 2 : ℝ) : ℂ) * ((w : ℂ) * I) +
          ((coeff0 p - coeff2 p * w ^ 2 : ℝ) : ℂ) := by
      simp only [coeff3, coeff2, coeff1, coeff0]
      push_cast
      linear_combination ((2 * p.H * p.K₃ * p.Td0 : ℂ) * ((w : ℂ) * I) +
        (2 * p.H + p.D * p.K₃ * p.Td0 : ℂ)) * hs2
    rw [hrhs, ha1, ha0] at h
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left h3'
  obtain ⟨v, hv, hAv⟩ := Linear.exists_eigenvector_of_root hroot
  obtain ⟨hm, hn⟩ := Periodic.unimodular_multiplier_of_eigen hτ.le hv hAv
  exact ⟨_, hm, hn⟩

/-- **An unpumped member with a vanishing Routh quantity: Lyapunov stable, not attractive.** A
member of `Synchronous.FluxDecayPumped.family` without pump (`κ = 0`) whose machine has
`a₂a₁ = a₃a₀` and `a₂, a₁ > 0` is Lyapunov stable and satisfies no attractive sentence (nor
sampled contraction): its multipliers are `e^{−cT}` and the unimodular pair `e^{±jwT}`
(`marginal_of_routhQuantity`, `Periodic.floquet_lyapunovStable_not_attractive`). -/
@[tmio TM, powerlib_domain] theorem unpumped_marginal_mem_den (x : Model) (hκ : x.κ = 0)
    (hR : routhQuantity x.p = 0) (h2 : 0 < coeff2 x.p) (h1 : 0 < coeff1 x.p)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (x ∈ family.den (.flow .lyapunovStable) ∧ x ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨hpb, μ, hμ, hn⟩ := marginal_of_routhQuantity x.p x.H_pos x.K₃_pos x.Td0_pos hR h2 h1
    x.period_pos
  rw [← x.stateMatrix_of_unpumped hκ] at hpb hμ
  exact (connection_proof% Periodic.floquet_lyapunovStable_not_attractive
    (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hpb hμ hn hP)

/-- `a₂` and `a₁` of a family of machines continuous in `ε` stay positive near `ε = 0`. -/
@[tmio M, powerlib_domain] private theorem eventually_coeffs_pos (p : ℝ → Params)
    (hc2 : Continuous fun ε => coeff2 (p ε)) (hc1 : Continuous fun ε => coeff1 (p ε))
    (h20 : 0 < coeff2 (p 0)) (h10 : 0 < coeff1 (p 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < coeff2 (p ε) ∧ 0 < coeff1 (p ε) :=
  nhdsWithin_le_nhds (((hc2.tendsto 0).eventually (lt_mem_nhds h20)).and
    ((hc1.tendsto 0).eventually (lt_mem_nhds h10)))

/-! ## The degenerate point of the edge: `s' = 0`, `d' = 0`, no pump -/

/-- **The driven-field machine at zero first-order damping and detuning without pump.** For
`s' = 0`, `d' = 0` and `η̂ = 0` the pumped machine is the unpumped machine, whose Routh quantity
vanishes for every `ε` (`D̂ − 4Hν²d̂τ = 4H(s' − ντd')`): for all small `ε > 0` it is Lyapunov
stable and satisfies no attractive sentence, whatever the flux-decay gain
(`unpumped_marginal_mem_den`). With `η̂ν ≠ 0` instead, `s' = d' = 0` lies below the centre and
the machine is unstable (`Synchronous.FluxDecayPumped.driven_mem_den_unstable`). -/
@[tmio TM, powerlib_domain] theorem driven_degenerate_mem_den (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (hd : f.dD = 0) (hη : f.ηh = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable) ∧
        drivenPumped f hH hω hK hT hν ε ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  have hz : f.Dh - 4 * f.H * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) = 0 := by
    have e : f.Dh - 4 * f.H * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) =
        4 * f.H * (f.sD - f.ν * f.tau * f.dD) := by
      simp only [Driven.sD, Driven.dD, Driven.tau, Driven.mden]
      field_simp
      ring
    rw [e, hs, hd]; ring
  have hR : ∀ ε, routhQuantity (f.params ε) = 0 := fun ε => by
    rw [FluxDecay.driven_routhQuantity f hω.ne', hs]
    linear_combination (ε * ε * f.Dh * (f.K₃ * f.Td0)) * hz
  have hpos := eventually_coeffs_pos (fun ε => f.params ε)
    (by simp only [coeff2, Driven.params]; fun_prop)
    (by simp only [coeff1, Driven.params]; fun_prop)
    (by simp [coeff2, Driven.params]; positivity)
    (by
      simp [coeff1, Driven.params]
      field_simp
      positivity)
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hpos] with ε ⟨h2, h1⟩
  exact (connection_proof% unpumped_marginal_mem_den (drivenPumped f hH hω hK hT hν ε)
    (show 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh) = 0 by rw [hη]; ring) (hR ε) h2 h1 hP)

/-- **The converse machine at zero first-order damping and detuning without pump.** For
`s' = 0`, `d' = 0` and `η̂ = 0` (`FluxDecayConverse.Converse.sD`, `FluxDecayConverse.Converse.dD`)
the unpumped converse machine has a vanishing Routh quantity for every `ε`: for all small
`ε > 0` it is Lyapunov stable and satisfies no attractive sentence
(`unpumped_marginal_mem_den`). -/
@[tmio TM, powerlib_domain] theorem converse_degenerate_mem_den (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (hd : f.dD = 0) (hη : f.ηh = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable) ∧
        conversePumped f hH hω hK hT hν ε ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  have hz : f.Dh - 4 * f.H * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) = 0 := by
    have e : f.Dh - 4 * f.H * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) =
        4 * f.H * (f.sD - f.ν * f.tau * f.dD) := by
      simp only [Converse.sD, Converse.dD, Converse.tau, Converse.mden]
      field_simp
      ring
    rw [e, hs, hd]; ring
  have hR : ∀ ε, routhQuantity (f.params ε) = 0 := fun ε => by
    rw [FluxDecay.converse_routhQuantity f hω.ne', hs]
    linear_combination (ε * ε * f.Dh * (f.K₃ * f.Td0)) * hz
  have hpos := eventually_coeffs_pos (fun ε => f.params ε)
    (by simp only [coeff2, Converse.params]; fun_prop)
    (by simp only [coeff1, Converse.params]; fun_prop)
    (by simp [coeff2, Converse.params]; positivity)
    (by
      simp [coeff1, Converse.params]
      field_simp
      positivity)
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hpos] with ε ⟨h2, h1⟩
  exact (connection_proof% unpumped_marginal_mem_den (conversePumped f hH hω hK hT hν ε)
    (show 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh) = 0 by rw [hη]; ring) (hR ε) h2 h1 hP)

/-! ## The edge with `d' ≠ 0`: the sign of `secondM` decides -/

/-- The centre's-edge verdict of a three-state system `physJ A₀c A₀' A₁ (2ν)` from closed-form
modal data: `a₁ = −jd`, `|b₁| = |c|/4` with `d² = c²/16`, `Re a₂ = r` and `secondM = m`
(`CentreEdge.physical_centre_edge`). -/
@[tmio T, powerlib_foundation] private theorem edge_of_data
    {A0c A0' : Matrix (Fin 3) (Fin 3) ℝ} {A1 : Matrix (Fin 3) (Fin 3) ℂ} {ν l d c r m : ℝ}
    (hν : 0 < ν) (hl : l < 0) {P : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ}
    {Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 ν) 0 0 !![l])
    (ha2 : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a2.re = r)
    (ha1 : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1 = ⟨0, -d⟩)
    (hb1 : ‖(coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).b1‖ = |c| / 4) (he : d ^ 2 = c ^ 2 / 16)
    (hm : secondM (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 *
      P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) = m) :
    (m < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 0 (2 * ν) ε) (2 * Real.pi / (2 * ν))) ∧
    (r < 0 → 0 < m → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.SchurStable (Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
        (2 * Real.pi / (2 * ν)) 0)) ∧
    (0 < m → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
          (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ →
        μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
          (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ →
          μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 3 → ℂ, ((Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
          (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
            (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) := by
  have hA0' : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (2 * ν / 2)) 0 0 !![l] := by
    rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]
  have hre : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0 := by rw [ha1]
  have hn : ‖(⟨0, -d⟩ : ℂ)‖ = |d| := by
    rw [show (⟨0, -d⟩ : ℂ) = ((-d : ℝ) : ℂ) * I from by apply Complex.ext <;> simp]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hab : ‖(coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).b1‖ = ‖(coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).a1‖ := by
    rw [hb1, ha1, hn]
    exact (sq_eq_sq₀ (by positivity) (abs_nonneg d)).1
      (by rw [div_pow, sq_abs, sq_abs]; linarith)
  obtain ⟨c1, c2, c3, -⟩ := CentreEdge.physical_centre_edge (by positivity : (0 : ℝ) < 2 * ν) hPQ
    hQP _ hA0' A0' A1 (ThreeStateThirdOrder.rho_one hν hl) hre hab
  exact ⟨fun h => c1 (by rw [hm]; exact h),
    fun h hp => c2 (by rw [ha2]; exact h) (by rw [hm]; exact hp),
    fun hp => c3 (by rw [hm]; exact hp)⟩

section DrivenEdge

variable (f : Driven)

/-- **The edge quantity of the driven-field machine.** At `s' = 0` on the centre's edge
`d'² = (η̂ν)²/16` the second-order quantity of the machine's modal core is
`secondM = −d'(η̂ν)²/(64ν)` (`ThirdOrderIdentification.blockMixed_eq_secondM`,
`BlockCoreClosedForm.sameRow_blockMixed`): the `ε³` coefficient of `det(I + M)` of the critical
block `M` of the monodromy is `T² mixedDet(G₁, G₂) = 2T² secondM`, `T = π/ν`. -/
@[tmio M, powerlib_domain] theorem driven_edge_secondM (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    secondM (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)) =
      -(f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν)) := by
  have hl : f.fieldPole < 0 := by
    rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  have hω2 : (0 : ℝ) < 2 * f.ν := by positivity
  have h := ThirdOrderIdentification.blockMixed_eq_secondM (s := 0) (d := 0) hω2
    !![f.fieldPole] ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
    (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)
    (ThreeStateThirdOrder.rho_one hν hl)
  rw [add_fromBlocks_slowFlow_zero, f.modalB_eq hν.ne' hω hH.ne', f.modalA_eq hν.ne' hω,
    BlockCoreClosedForm.sameRow_blockMixed _ _ _ _ _ _ _ hν, hs] at h
  rw [f.modalB_eq hν.ne' hω hH.ne', f.modalA_eq hν.ne' hω, hs]
  have hz : (0 : ℝ) ^ 2 + f.dD ^ 2 - (f.ηh * f.ν) ^ 2 / 16 = 0 := by rw [he]; ring
  rw [hz, he] at h
  linear_combination (-1 / 2 : ℝ) * h

/-- **The driven-field machine on the centre's edge at zero first-order damping.** For `s' = 0`
and `d'² = (η̂ν)²/16`, `d' ≠ 0`, the first-order slow flow is nilpotent and the second-order
terms tie; the Floquet multipliers of the machine are decided for all small `ε > 0` by the
`ε³` coefficient `2T² secondM = −T² d'(η̂ν)²/(32ν)` of `det(I + M)` (`driven_edge_secondM`,
`CentreEdge.physical_centre_edge`): `d' > 0` gives Floquet instability, and `d' < 0` with
`κ < 0` (so `Re a₂ = −2κντ³d'/m < 0`) puts every multiplier inside the unit circle; `d' < 0`
alone makes the multipliers on or outside the unit circle one simple non-real pair. -/
@[tmio M, powerlib_domain] theorem driven_edge_floquet (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    (0 < f.dD → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))) ∧
    (f.dD < 0 → drivenKappa f < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) ∧
    (f.dD < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ →
        μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ →
          μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 3 → ℂ, ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
            (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) := by
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν.ne' hω hτ
  have hl : f.fieldPole < 0 := by
    rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  obtain ⟨ha2, ha1, hb1⟩ := FluxDecayPumpedCases.driven_zeroDamping_data f hH hω hν hτ hs
  obtain ⟨c1, c2, c3⟩ := edge_of_data hν hl hPQ hQP hQAP ha2 ha1 hb1 (by rw [he, mul_pow])
    (driven_edge_secondM f hH hω hν hτ hs he)
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  have hpos : 0 < 2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2) := by
    have : 0 < f.tau := hτ
    positivity
  have hrew : 2 * drivenKappa f * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2) =
      drivenKappa f * f.dD * (2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2)) := by ring
  have hην : ∀ d : ℝ, d ≠ 0 → d ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → 0 < (f.ηh * f.ν) ^ 2 := by
    intro d hd he'; have := pow_pos (abs_pos.2 hd) 2; rw [sq_abs] at this; linarith
  have hq := hην f.dD
  simp only [hfun]
  refine ⟨fun hd => c1 ?_, fun hd hk => c2 ?_ ?_, fun hd => c3 ?_⟩
  · have := hq hd.ne' he
    have : 0 < f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) := by positivity
    linarith
  · rw [hrew]; have := mul_pos (mul_pos_of_neg_of_neg hk hd) hpos; linarith
  · have := hq hd.ne he
    have : f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd this) (by positivity)
    linarith
  · have := hq hd.ne he
    have : f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd this) (by positivity)
    linarith

end DrivenEdge

/-- **The driven-field machines on the centre's edge at zero first-order damping, as
sentences.** For `s' = 0`, `d'² = (η̂ν)²/16`, `d' ≠ 0` and `κ ≠ 0`, for all small `ε > 0` the
pumped machine satisfies an attractive sentence exactly when `d' < 0` and `κ < 0`, and it is
unstable otherwise (`driven_edge_floquet`; for `κd' < 0`,
`FluxDecayPumpedCases.driven_zeroDamping_floquet`). With `κ = 0` it satisfies no attractive
sentence (`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`). -/
@[tmio TM, powerlib_domain] theorem driven_edge_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD ≠ 0) (hκ : drivenKappa f ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (f.dD < 0 ∧ drivenKappa f < 0)) ∧
      (¬(f.dD < 0 ∧ drivenKappa f < 0) →
        drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨e1, e2, -⟩ := driven_edge_floquet f hH hω.ne' hν hτ hs he
  obtain ⟨z1, -⟩ := FluxDecayPumpedCases.driven_zeroDamping_floquet f hH hω.ne' hν hτ hs
  refine FluxDecayPumpedCases.decide_of_eventually (x := drivenPumped f hH hω hK hT hν)
    (B := fun ε t => (f.machine ε t).stateMatrix)
    (fun ε t => congrArg Params.stateMatrix
      (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t))
    (fun _ => rfl) (fun h => e2 h.1 h.2) (fun h => ?_) hP
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact z1 (mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 fun hk => h ⟨hneg, hk⟩)
      hκ.symm) hneg)
  · exact e1 hpos

/-- **The driven-field machine on the centre's edge with a vanishing flux-decay gain.** For
`s' = 0`, `d'² = (η̂ν)²/16` and `κ = 0` (`D̂ = 0`, `K₄K̂₂ = 0`,
`FluxDecayDecoupled.driven_sD_kappa_eq_zero_iff`), for all small `ε > 0` the pumped machine
satisfies no attractive sentence (`FluxDecayDecoupled.driven_decoupled_not_mem_den`); it is
Lyapunov stable for `d' < 0` and unstable for `d' > 0`. For `d' < 0` the multipliers on or
outside the unit circle are one simple non-real pair (`driven_edge_floquet`, through
`CentreEdge.block_edge`: `secondM > 0`), and the conservative swing subsystem contributes such a
multiplier of modulus one (`FluxDecayDecoupled.decoupled_multiplier`), so the pair lies on the
unit circle (`CentreEdge.powerBoundedSpectrum_of_pair`). -/
@[tmio TM, powerlib_domain] theorem driven_edge_decoupled_mem_den (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hκ : drivenKappa f = 0) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∉ family.den (.flow P) ∧
      (f.dD < 0 → drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable)) ∧
      (0 < f.dD → drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨hD, h24⟩ := (FluxDecayDecoupled.driven_sD_kappa_eq_zero_iff f hH hω hK).1 ⟨hs, hκ⟩
  obtain ⟨e1, -, e3⟩ := driven_edge_floquet f hH hω.ne' hν hτ hs he
  have hsm : ∀ ε, (drivenPumped f hH hω hK hT hν ε).stateMatrix =
      fun t => (f.machine ε t).stateMatrix := fun ε => funext fun t =>
    congrArg Params.stateMatrix (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t)
  have hst : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (f.dD < 0 → drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable)) ∧
      (0 < f.dD → drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
    rcases lt_trichotomy f.dD 0 with hneg | h0 | hpos
    · filter_upwards [e3 hneg] with ε hε
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 hneg.le)⟩
      obtain ⟨μ, hμ, h1, hu⟩ := (FluxDecayDecoupled.decoupled_multiplier
        (drivenPumped f hH hω hK hT hν ε) (by simp [drivenPumped, Driven.params, hD])
        (by
          show ε * f.K2h * f.K₄ = 0
          rw [show ε * f.K2h * f.K₄ = ε * (f.K₄ * f.K2h) by ring, h24, mul_zero])).1
      have hm : (drivenPumped f hH hω hK hT hν ε).monodromy = Periodic.monodromy
          (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0 := by
        rw [FluxDecayPumped.Model.monodromy, hsm]; rfl
      rw [hm] at hμ
      obtain ⟨hpb, hn⟩ := CentreEdge.powerBoundedSpectrum_of_pair hε hμ h1 hu
      rw [← hm] at hpb hμ
      exact (connection_proof% Periodic.floquet_lyapunovStable_not_attractive
        (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hpb hμ hn
        hP).1
    · exact Filter.Eventually.of_forall fun ε =>
        ⟨fun h => absurd h (by rw [h0]; exact lt_irrefl 0),
          fun h => absurd h (by rw [h0]; exact lt_irrefl 0)⟩
    · filter_upwards [e1 hpos] with ε hε
      refine ⟨fun h => absurd h (not_lt.2 hpos.le), fun _ => ?_⟩
      refine (connection_proof% FluxDecayPumped.mem_den_unstable _ ?_)
      rw [hsm]
      exact hε
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hst] with ε ⟨h1, h2⟩
  exact ⟨(connection_proof% FluxDecayDecoupled.driven_decoupled_not_mem_den f hH hω hK hT hν hD h24
    hP ε), h1, h2⟩

section ConverseEdge

variable (f : Converse)

/-- **The edge quantity of the converse machine.** At `s' = 0` on the centre's edge
`d'² = (η̂ν)²/16` the second-order quantity of the machine's modal core is
`secondM = −d'(η̂ν)²/(64ν)` (`ThirdOrderIdentification.blockMixed_eq_secondM`,
`FluxDecayConverse.Converse.blockMixed_eq`). -/
@[tmio M, powerlib_domain] theorem converse_edge_secondM (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    secondM (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)) =
      -(f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν)) := by
  have hl : f.fieldPole < 0 := by
    rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  have hω2 : (0 : ℝ) < 2 * f.ν := by positivity
  have h := ThirdOrderIdentification.blockMixed_eq_secondM (s := 0) (d := 0) hω2
    !![f.fieldPole] ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
    (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)
    (ThreeStateThirdOrder.rho_one hν hl)
  rw [add_fromBlocks_slowFlow_zero, f.blockMixed_eq hν hω hH.ne' hτ, hs] at h
  have hz : (0 : ℝ) ^ 2 + f.dD ^ 2 - (f.ηh * f.ν) ^ 2 / 16 = 0 := by rw [he]; ring
  rw [hz, he] at h
  linear_combination (-1 / 2 : ℝ) * h

/-- **The converse machine on the centre's edge at zero first-order damping.** For `s' = 0` and
`d'² = (η̂ν)²/16`, `d' ≠ 0`, the Floquet multipliers of the machine are decided for all small
`ε > 0` by `secondM = −d'(η̂ν)²/(64ν)` (`converse_edge_secondM`,
`CentreEdge.physical_centre_edge`): `d' > 0` gives Floquet instability, and `d' < 0` with
`κ < 0` (`κ = FluxDecayConverse.Converse.coupK`) puts every multiplier inside the unit
circle; `d' < 0` alone makes the multipliers on or outside the unit circle one simple non-real
pair. -/
@[tmio M, powerlib_domain] theorem converse_edge_floquet (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    (0 < f.dD → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))) ∧
    (f.dD < 0 → f.coupK < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) ∧
    (f.dD < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ →
        μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ →
          μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 3 → ℂ, ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
            (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) := by
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν.ne' hω hH.ne' hτ
  have hl : f.fieldPole < 0 := by
    rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  obtain ⟨ha2, ha1, hb1⟩ := FluxDecayPumpedCases.converse_zeroDamping_data f hH hω hν hτ hs
  obtain ⟨c1, c2, c3⟩ := edge_of_data hν hl hPQ hQP hQAP ha2 ha1 hb1 (by rw [he, mul_pow])
    (converse_edge_secondM f hH hω hν hτ hs he)
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  have hpos : 0 < 2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2) := by
    have : 0 < f.tau := hτ
    positivity
  have hrew : 2 * f.coupK * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2) =
      f.coupK * f.dD * (2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2)) := by ring
  have hq : f.dD ≠ 0 → 0 < (f.ηh * f.ν) ^ 2 := by
    intro hd; have := pow_pos (abs_pos.2 hd) 2; rw [sq_abs] at this; linarith
  simp only [hfun]
  refine ⟨fun hd => c1 ?_, fun hd hk => c2 ?_ ?_, fun hd => c3 ?_⟩
  · have := hq hd.ne'
    have : 0 < f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) := by positivity
    linarith
  · rw [hrew]; have := mul_pos (mul_pos_of_neg_of_neg hk hd) hpos; linarith
  · have := hq hd.ne
    have : f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd this) (by positivity)
    linarith
  · have := hq hd.ne
    have : f.dD * (f.ηh * f.ν) ^ 2 / (64 * f.ν) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd this) (by positivity)
    linarith

end ConverseEdge

/-- **The converse machines on the centre's edge at zero first-order damping, as sentences.**
For `s' = 0`, `d'² = (η̂ν)²/16`, `d' ≠ 0` and `κ ≠ 0` (`κ = FluxDecayConverse.Converse.coupK`),
for all small `ε > 0` the pumped machine satisfies an attractive sentence exactly when `d' < 0`
and `κ < 0`, and it is unstable otherwise (`converse_edge_floquet`; for `κd' < 0`,
`FluxDecayPumpedCases.converse_zeroDamping_floquet`). -/
@[tmio TM, powerlib_domain] theorem converse_edge_mem_den_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD ≠ 0) (hκ : f.coupK ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (f.dD < 0 ∧ f.coupK < 0)) ∧
      (¬(f.dD < 0 ∧ f.coupK < 0) →
        conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨e1, e2, -⟩ := converse_edge_floquet f hH hω.ne' hν hτ hs he
  obtain ⟨z1, -⟩ := FluxDecayPumpedCases.converse_zeroDamping_floquet f hH hω.ne' hν hτ hs
  refine FluxDecayPumpedCases.decide_of_eventually (x := conversePumped f hH hω hK hT hν)
    (B := fun ε t => (f.machine ε t).stateMatrix)
    (fun ε t => congrArg Params.stateMatrix
      (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t))
    (fun _ => rfl) (fun h => e2 h.1 h.2) (fun h => ?_) hP
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact z1 (mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 fun hk => h ⟨hneg, hk⟩)
      hκ.symm) hneg)
  · exact e1 hpos

/-- **The converse machine on the centre's edge with a vanishing coupling.** For `s' = 0`,
`d'² = (η̂ν)²/16` and `κ = 0` (`κ = FluxDecayConverse.Converse.coupK`; `D̂ = 0`, `K₂K̂₄ = 0`,
`FluxDecayDecoupled.converse_sD_coupK_eq_zero_iff`), for all small `ε > 0` the pumped machine
satisfies no attractive sentence; it is Lyapunov stable for `d' < 0` and unstable for `d' > 0`
(`converse_edge_floquet`, `FluxDecayDecoupled.decoupled_multiplier`,
`CentreEdge.powerBoundedSpectrum_of_pair`). -/
@[tmio TM, powerlib_domain] theorem converse_edge_decoupled_mem_den (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (he : f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hκ : f.coupK = 0) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∉ family.den (.flow P) ∧
      (f.dD < 0 → conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable)) ∧
      (0 < f.dD → conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨hD, h24⟩ := (FluxDecayDecoupled.converse_sD_coupK_eq_zero_iff f hH hω hK).1 ⟨hs, hκ⟩
  obtain ⟨e1, -, e3⟩ := converse_edge_floquet f hH hω.ne' hν hτ hs he
  have hsm : ∀ ε, (conversePumped f hH hω hK hT hν ε).stateMatrix =
      fun t => (f.machine ε t).stateMatrix := fun ε => funext fun t =>
    congrArg Params.stateMatrix (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)
  have hst : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (f.dD < 0 → conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable)) ∧
      (0 < f.dD → conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
    rcases lt_trichotomy f.dD 0 with hneg | h0 | hpos
    · filter_upwards [e3 hneg] with ε hε
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 hneg.le)⟩
      obtain ⟨μ, hμ, h1, hu⟩ := (FluxDecayDecoupled.decoupled_multiplier
        (conversePumped f hH hω hK hT hν ε) (by simp [conversePumped, Converse.params, hD])
        (by
          show f.K₂ * (ε * f.K4h) = 0
          rw [show f.K₂ * (ε * f.K4h) = ε * (f.K₂ * f.K4h) by ring, h24, mul_zero])).1
      have hm : (conversePumped f hH hω hK hT hν ε).monodromy = Periodic.monodromy
          (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0 := by
        rw [FluxDecayPumped.Model.monodromy, hsm]; rfl
      rw [hm] at hμ
      obtain ⟨hpb, hn⟩ := CentreEdge.powerBoundedSpectrum_of_pair hε hμ h1 hu
      rw [← hm] at hpb hμ
      exact (connection_proof% Periodic.floquet_lyapunovStable_not_attractive
        (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hpb hμ hn
        hP).1
    · exact Filter.Eventually.of_forall fun ε =>
        ⟨fun h => absurd h (by rw [h0]; exact lt_irrefl 0),
          fun h => absurd h (by rw [h0]; exact lt_irrefl 0)⟩
    · filter_upwards [e1 hpos] with ε hε
      refine ⟨fun h => absurd h (not_lt.2 hpos.le), fun _ => ?_⟩
      refine (connection_proof% FluxDecayPumped.mem_den_unstable _ ?_)
      rw [hsm]
      exact hε
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hst] with ε ⟨h1, h2⟩
  exact ⟨(connection_proof% FluxDecayDecoupled.converse_decoupled_not_mem_den f hH hω hK hT hν hD
    h24 hP ε), h1, h2⟩

end powerlib.Synchronous.FluxDecayCentreEdge
