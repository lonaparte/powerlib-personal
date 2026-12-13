import theorem.PowerSystem.Synchronous.FluxDecayPumpedCases
import theorem.Periodic.MarginalCubic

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
`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`; `FluxDecay.det_characteristicMatrix`,
`FluxDecay.driven_routhQuantity`, `FluxDecay.converse_routhQuantity`,
`Periodic.powerBoundedSpectrum_monodromy_of_cubic`, `Periodic.unimodular_multiplier_of_eigen`,
`Periodic.floquet_lyapunovStable_not_attractive`; W. G. Heffron, R. A. Phillips, AIEE Trans.
PAS-71 (1952); F. P. deMello, C. Concordia, IEEE Trans. PAS-88 (1969); P. Kundur, *Power System
Stability and Control* (1994) §12.3.

Results.
* `marginal_of_routhQuantity` — a vanishing Routh quantity with `a₂, a₁ > 0`: a power-bounded
  monodromy with a unimodular multiplier over every period.

Corrections.
None: an extension (the degenerate point of the centre's edge at zero first-order damping).

Family and connection conclusions.
* `unpumped_marginal_mem_den`: an unpumped member with a vanishing Routh quantity and
  `a₂, a₁ > 0` is Lyapunov stable and satisfies no attractive sentence (nor sampled contraction)
  of `Synchronous.FluxDecayPumped.family`.
* `driven_degenerate_mem_den`, `converse_degenerate_mem_den`: `s' = 0`, `d' = 0`, `η̂ = 0`.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayCentreEdge

open Matrix TMIO Filter Topology Complex
open powerlib.Synchronous.FluxDecayParametric (Params Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecay (coeff3 coeff2 coeff1 coeff0 routhQuantity)
open powerlib.Synchronous.FluxDecayPumped (family Model drivenPumped conversePumped)
open powerlib.Dynamics (exists_forall_of_eventually_nhdsGT_zero)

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

end powerlib.Synchronous.FluxDecayCentreEdge
