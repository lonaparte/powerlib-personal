import theorem.ParametricResonance.RecordClassifier
import theorem.ParametricResonance.SmoothOrbitStability

/-! # The record classifier on a period-doubled orbit, and the smooth stable side

`RecordClassifier.principal_complete` and `principal_complete_antiperiodic` prove that the record
classifier `classifyRecord` returns the principal parametric verdict on a Floquet record
(`y_{n+N} = q y_n`, `q < 0`) and on a `T`-antiperiodic record. A saturated period-doubled orbit
(`MixedSignature.halfEnergy_two_periodic`, the subharmonic orbits of `SubharmonicSignature`) is
neither: it is `2T`-periodic, `x = p + h` with `p` `T`-periodic and `h` `T`-antiperiodic. This
file proves:

* `halfLine_of_diff` — the half-line test passes on any record whose differenced samples carry
  energy `Σ_{n<N} (y_n − y_{n+N})² > 4N²Λ²` (aligned rectangular window `M = 2N`, all bins);
  the differenced record is `2h`, the half-integer part.
* `principal_complete_two_periodic` — completeness at level L0: a record of a `2T`-periodic
  signal is classified principal parametric under explicit record hypotheses: stroboscopic samples
  of opposite sign, `x(s + kT) x(s + (k+1)T) < 0`, with `|x₁² − x₀²| ≤ τ x₁²`, the half-line
  energy condition and the D3 reading conditions.
* `two_periodic_same_sign` — the limit of the stroboscopic stage: if the two stroboscopic samples
  have the same sign (the `T`-periodic part dominates the half-integer part at the strobe phase),
  the verdict is not principal, whatever the half-integer content.
* `smooth_orbit_halfEnergy_decay` — the smooth-field stable side (wave-12 D8, not done):
  for the forced orbit of a `C³` field `F(x, w₀ + εd(t))` in the stable case of
  `ForcedOrbit.smooth_orbit_exp_stable_vec`, the orbit has no half-integer content and every
  solution starting within `δ` of it has half-integer energy
  `≤ |X| K² e^{−2β(r−s)} ‖x(s) − y(s)‖²` on the window `[r, r + 2T]`
  (`MixedSignature.halfEnergyVec_le_of_decay`).

Scope.
* Generic: records `R.y m = x(s + m T/N)` of real signals, `T ≥ 0`, `s ≥ 0`; the settings of
  `RecordClassifier`; the smooth driven system of `SmoothOrbitStability` (deviation coordinates,
  pump period `T = 2π/(2Ω)`).
* The smooth-field unstable side (inside the tongue) is `SmoothHalfEnergyGrowth`
  (`smooth_orbit_halfEnergy_growth`, `smooth_orbit_halfEnergy_escape`: the two-point remainder
  from `SmoothForcedOrbit.exists_lipschitz_ball` with
  `MixedSignature.halfEnergy_growth_of_real_multiplier`); on the first-order boundary with
  `Δ < 0` (the multiplier of `ForcedOrbitCritical.smooth_orbit_boundary_multipliers`) it is
  `SmoothHalfEnergy.smooth_boundary_halfEnergy_growth`, `smooth_boundary_halfEnergy_escape`.

Source: wave-13 brief, item 5; wave-12 report D8 ("Not done"); IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023), §3.2 (start-up classification); ENTSO-E/WindEurope
Technical Group on Forced Oscillations Report (2026), §1.1; `RecordClassifier.principal_complete`,
`MixedSignature.halfEnergy_two_periodic`, `MixedSignature.halfEnergyVec_le_of_decay`,
`ForcedOrbit.smooth_orbit_exp_stable_vec`.

Results.
* `halfLine_of_diff`, `principal_complete_two_periodic`, `two_periodic_same_sign`.
* `smooth_orbit_halfEnergy_decay`.

Corrections.
* A sustained period-doubled orbit is not always called principal: the stroboscopic stage reads
  three samples one period apart, `x₀, x₁, x₀`, and confirms "parametric" only when
  `x₀ x₁ < 0`. A `2T`-periodic record whose `T`-periodic part dominates at the strobe phase
  (`x₀ x₁ > 0`) is not classified principal even with large half-integer content
  (`two_periodic_same_sign`); the half-line test alone (`halfLine_of_diff`) detects it.

Family and connection conclusions.
None: static evidence on records and periodically forced ODEs.
-/

noncomputable section
namespace powerlib.ParametricResonance.PeriodDoubledRecord

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open powerlib.Signal.Window (dft_eq_wdft)
open powerlib.ParametricResonance.SampledSignature (recordBin sum_sq_recordBin_odd)
open powerlib.ParametricResonance.RecordClassifier (Record Settings Verdict classifyRecord
  halfLine halfStat strobe halfLine_eq_true_iff classifyRecord_table lock_complete)
open powerlib.ParametricResonance.HalfFrequencyTolerance (tol)
open powerlib.ParametricResonance.MixedSignature (halfEnergyVec halfEnergy_periodic
  halfEnergyVec_le_of_decay)

/-! ## The record classifier on a `2T`-periodic record -/

/-- **The half-line test on the differenced record.** With the aligned rectangular window
`M = 2N`, all bins `j < N` tested and `4N²Λ² < Σ_{n<N} (y_n − y_{n+N})²`, the half-line test
passes. -/
@[tmio T, powerlib_foundation] theorem halfLine_of_diff {c : Settings} {R : Record}
    (hN : R.N ≠ 0) (hM : R.M = 2 * R.N) (hw : c.w = fun _ => (1 / R.M : ℂ))
    (hJ : ∀ j < R.N, j ∈ c.J)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 <
      ∑ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2) :
    halfLine c R = true := by
  rw [halfLine_eq_true_iff]
  have hN' : (0 : ℝ) < R.N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsum := sum_sq_recordBin_odd hN (fun n => (R.y n : ℂ))
  have hdiff : ∀ n : ℕ, ‖(R.y n : ℂ) - (R.y ((n : ℤ) + R.N) : ℂ)‖ ^ 2 =
      (R.y n - R.y ((n : ℤ) + R.N)) ^ 2 := by
    intro n
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hdiff] at hsum
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range R.N)
    (Finset.nonempty_range_iff.2 hN)
    (f := fun _ => (∑ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2) / (4 * R.N ^ 2))
    (g := fun k : ℕ => ‖recordBin R.N (fun n => (R.y n : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2) (by
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply le_of_eq
      field_simp)
  refine ⟨i, hJ i (Finset.mem_range.1 hi), ?_⟩
  have hstat : halfStat c R i = ‖recordBin R.N (fun n => (R.y n : ℂ)) (2 * i + 1)‖ := by
    rw [halfStat, hw, ← dft_eq_wdft, recordBin, hM, show (2 * (i : ℝ) + 1) * Real.pi / R.N =
      Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / R.N by push_cast; ring]
  rw [hstat]
  rcases lt_or_ge c.Λ 0 with hneg | hnn
  · exact hneg.trans_le (norm_nonneg _)
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (lt_of_lt_of_le ?_ hle)
    rw [lt_div_iff₀ (by positivity)]
    linarith

/-- The three stroboscopic samples of a `2T`-periodic record are `x₀, x₁, x₀`, and the
stroboscopic stage is "parametric" exactly when `x₀ x₁ < 0` and `|x₁² − x₀²| ≤ τ x₁²`. -/
@[tmio T, powerlib_foundation] theorem strobe_two_periodic {c : Settings} {R : Record}
    {x : ℝ → ℝ} {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hx : ∀ t, 0 ≤ t → x (t + 2 * T) = x t)
    (hN : R.N ≠ 0) (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N))) :
    strobe c R = .parametric ↔
      x (s + c.k * T) * x (s + c.k * T + T) < 0 ∧
        |x (s + c.k * T + T) ^ 2 - x (s + c.k * T) ^ 2| ≤ c.τ * x (s + c.k * T + T) ^ 2 := by
  have hN' : (R.N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hsamp : ∀ a : ℕ, R.y ((a : ℤ) * R.N) = x (s + a * T) := fun a => by
    rw [hR]
    congr 1
    push_cast
    field_simp
  have h0 : R.y (c.k * R.N) = x (s + c.k * T) := by exact_mod_cast hsamp c.k
  have h1 : R.y ((c.k + 1) * R.N) = x (s + c.k * T + T) := by
    have := hsamp (c.k + 1)
    push_cast at this
    rw [this]; ring_nf
  have h2 : R.y ((c.k + 2) * R.N) = x (s + c.k * T) := by
    have := hsamp (c.k + 2)
    push_cast at this
    rw [this, show s + (c.k + 2) * T = s + c.k * T + 2 * T by ring]
    exact hx _ (by positivity)
  unfold strobe
  rw [h0, h1, h2, Ringdown.classifyStrobe_eq_parametric_iff, mul_comm (x (s + c.k * T + T)),
    ← sq]

/-- **Principal verdict, completeness on a period-doubled record (L0).** A record of a
`2T`-periodic signal (`x(t + 2T) = x(t)` for `t ≥ 0`) from `s ≥ 0` with stroboscopic samples of
opposite sign, `x(s + kT) x(s + (k+1)T) < 0`, `|x(s + (k+1)T)² − x(s + kT)²| ≤ τ x(s + (k+1)T)²`,
the aligned rectangular window `M = 2N` with all bins tested, `4N²Λ² < Σ_{n<N} (y_n − y_{n+N})²`
and line and pump readings within the D3 tolerance is classified principal parametric. -/
@[tmio T, powerlib_foundation] theorem principal_complete_two_periodic {c : Settings}
    {R : Record} {x : ℝ → ℝ} {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hx : ∀ t, 0 ≤ t → x (t + 2 * T) = x t) (hN : R.N ≠ 0)
    (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N))) (hM : R.M = 2 * R.N)
    (hw : c.w = fun _ => (1 / R.M : ℂ)) (hJ : ∀ j < R.N, j ∈ c.J)
    (hsign : x (s + c.k * T) * x (s + c.k * T + T) < 0)
    (hτ : |x (s + c.k * T + T) ^ 2 - x (s + c.k * T) ^ 2| ≤ c.τ * x (s + c.k * T + T) ^ 2)
    (hΛ : 4 * R.N ^ 2 * c.Λ ^ 2 <
      ∑ n ∈ Finset.range R.N, (R.y n - R.y ((n : ℤ) + R.N)) ^ 2)
    {Ω δν δΩ : ℝ} {j : ℕ} (hj : j ∈ c.J) (hΩ : |R.Ωh - Ω| ≤ δΩ)
    (hν : |R.ν₁ - (j + 1 / 2) * Ω| ≤ δν) (htol : tol j δν δΩ ≤ c.τℓ) :
    classifyRecord c R = .ofStrobe .parametric :=
  (classifyRecord_table c R).1.2 ⟨(strobe_two_periodic hT hs hx hN hR).2 ⟨hsign, hτ⟩,
    halfLine_of_diff hN hM hw hJ hΛ, lock_complete hj hΩ hν htol⟩

/-- **The limit of the stroboscopic stage on a period-doubled record.** If the two stroboscopic
samples of a `2T`-periodic record have the same sign, `x(s + kT) x(s + (k+1)T) ≥ 0`, the record
is not classified principal parametric, whatever its half-integer content. -/
@[tmio T, powerlib_foundation] theorem two_periodic_same_sign {c : Settings} {R : Record}
    {x : ℝ → ℝ} {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hx : ∀ t, 0 ≤ t → x (t + 2 * T) = x t)
    (hN : R.N ≠ 0) (hR : ∀ m : ℤ, R.y m = x (s + m * (T / R.N)))
    (hsign : 0 ≤ x (s + c.k * T) * x (s + c.k * T + T)) :
    classifyRecord c R ≠ .ofStrobe .parametric := fun h => by
  have := ((strobe_two_periodic hT hs hx hN hR).1 ((classifyRecord_table c R).1.1 h).1).1
  linarith

/-! ## The smooth stable side -/

section Smooth

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open TwoToOne (modReal)
open Transform (complexSymm)
open BlockAveraging (expS physLeft physRight)
open ForcedOrbit (harm smMwV matX DxC smDx)

/-- **Smooth field, stable side: exponential decay of the half-integer energy.** Under the
hypotheses of `ForcedOrbit.smooth_orbit_exp_stable_vec` (a `C³` field `F` at an equilibrium,
drive `w₀ + εd(t)` with `d` continuous and `T`-periodic, `T = 2π/(2Ω)`, the stable case of the
2:1 averaging test), for all small `ε > 0` the forced orbit `y` is `T`-periodic, carries no
half-integer content (`halfEnergyVec T y r = 0`), and there are `δ > 0`, `K ≥ 0`, `β > 0` such
that every solution starting within `δ` of `y(s)` has
`halfEnergyVec T x r ≤ |X| K² e^{−2β(r−s)} ‖x(s) − y(s)‖²` for all `r ≥ s`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_halfEnergy_decay
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      (∀ r, halfEnergyVec (2 * Real.pi / (2 * Ω)) y r = 0) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X → ℝ),
        IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v)) (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ r, s ≤ r →
          halfEnergyVec (2 * Real.pi / (2 * Ω)) x r ≤
            Fintype.card X * K ^ 2 * Real.exp (-(2 * β * (r - s))) * ‖x s - y s‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := ForcedOrbit.smooth_orbit_exp_stable_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0'
    hs hg
  refine ⟨c, hc, ?_⟩
  have hT : 0 < 2 * Real.pi / (2 * Ω) := by positivity
  filter_upwards [h] with ε ⟨y, hyp, hyb, hyd, δ, K, β', hδ, hβ', hdec⟩
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  refine ⟨y, hyp, hyb, hyd, fun r => (halfEnergy_periodic hT hyc hyp r).1, δ, max K 0, β', hδ,
    le_max_right _ _, hβ', fun s x hx hxs r hr => ?_⟩
  refine halfEnergyVec_le_of_decay hT hyp (le_max_right _ _) hβ'.le (fun t ht => ?_) hr
  refine (hdec s x hx hxs t ht).trans ?_
  gcongr
  exact le_max_left _ _

end Smooth

end powerlib.ParametricResonance.PeriodDoubledRecord
