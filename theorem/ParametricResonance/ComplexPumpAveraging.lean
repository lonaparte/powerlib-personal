import theorem.ParametricResonance.ForcedPumpInteraction

/-! # Second-order averaging for a complex pump from an arbitrary initial time

The rigorous second-order averaging theorem `QuadraticCubic.second_order_from` concerns the real
cosine pump `k₁ cos 2νt` on any window `[s₁, s₁ + L/ε]` (the averaged equation is autonomous and
a time shift of the periodic field keeps its period average,
`Averaging.fieldAverage_comp_add_right`). A complex pump `Re(κ e^{2jνt})` is reduced to it by the
time shift `t₀ = −arg κ/(2ν)` that aligns the pump phase and the rotation `W̄ ↦ e^{jνt₀}W̄`
(`ForcedPump.accelC_shift`, `ForcedPump.ampField_rotate`, `ForcedPump.nearId_rotate`,
`ForcedPump.vdp_shift`): this gives the complex pump from any initial time
(`complex_second_order`), and the forced response at the pump frequency from any initial time, in
particular from `t = 0`, without an alignment hypothesis (`forced_second_order_from`). The true
oscillator has only the discrete time symmetry `t ↦ t + π/ν`; a start at an arbitrary pump phase
is reached because the cosine-pump theorem itself holds on every window.

Scope.
* The oscillator in coefficient form `ẍ + εbẋ + (ν² − εd + Re(εκ e^{2jνt}))x + α₂x² + α₃x³ = u(t)`
  (`ForcedPump.accelC`; real `κ = k₁` is `DuffingMathieu.accel`), real coefficients, complex `κ`,
  `ν > 0`, `0 < ε ≤ 1`, continuous time, a solution `(x, ẋ)` on all of `ℝ`, an arbitrary input
  `u(t)` bounded by `ε²M_u` while the scaled amplitude stays in the disc `2(R + 1)`; van der Pol
  amplitude `z = e^{−jνt}(x − jẋ/ν)`, `w = z/√ε`, transformed amplitude
  `W = w − √ε u(w, t)` (`QuadraticCubic.nearId`).
* The window `[t₁, t₁ + L/ε]` starts at an arbitrary time `t₁` (an arbitrary pump phase); the
  averaged solution `W̄` is given on the window in the disc `|W̄| ≤ R` from `W̄(t₁) = W(t₁)`, as in
  `QuadraticCubic.second_order_from` (existence of `W̄` is a hypothesis). The conclusions are
  those of `QuadraticCubic.second_order_from` with `|κ|` in place of `|k₁|`: the tracking
  `|W − W̄| ≤ B`, the a-priori bound `|w| < 2(R + 1)` and the oscillation estimate on the window.
* The forced corollary: the oscillator with the additive forcing `εf₀ cos 2νt` of
  `theorem/ParametricResonance/ForcedPumpInteraction.lean`, any phasor `X` with
  `(ν² − εd − 4ν² + 2jνεb)X = f₀`, the effective pump `κ = k₁ + 2α₂X`.
* Generic mathematics, no model family.

Source: second-order averaging of the pumped oscillator with quadratic and cubic stiffness from
an arbitrary initial time `QuadraticCubic.second_order_from`
(`theorem/ParametricResonance/QuadraticCubicNormalForm.lean`); the complex pump, the time shift and
the rotations `ForcedPump.accelC_shift`, `ForcedPump.phase_align`, `ForcedPump.ampField_rotate`,
`ForcedPump.nearId_rotate`, `ForcedPump.vdp_shift`, the forced response
`ForcedPump.hasDerivAt_shift`, `ForcedPump.abs_shiftRem_le`
(`theorem/ParametricResonance/ForcedPumpInteraction.lean`); averaging with an arbitrary initial
time (Sanders–Verhulst–Murdock, *Averaging Methods in Nonlinear Dynamical Systems*, Ch. 2: the
averaged equation is autonomous).

Sharpenings.
* An alignment of the pump phase with the initial time is not needed: `forced_second_order_from`
  holds on every window, in particular from `t = 0`.

Results.
* `complex_second_order` — the complex pump `Re(εκ e^{2jνt})` on `[t₁, t₁ + L/ε]` for any `t₁`,
  with the averaged pump coefficient `jκ/(4ν)` and `B = errSecond b d |κ| …`: `|W − W̄| ≤ B`,
  `|w| < 2(R + 1)`, `|x − √ε Re(W̄ e^{jνt})| ≤ √ε (B + √ε (5|α₂|/(6ν²))(2(R + 1))²)`.
* `forced_second_order_from` — the forced response as a second pump on `[t₁, t₁ + L/ε]` for any
  `t₁`: `|x − εRe(X e^{2jνt}) − √ε Re(W̄ e^{jνt})| ≤ √ε (B + √ε (5|α₂|/(6ν²))(2(R + 1))²)`.
-/

noncomputable section
namespace powerlib.ParametricResonance.ComplexPump

open Complex Set
open DuffingMathieu (vdp accel vdpField)
open QuadraticCubic (phase nearId nearIdDeriv secondField cutSecond lipSecond remSecond errSecond
  norm_phase)
open Saturation (ampField)
open ForcedPump (accelC pumpEff resp respVel forcedDen remForced resp_eq respVel_eq)

variable {k₁ α₂ α₃ ν : ℝ}

/-! ## A complex pump from an arbitrary initial time -/

/-- **Rigorous second-order averaging for a complex pump from an arbitrary initial time.** For
`ẍ + εbẋ + (ν² − εd + Re(εκ e^{2jνt}))x + α₂x² + α₃x³ = u(t)` (`ForcedPump.accelC`, a pump of any
complex amplitude `εκ`, `ν > 0`, `0 < ε ≤ 1`), scaled amplitude `w = z/√ε` and transformed
amplitude `W = w − √ε u(w, t)`, let `W̄` solve the second-order averaged equation with the complex
pump coefficient `jκ/(4ν)`,
`W̄̇ = ε ampField (b/2) (d/(2ν)) (jκ/(4ν)) 0 β_eff W̄`, `β_eff = 3α₃/(8ν) − 5α₂²/(12ν³)`, on the
window `[t₁, t₁ + L/ε]` (any initial time `t₁`, e.g. `t₁ = 0`) in the disc `|W̄| ≤ R`, from
`W̄(t₁) = W(t₁)`, with `|w(t₁)| < 2(R + 1)`, the input bound `|u| ≤ ε²M_u` while
`|w| ≤ 2(R + 1)`, the branch condition and `B = errSecond b d |κ| … < 1`. Then on the window
`|W − W̄| ≤ B`, `|w| < 2(R + 1)` and
`|x(t) − √ε Re(W̄(t) e^{jνt})| ≤ √ε (B + √ε (5|α₂|/(6ν²)) (2(R + 1))²)`.
Proof: the time shift by `t₀ = −arg κ/(2ν)` turns the pump into the cosine pump `|κ| cos 2νs`
(`ForcedPump.accelC_shift`, `ForcedPump.phase_align`), the rotation `W̄ ↦ e^{jνt₀}W̄` turns the
pump coefficient into `j|κ|/(4ν)` (`ForcedPump.ampField_rotate`, `ForcedPump.nearId_rotate`,
`ForcedPump.vdp_shift`), and `QuadraticCubic.second_order_from` applies from `s₁ = t₁ − t₀`. -/
@[tmio T, powerlib_foundation] theorem complex_second_order (hν : 0 < ν)
    {b d R L ε Mu t₁ : ℝ} {κ : ℂ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMu : 0 ≤ Mu) {x x' u : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
    (hx' : ∀ t, HasDerivAt x'
      (accelC (ε * b) (ν ^ 2 - ε * d) ((ε : ℂ) * κ) α₃ ν t (x t) (x' t) - α₂ * x t ^ 2 + u t) t)
    (hu : ∀ t ∈ Icc t₁ (t₁ + L / ε), ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (x t) (x' t)‖ ≤ 2 * (R + 1) →
      |u t| ≤ ε ^ 2 * Mu)
    {Wbar : ℝ → ℂ}
    (hWbar : ∀ t ∈ Icc t₁ (t₁ + L / ε), HasDerivWithinAt Wbar
      (ε • ampField (b / 2) (d / (2 * ν)) (I * (κ / (4 * ν))) 0
        (3 * α₃ / (8 * ν) - 5 * α₂ ^ 2 / (12 * ν ^ 3)) (Wbar t)) (Icc t₁ (t₁ + L / ε)) t)
    (hbound : ∀ t ∈ Icc t₁ (t₁ + L / ε), ‖Wbar t‖ ≤ R)
    (h0 : ((√ε : ℝ) : ℂ)⁻¹ * vdp ν t₁ (x t₁) (x' t₁) -
      (√ε : ℂ) * nearId α₂ ν (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t₁ (x t₁) (x' t₁)) t₁ = Wbar t₁)
    (hw0 : ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν t₁ (x t₁) (x' t₁)‖ < 2 * (R + 1))
    (hbranch : 4 * (R + 1) * (√ε * (5 * |α₂| / (6 * ν ^ 2))) < 1)
    (hsmall : errSecond b d ‖κ‖ α₂ α₃ ν R L ε Mu < 1) :
    ∀ t ∈ Icc t₁ (t₁ + L / ε),
      ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (x t) (x' t) -
          (√ε : ℂ) * nearId α₂ ν (((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (x t) (x' t)) t - Wbar t‖ ≤
        errSecond b d ‖κ‖ α₂ α₃ ν R L ε Mu ∧
      ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν t (x t) (x' t)‖ < 2 * (R + 1) ∧
      |x t - √ε * (Wbar t * phase ν t).re| ≤
        √ε * (errSecond b d ‖κ‖ α₂ α₃ ν R L ε Mu +
          √ε * (5 * |α₂| / (6 * ν ^ 2)) * (2 * (R + 1)) ^ 2) := by
  set t₀ := -Complex.arg κ / (2 * ν) with ht₀def
  have ht₀ : κ * phase ν t₀ ^ 2 = (‖κ‖ : ℂ) := ForcedPump.phase_align hν.ne' κ
  have h0' := QuadraticCubic.phase_ne_zero ν t₀
  have hnκ : ‖(ε : ℂ) * κ‖ = ε * ‖κ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have ht₀ε : ((ε : ℂ) * κ) * phase ν t₀ ^ 2 = (‖(ε : ℂ) * κ‖ : ℂ) := by
    rw [mul_assoc, ht₀, hnκ]; push_cast; ring
  set xs : ℝ → ℝ := fun s => x (s + t₀) with hxs_def
  set xs' : ℝ → ℝ := fun s => x' (s + t₀) with hxs'_def
  set us : ℝ → ℝ := fun s => u (s + t₀) with hus_def
  set Ws : ℝ → ℂ := fun s => phase ν t₀ * Wbar (s + t₀) with hWs_def
  set s₁ := t₁ - t₀ with hs₁
  have hs₁t : s₁ + t₀ = t₁ := by rw [hs₁]; ring
  have hxs : ∀ s, HasDerivAt xs (xs' s) s := fun s => (hx (s + t₀)).comp_add_const s t₀
  have hxs' : ∀ s, HasDerivAt xs' (accel (ε * b) (ν ^ 2 - ε * d) (ε * ‖κ‖) α₃ ν s (xs s) (xs' s) -
      α₂ * xs s ^ 2 + us s) s := by
    intro s
    have h := (hx' (s + t₀)).comp_add_const s t₀
    rw [ForcedPump.accelC_shift ht₀ε, hnκ] at h
    exact h
  -- the scaled and the transformed amplitudes of the shifted state are rotated
  have hw : ∀ s, ((√ε : ℝ) : ℂ)⁻¹ * vdp ν s (xs s) (xs' s) =
      phase ν t₀ * (((√ε : ℝ) : ℂ)⁻¹ * vdp ν (s + t₀) (x (s + t₀)) (x' (s + t₀))) := by
    intro s
    rw [ForcedPump.vdp_shift ν s t₀]
    ring
  have hWrot : ∀ s, ((√ε : ℝ) : ℂ)⁻¹ * vdp ν s (xs s) (xs' s) -
      (√ε : ℂ) * nearId α₂ ν (((√ε : ℝ) : ℂ)⁻¹ * vdp ν s (xs s) (xs' s)) s =
      phase ν t₀ * (((√ε : ℝ) : ℂ)⁻¹ * vdp ν (s + t₀) (x (s + t₀)) (x' (s + t₀)) -
        (√ε : ℂ) * nearId α₂ ν (((√ε : ℝ) : ℂ)⁻¹ * vdp ν (s + t₀) (x (s + t₀)) (x' (s + t₀)))
          (s + t₀)) := by
    intro s
    rw [hw s, ForcedPump.nearId_rotate]
    ring
  have hnorm : ∀ s, ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν s (xs s) (xs' s)‖ =
      ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν (s + t₀) (x (s + t₀)) (x' (s + t₀))‖ := by
    intro s
    rw [hw s, norm_mul, norm_phase, one_mul]
  have hmaps : MapsTo (fun s => s + t₀) (Icc s₁ (s₁ + L / ε)) (Icc t₁ (t₁ + L / ε)) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmain := QuadraticCubic.second_order_from (b := b) (d := d) (k₁ := ‖κ‖) (α₂ := α₂)
    (α₃ := α₃) (Mu := Mu) (s₁ := s₁) (Wbar := Ws) hν hR hL hε hε1 hMu hxs hxs'
    (fun s hs hw' => by
      rw [hnorm] at hw'
      exact hu (s + t₀) (hmaps hs) hw')
    (fun s hs => by
      have hsh : HasDerivWithinAt (fun s => s + t₀) 1 (Icc s₁ (s₁ + L / ε)) s :=
        ((hasDerivAt_id s).add_const t₀).hasDerivWithinAt
      have h := ((hWbar (s + t₀) (hmaps hs)).scomp s hsh hmaps).const_mul (phase ν t₀)
      have hrot : phase ν t₀ * ampField (b / 2) (d / (2 * ν)) (I * (κ / (4 * ν))) 0
          (3 * α₃ / (8 * ν) - 5 * α₂ ^ 2 / (12 * ν ^ 3)) (Wbar (s + t₀)) =
          ampField (b / 2) (d / (2 * ν)) (I * ((‖κ‖ / (4 * ν) : ℝ) : ℂ)) 0
            (3 * α₃ / (8 * ν) - 5 * α₂ ^ 2 / (12 * ν ^ 3)) (Ws s) := by
        have e1 : Wbar (s + t₀) = (phase ν t₀)⁻¹ * Ws s := by
          simp only [hWs_def]; field_simp
        rw [e1, ForcedPump.ampField_rotate]
        congr 1
        rw [show I * (κ / (4 * ν)) * phase ν t₀ ^ 2 = I * (κ * phase ν t₀ ^ 2) / (4 * ν) by ring,
          ht₀]
        push_cast; ring
      convert h using 1
      · rfl
      rw [one_smul, Complex.real_smul, Complex.real_smul, ← hrot]
      ring)
    (fun s hs => by
      simp only [hWs_def, norm_mul, norm_phase, one_mul]
      exact hbound (s + t₀) (hmaps hs))
    (by rw [hWrot, hs₁t, h0]; simp only [hWs_def, hs₁t])
    (by rw [hnorm, hs₁t]; exact hw0) hbranch hsmall
  intro t ht
  have hs : t - t₀ ∈ Icc s₁ (s₁ + L / ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h1, h2, h3⟩ := hmain (t - t₀) hs
  rw [hWrot, sub_add_cancel] at h1
  rw [hnorm, sub_add_cancel] at h2
  simp only [hxs_def, hWs_def, sub_add_cancel] at h1 h3
  refine ⟨?_, h2, ?_⟩
  · rw [← mul_sub, norm_mul, norm_phase, one_mul] at h1
    exact h1
  · rw [show phase ν t₀ * Wbar t * phase ν (t - t₀) = Wbar t * phase ν t by
      rw [mul_comm (phase ν t₀), mul_assoc, ← ForcedPump.phase_add, add_sub_cancel]] at h3
    exact h3

/-! ## The forced response from an arbitrary initial time -/

/-- **Second-order averaging with the forced response, from an arbitrary initial time.** For
`ẍ + εbẋ + (ν² − εd + εk₁ cos 2νt)x + α₂x² + α₃x³ = εf₀ cos 2νt + u(t)` (`ν > 0`,
`0 < ε ≤ 1`), `X` a solution of the phasor equation `(ν² − εd − 4ν² + 2jνεb)X = f₀`
(`ForcedPump.forcedDen`), `κ = k₁ + 2α₂X` (`ForcedPump.pumpEff`) and the shifted state
`y = x − εRe(X e^{2jνt})` with its scaled and transformed amplitudes `w`, `W`: let `W̄` solve the
second-order averaged equation with the pump coefficient `jκ/(4ν)` on `[t₁, t₁ + L/ε]` (any
initial time, no alignment of the pump phase; e.g. `t₁ = 0`) in the disc `|W̄| ≤ R`, from
`W̄(t₁) = W(t₁)`, with `|w(t₁)| < 2(R + 1)`, the input bound, the branch condition and
`B = errSecond b d |κ| α₂ α₃ ν R L ε (M_u + remForced …) < 1`. Then on the window
`|x(t) − εRe(X e^{2jνt}) − √ε Re(W̄(t) e^{jνt})| ≤ √ε (B + √ε (5|α₂|/(6ν²)) (2(R + 1))²)`
(`ForcedPump.hasDerivAt_shift`, `ForcedPump.abs_shiftRem_le`, `complex_second_order`). -/
@[tmio T, powerlib_foundation] theorem forced_second_order_from (hν : 0 < ν)
    {b d f₀ R L ε Mu t₁ : ℝ} {X : ℂ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hMu : 0 ≤ Mu) (hX : forcedDen (ε * b) (ν ^ 2 - ε * d) ν * X = f₀)
    {x x' u : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
    (hx' : ∀ t, HasDerivAt x' (accel (ε * b) (ν ^ 2 - ε * d) (ε * k₁) α₃ ν t (x t) (x' t) -
      α₂ * x t ^ 2 + ε * f₀ * Real.cos (2 * ν * t) + u t) t)
    (hu : ∀ t ∈ Icc t₁ (t₁ + L / ε), ‖((√ε : ℝ) : ℂ)⁻¹ *
        vdp ν t (x t - ε * resp ν X t) (x' t - ε * respVel ν X t)‖ ≤ 2 * (R + 1) →
      |u t| ≤ ε ^ 2 * Mu)
    {Wbar : ℝ → ℂ}
    (hWbar : ∀ t ∈ Icc t₁ (t₁ + L / ε), HasDerivWithinAt Wbar
      (ε • ampField (b / 2) (d / (2 * ν)) (I * (pumpEff k₁ α₂ X / (4 * ν))) 0
        (3 * α₃ / (8 * ν) - 5 * α₂ ^ 2 / (12 * ν ^ 3)) (Wbar t)) (Icc t₁ (t₁ + L / ε)) t)
    (hbound : ∀ t ∈ Icc t₁ (t₁ + L / ε), ‖Wbar t‖ ≤ R)
    (h0 : ((√ε : ℝ) : ℂ)⁻¹ * vdp ν t₁ (x t₁ - ε * resp ν X t₁) (x' t₁ - ε * respVel ν X t₁) -
      (√ε : ℂ) * nearId α₂ ν (((√ε : ℝ) : ℂ)⁻¹ *
        vdp ν t₁ (x t₁ - ε * resp ν X t₁) (x' t₁ - ε * respVel ν X t₁)) t₁ = Wbar t₁)
    (hw0 : ‖((√ε : ℝ) : ℂ)⁻¹ * vdp ν t₁ (x t₁ - ε * resp ν X t₁) (x' t₁ - ε * respVel ν X t₁)‖ <
      2 * (R + 1))
    (hbranch : 4 * (R + 1) * (√ε * (5 * |α₂| / (6 * ν ^ 2))) < 1)
    (hsmall : errSecond b d ‖pumpEff k₁ α₂ X‖ α₂ α₃ ν R L ε
      (Mu + remForced k₁ α₂ α₃ R ‖X‖) < 1) :
    ∀ t ∈ Icc t₁ (t₁ + L / ε), |x t - ε * resp ν X t - √ε * (Wbar t * phase ν t).re| ≤
      √ε * (errSecond b d ‖pumpEff k₁ α₂ X‖ α₂ α₃ ν R L ε (Mu + remForced k₁ α₂ α₃ R ‖X‖) +
        √ε * (5 * |α₂| / (6 * ν ^ 2)) * (2 * (R + 1)) ^ 2) := by
  set κ := pumpEff k₁ α₂ X with hκ
  set y : ℝ → ℝ := fun t => x t - ε * resp ν X t with hy
  set y' : ℝ → ℝ := fun t => x' t - ε * respVel ν X t with hy'
  have hs0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have hrespε : ∀ t, resp ν ((ε : ℂ) * X) t = ε * resp ν X t := fun t => by
    simp only [resp_eq, mul_assoc, Complex.re_ofReal_mul]
  have hvelε : ∀ t, respVel ν ((ε : ℂ) * X) t = ε * respVel ν X t := fun t => by
    simp only [respVel_eq]; rw [← Complex.re_ofReal_mul]; congr 1; ring
  have hκε : pumpEff (ε * k₁) α₂ ((ε : ℂ) * X) = (ε : ℂ) * κ := by
    simp only [hκ, pumpEff]; push_cast; ring
  have hXε : forcedDen (ε * b) (ν ^ 2 - ε * d) ν * ((ε : ℂ) * X) = ((ε * f₀ : ℝ) : ℂ) := by
    rw [mul_left_comm, hX]; push_cast; ring
  have hyd : ∀ t, HasDerivAt y (y' t) t := fun t =>
    (hx t).sub ((ForcedPump.hasDerivAt_resp ν X t).const_mul ε)
  have hyd' : ∀ t, HasDerivAt y' (accelC (ε * b) (ν ^ 2 - ε * d) ((ε : ℂ) * κ) α₃ ν t (y t) (y' t) -
      α₂ * y t ^ 2 + (ForcedPump.shiftRem (ε * k₁) α₂ α₃ ν ((ε : ℂ) * X) t (y t) + u t)) t := by
    intro t
    have h := ForcedPump.hasDerivAt_shift (k₁ := ε * k₁) (α₂ := α₂) (α₃ := α₃) hXε (x := x)
      (x' := x') (u := u) hx' t
    simp only [hrespε, hvelε, hκε] at h
    exact h
  have hrem0 : 0 ≤ remForced k₁ α₂ α₃ R ‖X‖ := by unfold remForced; positivity
  have hmain := complex_second_order (b := b) (d := d) (κ := κ) (α₂ := α₂) (α₃ := α₃)
    (Mu := Mu + remForced k₁ α₂ α₃ R ‖X‖) (t₁ := t₁) (Wbar := Wbar) hν hR hL hε hε1
    (by linarith) hyd hyd'
    (fun t ht hw => by
      have hu' := hu t ht hw
      have hyb : |y t| ≤ √ε * (2 * (R + 1)) :=
        (ForcedPump.abs_le_scaled hε ν t _ (y' t)).trans (mul_le_mul_of_nonneg_left hw hs0.le)
      have hr := ForcedPump.abs_shiftRem_le (k₁ := k₁) (α₂ := α₂) (α₃ := α₃) (ν := ν) hε hε1 hR
        X t hyb
      calc |ForcedPump.shiftRem (ε * k₁) α₂ α₃ ν ((ε : ℂ) * X) t (y t) + u t| ≤
            |ForcedPump.shiftRem (ε * k₁) α₂ α₃ ν ((ε : ℂ) * X) t (y t)| + |u t| :=
            abs_add_le _ _
        _ ≤ ε ^ 2 * remForced k₁ α₂ α₃ R ‖X‖ + ε ^ 2 * Mu := add_le_add hr hu'
        _ = ε ^ 2 * (Mu + remForced k₁ α₂ α₃ R ‖X‖) := by ring)
    hWbar hbound h0 hw0 hbranch hsmall
  intro t ht
  exact (hmain t ht).2.2

end powerlib.ParametricResonance.ComplexPump
