import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthWitnessDelta10

/-! # The boundary layer decided symbolically: the witness family, part `Signs`

Part `Signs` of the proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`.

Source: proof split of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model
boundary, the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.

Results
* `blR8_neg` — `R₈ < 0` on `(0, 1/5]` (Bernstein coefficients on `[0, 1/5]`, all negative).
* `blR6_neg_left` — `R₆ < 0` on `[1/5, 99/40]` (Bernstein coefficients, all negative).
* `blR6_neg_right` — `R₆ < 0` on `[99/40, 19/4]` (Bernstein coefficients, all negative).
* `blThresholdPoly_neg` — `R < 0` on `[19/4, 107/20]` (Bernstein coefficients, all negative).
* `blR4_pos` — `R₄` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive).
* `blR6_pos` — `R₆` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive).
* `blR8_pos` — `R₈` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouth`; the model boundary
  is stated in `theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerRouthCore`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

/-- `R₈ < 0` on `(0, 1/5]` (Bernstein coefficients on `[0, 1/5]`, all negative). -/
@[tmio M, powerlib_domain] theorem blR8_neg {t : ℝ} (h1 : 0 < t)
    (h2 : t ≤ (1 / 5)) : blR8 t < 0 := by
  have hpos : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      0 <
        4665600000000 * y ^ 10 + 41250726900000 * x * y ^ 9 + 160737358908000 * x ^ 2 * y ^ 8
        + 362075764840212 * x ^ 3 * y ^ 7 + (12979362613808574 / 25) * x ^ 4 * y ^ 6
        + (61358597257724551 / 125) * x ^ 5 * y ^ 5
        + (4774646100077558688 / 15625) * x ^ 6 * y ^ 4
        + (9418986971360351524 / 78125) * x ^ 7 * y ^ 3
        + (10669685689550750756 / 390625) * x ^ 8 * y ^ 2
        + (1062580070154877941 / 390625) * x ^ 9 * y + (3632334825281534 / 390625) * x ^ 10 := by
    intro x y hx hy hxy
    rcases hx.lt_or_eq with hx' | hx'
    · positivity
    · have hy' : 0 < y := by linarith
      positivity
  have key : blR8 t * ((1 / 5) - 0) ^ 10 = -(
      4665600000000 * ((1 / 5) - t) ^ 10 + 41250726900000 * t * ((1 / 5) - t) ^ 9
      + 160737358908000 * t ^ 2 * ((1 / 5) - t) ^ 8 + 362075764840212 * t ^ 3 * ((1 / 5) - t) ^ 7
      + (12979362613808574 / 25) * t ^ 4 * ((1 / 5) - t) ^ 6
      + (61358597257724551 / 125) * t ^ 5 * ((1 / 5) - t) ^ 5
      + (4774646100077558688 / 15625) * t ^ 6 * ((1 / 5) - t) ^ 4
      + (9418986971360351524 / 78125) * t ^ 7 * ((1 / 5) - t) ^ 3
      + (10669685689550750756 / 390625) * t ^ 8 * ((1 / 5) - t) ^ 2
      + (1062580070154877941 / 390625) * t ^ 9 * ((1 / 5) - t)
      + (3632334825281534 / 390625) * t ^ 10) := by
    unfold blR8; ring
  have hS := hpos t ((1 / 5) - t) (by linarith) (by linarith) (by linarith)
  have hc : (0 : ℝ) < ((1 / 5) - 0) ^ 10 := by norm_num
  nlinarith

/-- `R₆ < 0` on `[1/5, 99/40]` (Bernstein coefficients, all negative). -/
@[tmio M, powerlib_domain] theorem blR6_neg_left {t : ℝ} (h1 : (1 / 5) ≤ t)
    (h2 : t ≤ (99 / 40)) : blR6 t < 0 := by
  have hpos : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      0 <
        (25088707159 / 3125) * y ^ 7 + (26715526704566 / 3125) * x * y ^ 6
        + (11547195545781 / 250) * x ^ 2 * y ^ 5 + (14785392594600467 / 160000) * x ^ 3 * y ^ 4
        + (232085571738983389 / 2560000) * x ^ 4 * y ^ 3
        + (3394054655558868693 / 51200000) * x ^ 5 * y ^ 2
        + (1262812004220933201 / 25600000) * x ^ 6 * y + (614297280190593813 / 40960000) * x ^ 7
          := by
    intro x y hx hy hxy
    rcases hx.lt_or_eq with hx' | hx'
    · positivity
    · have hy' : 0 < y := by linarith
      positivity
  have key : blR6 t * ((99 / 40) - (1 / 5)) ^ 7 = -(
      (25088707159 / 3125) * ((99 / 40) - t) ^ 7
      + (26715526704566 / 3125) * (t - (1 / 5)) * ((99 / 40) - t) ^ 6
      + (11547195545781 / 250) * (t - (1 / 5)) ^ 2 * ((99 / 40) - t) ^ 5
      + (14785392594600467 / 160000) * (t - (1 / 5)) ^ 3 * ((99 / 40) - t) ^ 4
      + (232085571738983389 / 2560000) * (t - (1 / 5)) ^ 4 * ((99 / 40) - t) ^ 3
      + (3394054655558868693 / 51200000) * (t - (1 / 5)) ^ 5 * ((99 / 40) - t) ^ 2
      + (1262812004220933201 / 25600000) * (t - (1 / 5)) ^ 6 * ((99 / 40) - t)
      + (614297280190593813 / 40960000) * (t - (1 / 5)) ^ 7) := by
    unfold blR6; ring
  have hS := hpos (t - (1 / 5)) ((99 / 40) - t) (by linarith) (by linarith) (by linarith)
  have hc : (0 : ℝ) < ((99 / 40) - (1 / 5)) ^ 7 := by norm_num
  nlinarith

/-- `R₆ < 0` on `[99/40, 19/4]` (Bernstein coefficients, all negative). -/
@[tmio M, powerlib_domain] theorem blR6_neg_right {t : ℝ} (h1 : (99 / 40) ≤ t)
    (h2 : t ≤ (19 / 4)) : blR6 t < 0 := by
  have hpos : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      0 <
        (614297280190593813 / 40960000) * y ^ 7 + (16449156789787050651 / 102400000) * x * y ^ 6
        + (18793890487134411117 / 25600000) * x ^ 2 * y ^ 5
        + (4638272134050243479 / 2560000) * x ^ 3 * y ^ 4
        + (1292680751571065997 / 512000) * x ^ 4 * y ^ 3
        + (96006339477905283 / 51200) * x ^ 5 * y ^ 2 + (372880324741799 / 640) * x ^ 6 * y
        + (320175110469 / 64) * x ^ 7 := by
    intro x y hx hy hxy
    rcases hx.lt_or_eq with hx' | hx'
    · positivity
    · have hy' : 0 < y := by linarith
      positivity
  have key : blR6 t * ((19 / 4) - (99 / 40)) ^ 7 = -(
      (614297280190593813 / 40960000) * ((19 / 4) - t) ^ 7
      + (16449156789787050651 / 102400000) * (t - (99 / 40)) * ((19 / 4) - t) ^ 6
      + (18793890487134411117 / 25600000) * (t - (99 / 40)) ^ 2 * ((19 / 4) - t) ^ 5
      + (4638272134050243479 / 2560000) * (t - (99 / 40)) ^ 3 * ((19 / 4) - t) ^ 4
      + (1292680751571065997 / 512000) * (t - (99 / 40)) ^ 4 * ((19 / 4) - t) ^ 3
      + (96006339477905283 / 51200) * (t - (99 / 40)) ^ 5 * ((19 / 4) - t) ^ 2
      + (372880324741799 / 640) * (t - (99 / 40)) ^ 6 * ((19 / 4) - t)
      + (320175110469 / 64) * (t - (99 / 40)) ^ 7) := by
    unfold blR6; ring
  have hS := hpos (t - (99 / 40)) ((19 / 4) - t) (by linarith) (by linarith) (by linarith)
  have hc : (0 : ℝ) < ((19 / 4) - (99 / 40)) ^ 7 := by norm_num
  nlinarith

/-- `R < 0` on `[19/4, 107/20]` (Bernstein coefficients, all negative). -/
@[tmio M, powerlib_domain] theorem blThresholdPoly_neg {t : ℝ} (h1 : (19 / 4) ≤ t)
    (h2 : t ≤ (107 / 20)) : blThresholdPoly t < 0 := by
  have hpos : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      0 <
        (41570762755904261228711 / 4096) * y ^ 11
        + (2523281169962290415632247 / 20480) * x * y ^ 10
        + (69186707458883384266697333 / 102400) * x ^ 2 * y ^ 9
        + (1130908869904267625727657117 / 512000) * x ^ 3 * y ^ 8
        + (6119913715324900623936936411 / 1280000) * x ^ 4 * y ^ 7
        + (46025016656299988485444897659 / 6400000) * x ^ 5 * y ^ 6
        + (245245486110262416631939496493 / 32000000) * x ^ 6 * y ^ 5
        + (924993627077719334371622149317 / 160000000) * x ^ 7 * y ^ 4
        + (4833753471641529738739014259731 / 1600000000) * x ^ 8 * y ^ 3
        + (8317583464320739878560722124611 / 8000000000) * x ^ 9 * y ^ 2
        + (1692282773209500466688277191309 / 8000000000) * x ^ 10 * y
        + (153643358080315100063752364689 / 8000000000) * x ^ 11 := by
    intro x y hx hy hxy
    rcases hx.lt_or_eq with hx' | hx'
    · positivity
    · have hy' : 0 < y := by linarith
      positivity
  have key : blThresholdPoly t * ((107 / 20) - (19 / 4)) ^ 11 = -(
      (41570762755904261228711 / 4096) * ((107 / 20) - t) ^ 11
      + (2523281169962290415632247 / 20480) * (t - (19 / 4)) * ((107 / 20) - t) ^ 10
      + (69186707458883384266697333 / 102400) * (t - (19 / 4)) ^ 2 * ((107 / 20) - t) ^ 9
      + (1130908869904267625727657117 / 512000) * (t - (19 / 4)) ^ 3 * ((107 / 20) - t) ^ 8
      + (6119913715324900623936936411 / 1280000) * (t - (19 / 4)) ^ 4 * ((107 / 20) - t) ^ 7
      + (46025016656299988485444897659 / 6400000) * (t - (19 / 4)) ^ 5 * ((107 / 20) - t) ^ 6
      + (245245486110262416631939496493 / 32000000) * (t - (19 / 4)) ^ 6 * ((107 / 20) - t) ^ 5
      + (924993627077719334371622149317 / 160000000) * (t - (19 / 4)) ^ 7 * ((107 / 20) - t) ^ 4
      + (4833753471641529738739014259731 / 1600000000) * (t - (19 / 4)) ^ 8 * ((107 / 20) - t) ^ 3
      + (8317583464320739878560722124611 / 8000000000) * (t - (19 / 4)) ^ 9 * ((107 / 20) - t) ^ 2
      + (1692282773209500466688277191309 / 8000000000) * (t - (19 / 4)) ^ 10 * ((107 / 20) - t)
      + (153643358080315100063752364689 / 8000000000) * (t - (19 / 4)) ^ 11) := by
    unfold blThresholdPoly; ring
  have hS := hpos (t - (19 / 4)) ((107 / 20) - t) (by linarith) (by linarith) (by linarith)
  have hc : (0 : ℝ) < ((107 / 20) - (19 / 4)) ^ 11 := by norm_num
  nlinarith

/-- `R₄` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive). -/
@[tmio M, powerlib_domain] theorem blR4_pos {t : ℝ} (h : 29 / 5 ≤ t) : 0 < blR4 t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 <
      (322090891 / 125) + (47195913 / 25) * u + 503177 * u ^ 2 + 57827 * u ^ 3 + 2420 * u ^ 4
        := fun u hu => by positivity
  have key : blR4 t =
      (322090891 / 125) + (47195913 / 25) * (t - 29 / 5) + 503177 * (t - 29 / 5) ^ 2
      + 57827 * (t - 29 / 5) ^ 3 + 2420 * (t - 29 / 5) ^ 4 := by
    unfold blR4; ring
  rw [key]; exact hpos _ (by linarith)

/-- `R₆` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive). -/
@[tmio M, powerlib_domain] theorem blR6_pos {t : ℝ} (h : 29 / 5 ≤ t) : 0 < blR6 t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 <
      (2476582651791369 / 3125) + (967695130358696 / 625) * u + (133997060024952 / 125) * u ^ 2
      + (1870609141998 / 5) * u ^ 3 + 73518817067 * u ^ 4 + 8270342346 * u ^ 5 + 498189120 * u ^ 6
      + 12487200 * u ^ 7 := fun u hu => by positivity
  have key : blR6 t =
      (2476582651791369 / 3125) + (967695130358696 / 625) * (t - 29 / 5)
      + (133997060024952 / 125) * (t - 29 / 5) ^ 2 + (1870609141998 / 5) * (t - 29 / 5) ^ 3
      + 73518817067 * (t - 29 / 5) ^ 4 + 8270342346 * (t - 29 / 5) ^ 5
      + 498189120 * (t - 29 / 5) ^ 6 + 12487200 * (t - 29 / 5) ^ 7 := by
    unfold blR6; ring
  rw [key]; exact hpos _ (by linarith)

/-- `R₈` is positive on `[29/5, ∞)` (all Taylor coefficients at `29/5` positive). -/
@[tmio M, powerlib_domain] theorem blR8_pos {t : ℝ} (h : 29 / 5 ≤ t) : 0 < blR8 t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 <
      (30926598556365312008494 / 390625) + (62430883521717156332977 / 78125) * u
      + (18759182546182125966131 / 15625) * u ^ 2 + (515906662677476203512 / 625) * u ^ 3
      + (204761856834243123504 / 625) * u ^ 4 + (2057878553398779833 / 25) * u ^ 5
      + (339591063742956503 / 25) * u ^ 6 + (7373407599242474 / 5) * u ^ 7
      + 101757227024520 * u ^ 8 + 4057506134880 * u ^ 9 + 71367542400 * u ^ 10
        := fun u hu => by positivity
  have key : blR8 t =
      (30926598556365312008494 / 390625) + (62430883521717156332977 / 78125) * (t - 29 / 5)
      + (18759182546182125966131 / 15625) * (t - 29 / 5) ^ 2
      + (515906662677476203512 / 625) * (t - 29 / 5) ^ 3
      + (204761856834243123504 / 625) * (t - 29 / 5) ^ 4
      + (2057878553398779833 / 25) * (t - 29 / 5) ^ 5
      + (339591063742956503 / 25) * (t - 29 / 5) ^ 6 + (7373407599242474 / 5) * (t - 29 / 5) ^ 7
      + 101757227024520 * (t - 29 / 5) ^ 8 + 4057506134880 * (t - 29 / 5) ^ 9
      + 71367542400 * (t - 29 / 5) ^ 10 := by
    unfold blR8; ring
  rw [key]; exact hpos _ (by linarith)


end powerlib.GFM.FullModel
