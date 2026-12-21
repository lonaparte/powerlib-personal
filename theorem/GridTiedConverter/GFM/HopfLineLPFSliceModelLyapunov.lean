import theorem.GridTiedConverter.GFM.HopfLineLPFSliceModelData

/-! # The VSM with a power filter on the zero-current slice, part `ModelLyapunov`

Part `ModelLyapunov` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Model.isCriticalPair_slice` — **The critical pair of a slice model**: at a Hopf point of its
  quintic at `ω`, a balanced physical model on the zero-current slice has the critical pair
  (`Model.sliceQ`, `Model.sliceP`) (the slice pattern in the scaled coordinates,
  `NormalForm.LyapunovCoefficient.isCriticalPair_conj`).
* `Model.firstLyapunov_slice` — **The first Lyapunov coefficient on the zero-current slice in closed
  form**: for a physical model on the slice (`δ* = 0`, `V = E`) with a Hopf point of its quintic at
  `ω` (`Line.VSMLPF.Model.HopfAt`), at (`Model.sliceQ`, `Model.sliceP`),
  `ℓ₁ = −9 ω⁷ (ω² + d²) ((σ² + w² − ω²)² + 4σ²ω²) 𝔅 / (|Ĉ|² |χ̂|²)`, `d = D/M`, `σ = R/L`, `w = ω₀`,
  `𝔅 = Line.VSMLPF.sliceBautin d σ w ω`, `Ĉ = slicePairRe + i slicePairIm`,
  `χ̂ = sliceShiftRe + i sliceShiftIm` (the pairing `⟨p̃, q⟩` and `χ(2iω)` times
  `Q_c = d (σ² + w² − ω²) − 2σω²`, the filter bandwidth `ω_c` and the gain `E²/(M L)` eliminated by
  the two Hopf relations).
* `Internal.sl_prefactor_pos` — The prefactor of the closed form is positive at a slice Hopf point.
* `Model.sign_firstLyapunov_slice` — **The sign law on the zero-current slice**: for every critical
  pair at a Hopf point of a balanced physical slice model, `sign ℓ₁ = −sign 𝔅(D/M, R/L, ω₀, ω)`
  (`Line.VSMLPF.sliceBautin`).
* `mem_den_locallyAsymptoticallyStable_of_sliceBautin_pos` — **Supercritical slice Hopf points are
  locally asymptotically stable**: a balanced physical slice model with a Hopf point at `ω` and
  `𝔅(D/M, R/L, ω₀, ω) > 0` is locally asymptotically stable.
* `mem_den_unstable_of_sliceBautin_neg` — **Subcritical slice Hopf points are unstable**: a balanced
  physical slice model with a Hopf point at `ω` and `𝔅(D/M, R/L, ω₀, ω) < 0` is unstable.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
namespace Internal
end Internal
open Internal

/-- **The critical pair of a slice model**: at a Hopf point of its quintic at `ω`, a balanced
physical model on the zero-current slice has the critical pair (`Model.sliceQ`,
`Model.sliceP`) (the slice pattern in the scaled coordinates,
`NormalForm.LyapunovCoefficient.isCriticalPair_conj`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.isCriticalPair_slice {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω) :
    IsCriticalPair m.field 0 ω (m.sliceQ ω) (m.sliceP ω) := by
  obtain ⟨h1, h2, k4, k0, kg⟩ := sl_hopf hp hs hH
  obtain ⟨hd, hσ, hG⟩ := sl_pos hp
  obtain ⟨hJ, -, -⟩ := sl_data hp hs
  have hM := hp.2.1.ne'
  have hL := hp.1.L.ne'
  have hE := hp.1.E.ne'
  set T := agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hM) (div_ne_zero hL hE)
  have hf : (fun z => T (m.field (T.symm z))) 0 = 0 := by simp [sl_equilibrium hp hb]
  have hc := sl_isCriticalPair hH.1 h1 h2 (sl_pairing_ne hH.1 hp.1.ω0 hd hσ hG h1 h2) hf hJ
  have h := isCriticalPair_conj T.symm hc
  have e : (fun z => T.symm ((fun z => T (m.field (T.symm z))) (T.symm.symm z))) = m.field := by
    funext z
    simp
  rw [e, map_zero, agT_symm_cmat, ContinuousLinearEquiv.symm_symm, agT_transpose, neg_zero,
    angleRead_zero, angleRead_zero, inv_inv, inv_div] at h
  exact h

/-- **The first Lyapunov coefficient on the zero-current slice in closed form**: for a physical
model on the slice (`δ* = 0`, `V = E`) with a Hopf point of its quintic at `ω`
(`Line.VSMLPF.Model.HopfAt`), at (`Model.sliceQ`, `Model.sliceP`),
`ℓ₁ = −9 ω⁷ (ω² + d²) ((σ² + w² − ω²)² + 4σ²ω²) 𝔅 / (|Ĉ|² |χ̂|²)`, `d = D/M`, `σ = R/L`,
`w = ω₀`, `𝔅 = Line.VSMLPF.sliceBautin d σ w ω`, `Ĉ = slicePairRe + i slicePairIm`,
`χ̂ = sliceShiftRe + i sliceShiftIm` (the pairing `⟨p̃, q⟩` and `χ(2iω)` times
`Q_c = d (σ² + w² − ω²) − 2σω²`, the filter bandwidth `ω_c` and the gain `E²/(M L)` eliminated by
the two Hopf relations). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.firstLyapunov_slice {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω) :
    firstLyapunov m.field 0 ω (m.sliceQ ω) (m.sliceP ω) =
      -(9 * ω ^ 7 * (ω ^ 2 + (m.g.D / m.g.M) ^ 2) *
          (((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2) ^ 2 + 4 * (m.g.R / m.g.L) ^ 2 * ω ^ 2) /
        ((slicePairRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
            slicePairIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2) *
          (sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
            sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2))) *
        sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω := by
  obtain ⟨h1, h2, k4, k0, kg⟩ := sl_hopf hp hs hH
  obtain ⟨hd, hσ, hG⟩ := sl_pos hp
  obtain ⟨hJ, hB, hC⟩ := sl_data hp hs
  obtain ⟨hA, h2'⟩ := sl_isUnit hp hH
  have hM := hp.2.1.ne'
  have hL := hp.1.L.ne'
  have hE := hp.1.E.ne'
  set T := agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hM) (div_ne_zero hL hE)
  rw [← firstLyapunov_conj T m.field 0 ω (m.sliceQ ω) (m.sliceP ω), map_zero, agT_cmat,
    agT_symm_transpose, angleRead_zero, angleRead_zero, Model.sliceQ, Model.sliceP,
    sliceScale_sliceScale, sliceScale_sliceScale, inv_mul_cancel₀ hM, div_mul_div_cancel₀ hE,
    div_self hL, inv_inv, mul_inv_cancel₀ hM, inv_div, div_mul_div_cancel₀ hL, div_self hE,
    sliceScale_one, sliceScale_one]
  exact sl_firstLyapunov hH.1 hp.1.ω0 hd hσ hG h1 h2 k4 k0 kg hJ hB hC hA h2'

/-- The prefactor of the closed form is positive at a slice Hopf point. -/
@[tmio M, powerlib_domain] theorem Internal.sl_prefactor_pos {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω) :
    0 < 9 * ω ^ 7 * (ω ^ 2 + (m.g.D / m.g.M) ^ 2) *
          (((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2) ^ 2 + 4 * (m.g.R / m.g.L) ^ 2 * ω ^ 2) /
        ((slicePairRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
            slicePairIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2) *
          (sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
            sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2)) := by
  obtain ⟨h1, h2, k4, k0, kg⟩ := sl_hopf hp hs hH
  obtain ⟨hd, hσ, hG⟩ := sl_pos hp
  have hω := hH.1
  have hQ := sl_Qc_pos hG h1 h2
  have hCr := sl_pairRe_pos hω hp.1.ω0 hd hσ hQ
  have hτ : 0 < (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hσ (sq_nonneg ω)]
  have hX : 0 < sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
      sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 := by
    rcases (add_nonneg (sq_nonneg (sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω))
      (sq_nonneg (sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω))).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1c : (m.g.ωc : ℂ) * (((m.g.D / m.g.M : ℝ) : ℂ) * (((m.g.R / m.g.L : ℝ) : ℂ) ^ 2 +
          (m.g.ω0 : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * ((m.g.R / m.g.L : ℝ) : ℂ) * ω ^ 2) =
          (ω : ℂ) ^ 2 * (((m.g.R / m.g.L : ℝ) : ℂ) ^ 2 + (m.g.ω0 : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
            2 * ((m.g.R / m.g.L : ℝ) : ℂ) * ((m.g.D / m.g.M : ℝ) : ℂ)) := by exact_mod_cast h1
      have h2c : (m.g.ωc : ℂ) * ((m.g.E ^ 2 / (m.g.M * m.g.L) : ℝ) : ℂ) * m.g.ω0 =
          (ω : ℂ) ^ 2 * ((((m.g.D / m.g.M : ℝ) : ℂ) + m.g.ωc) * (((m.g.R / m.g.L : ℝ) : ℂ) ^ 2 +
            (m.g.ω0 : ℂ) ^ 2 - (ω : ℂ) ^ 2) + 2 * ((m.g.R / m.g.L : ℝ) : ℂ) *
              (((m.g.D / m.g.M : ℝ) : ℂ) * m.g.ωc - (ω : ℂ) ^ 2)) := by exact_mod_cast h2
      have eX := sl_X (j := I) h1c h2c
      rw [sliceShiftRe_cast, sliceShiftIm_cast] at eX
      have hr : sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω = 0 := by
        nlinarith [sq_nonneg (sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω)]
      have hi : sliceShiftIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω = 0 := by
        nlinarith [sq_nonneg (sliceShiftRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω)]
      rw [hr, hi] at eX
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at eX
      have hQc : ((m.g.D / m.g.M : ℝ) : ℂ) * (((m.g.R / m.g.L : ℝ) : ℂ) ^ 2 + (m.g.ω0 : ℂ) ^ 2 -
          (ω : ℂ) ^ 2) - 2 * ((m.g.R / m.g.L : ℝ) : ℂ) * ω ^ 2 ≠ 0 := by
        exact_mod_cast hQ.ne'
      exact mul_ne_zero hQc (sl_chi_ne hω h1 h2 k4 k0 kg) eX
  have hC : 0 < slicePairRe (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 +
      slicePairIm (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω ^ 2 := by positivity
  positivity

/-- **The sign law on the zero-current slice**: for every critical pair at a Hopf point of a
balanced physical slice model, `sign ℓ₁ = −sign 𝔅(D/M, R/L, ω₀, ω)`
(`Line.VSMLPF.sliceBautin`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sign_firstLyapunov_slice {m : Model}
    (hp : Meets m .physical) (hb : Meets m .balanced) (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω)
    {q p : Fin 5 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p) :
    SignType.sign (firstLyapunov m.field 0 ω q p) =
      -SignType.sign (sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω) := by
  rw [m.sign_firstLyapunov_eq_of_hopfAt hH (m.isCriticalPair_slice hp hb hs hH) hcp,
    m.firstLyapunov_slice hp hs hH, sign_mul,
    sign_neg (neg_neg_of_pos (sl_prefactor_pos hp hs hH))]
  simp

/-- **Supercritical slice Hopf points are locally asymptotically stable**: a balanced physical
slice model with a Hopf point at `ω` and `𝔅(D/M, R/L, ω₀, ω) > 0` is locally asymptotically
stable. -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_of_sliceBautin_pos
    (m : Model) (hp : Meets m .physical) (hb : Meets m .balanced) (hs : m.OnSlice) {ω : ℝ}
    (hH : m.HopfAt ω) (hB : 0 < sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  have hcp := m.isCriticalPair_slice hp hb hs hH
  have hs' := m.sign_firstLyapunov_slice hp hb hs hH hcp
  rw [sign_pos hB] at hs'
  exact mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg m hH hcp
    (sign_eq_neg_one_iff.mp hs')

/-- **Subcritical slice Hopf points are unstable**: a balanced physical slice model with a Hopf
point at `ω` and `𝔅(D/M, R/L, ω₀, ω) < 0` is unstable. -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_sliceBautin_neg (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω)
    (hB : sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  have hcp := m.isCriticalPair_slice hp hb hs hH
  have hs' := m.sign_firstLyapunov_slice hp hb hs hH hcp
  rw [sign_neg hB, neg_neg] at hs'
  exact mem_den_unstable_of_firstLyapunov_pos m hH hcp (sign_eq_one_iff.mp hs')


end VSMLPF
end powerlib.GFM.Line
