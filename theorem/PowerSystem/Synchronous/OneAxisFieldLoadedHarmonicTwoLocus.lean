import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoLocus02

/-! # The loaded one-axis machine: `harmG G 2` on the threshold as a positive multiple of `G̃`

`Loaded.harmG_two_closed` gives `harmG harmData 2 = qHR / qHD` in the reduced variables
`w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`, `α = K₁δ/(2H)`, `β = K₁E/(2H)`,
`γ = K₄δ/T'_{d0}`, `α₂ = K₁δδ/(2H)`, `β₂ = K₁δE/(2H)`, `γ₂ = K₄δδ/T'_{d0}`, `α₃ = K₁δδδ/(2H)`,
`k = D̂/(2H)`, `V = V̂/T'_{d0}`. For the one-axis machine these are not independent: with
`t = cot δ₀` and `x = ω₀K₁δ/(2H)`,
* `β = −c t`, `γ = −d t`, `β₂ = c`, `γ₂ = d` (the slopes of `thresholdSign_eq`), with
  `d = −K₄/T'_{d0} = D/(w c)`, `D = −(e + s)(e² + ν²)` (the Hopf relation);
* `K₁δδ (3t² + 1) = 3K₁δ t³ − 3K₁δ t − 4K₁` and `K₁δδδ (3t² + 1) = −K₁δ (3t² + 1) −
  12 t (K₁ + K₁δ t)` (`Loaded.K1δδ_locus`, `Loaded.K1δδδ_locus`: `K₁` and its `δ`-derivatives
  are combinations of `cos δ₀`, `cos 2δ₀` and `sin δ₀`, `sin 2δ₀`), so that with
  `κ = ω₀K₁/(2H) = ν² + (s + e) e` (the Hopf condition) `α = x/w`,
  `α₂ = A₂/(w (3t² + 1))`, `α₃ = A₃/(w (3t² + 1))` (`a2L`, `a3L`);
* on the threshold `k² W_d = (w c V)² W` (`wD`, `wL`; the closed form of the threshold of
  `orbit_at_threshold_third`).
Substituting (`HarmTwoLocus.qHR_locus`) and collecting (`HarmTwoLocus.locus_G`):
`harmG harmData 2 = (w c V)⁴ K G̃ / (W_d² (3t² + 1)² qHD)` with `K = locK > 0` and the
polynomial `G̃ = gTil(e, s, ν, t, x)` (`Loaded.harmG_two_locus`). So on the threshold the sign of
`harmG harmData 2` is the sign of `G̃`.

Scope.
* The loaded one-axis machine at its Hopf point on the threshold, under the hypotheses of
  `Loaded.harmG_two_closed` and the closed-form threshold `hthr'` of `orbit_at_threshold_third`;
  `Q = 0` is not used here. The sign of `G̃` on `Q = 0`:
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoStable.lean`.

Source: `Loaded.harmG_two_closed` (`OneAxisFieldLoadedHarmonicTwoClosed`);
`Loaded.thresholdSign_eq`, `Loaded.orbit_at_threshold_third` (`OneAxisFieldLoaded`);
`HarmTwoLocus.locF0_eq` … (`OneAxisFieldLoadedHarmonicTwoLocus01`), `HarmTwoLocus.locus_G`
(`OneAxisFieldLoadedHarmonicTwoLocus02`); P. Kundur, *Power System Stability and Control* (1994)
§12.3 (the one-axis coefficients `K₁ … K₄`).

Results.
* `HarmTwoLocus.qHR_locus` — `qHR` on the one-axis locus and the threshold, cleared of
  denominators.
* `Loaded.K1δδ_locus`, `Loaded.K1δδδ_locus` — the curvatures `K₁δδ`, `K₁δδδ` through `K₁`, `K₁δ`
  and `cot δ₀`.
* `Loaded.harmG_two_locus` — `harmG harmData 2 = (w c V)⁴ K G̃ / (W_d² (3t² + 1)² qHD)` on the
  threshold.

Corrections.
None: an extension (the sign of `harmG harmData 2` on the threshold).

Family and connection conclusions.
None: algebra of the harmonic data of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open HarmTwoChain HarmTwoLocus
open powerlib.ParametricResonance
open CoupledThirdOrder (harmG)

namespace HarmTwoLocus

/-- **`qHR` on the one-axis locus and the threshold.** With `α = x/w`, `β = −c t`,
`γ = −d t`, `α₂ = A₂/(w (3t² + 1))`, `β₂ = c`, `γ₂ = d`, `α₃ = A₃/(w (3t² + 1))`,
`d = D/(w c)` and `k² W_d = (w c V)² W`:
`qHR · W_d² (3t² + 1)² = (w c V)⁴ (W_d² F₀ + W_d W F₁ + W² F₂)`. -/
@[tmio M, powerlib_domain] theorem qHR_locus (w c e s ν t x k V : ℝ) (hw : w ≠ 0) (hc : c ≠ 0)
    (hk : k ^ 2 * wD s ν = (w * c * V) ^ 2 * wL e s ν t x) (hWd : wD s ν ≠ 0) :
    qHR w c e s ν (x / w) (-c * t) (-(dL e s ν / (w * c)) * t)
        (a2L e s ν t x / (w * (3 * t ^ 2 + 1))) c (dL e s ν / (w * c))
        (a3L e s ν t x / (w * (3 * t ^ 2 + 1))) k V * wD s ν ^ 2 * (3 * t ^ 2 + 1) ^ 2 =
      (w * c * V) ^ 4 * (wD s ν ^ 2 * locF0 e s ν t x +
        wD s ν * wL e s ν t x * locF1 e s ν t x + wL e s ν t x ^ 2 * locF2 e s ν t x) := by
  have hP : 3 * t ^ 2 + 1 ≠ 0 := by positivity
  have hk2 : k ^ 2 = (w * c * V) ^ 2 * wL e s ν t x / wD s ν := by
    rw [eq_div_iff hWd, hk]
  have hk4 : k ^ (4:ℕ) = ((w * c * V) ^ 2 * wL e s ν t x / wD s ν) ^ 2 := by
    rw [← hk2]; ring
  simp only [qHR, locF0, locF1, locF2]
  rw [hk4, hk2]
  field_simp
  ring

end HarmTwoLocus

namespace Loaded

variable (m : Loaded)

/-- **`K₁δδ` on the one-axis machine**: with `t = cot δ₀`,
`K₁δδ (3t² + 1) = 3K₁δ t³ − 3K₁δ t − 4K₁` (for `sin δ₀ ≠ 0`). -/
@[tmio M, powerlib_domain] theorem K1δδ_locus (hs : Real.sin m.δ0 ≠ 0) :
    m.K1δδ * (3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1) =
      3 * m.K1δ * (Real.cos m.δ0 / Real.sin m.δ0) ^ 3 -
        3 * m.K1δ * (Real.cos m.δ0 / Real.sin m.δ0) - 4 * m.K1 := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.cos m.δ0 / Real.sin m.δ0 := ⟨_, rfl⟩
  rw [← ht]
  have htS : t * Real.sin m.δ0 = Real.cos m.δ0 := by rw [ht]; field_simp
  simp only [K1δδ, K1δ, K1, base, OneAxis.Machine.K₁, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (12 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
      t ^ 2) * Real.sin_sq_add_cos_sq m.δ0 +
    3 * (-4 * Real.cos m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
      t ^ 2 - 4 * Real.sin m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
      t + m.E0 * m.V / (m.Xd' + m.Xe) * t ^ 2 - m.E0 * m.V / (m.Xd' + m.Xe)) * htS

/-- **`K₁δδδ` on the one-axis machine**: with `t = cot δ₀`,
`K₁δδδ (3t² + 1) = −K₁δ (3t² + 1) − 12 t (K₁ + K₁δ t)` (for `sin δ₀ ≠ 0`). -/
@[tmio M, powerlib_domain] theorem K1δδδ_locus (hs : Real.sin m.δ0 ≠ 0) :
    m.K1δδδ * (3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1) =
      -m.K1δ * (3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1) -
        12 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (m.K1 + m.K1δ * (Real.cos m.δ0 / Real.sin m.δ0)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.cos m.δ0 / Real.sin m.δ0 := ⟨_, rfl⟩
  rw [← ht]
  have htS : t * Real.sin m.δ0 = Real.cos m.δ0 := by rw [ht]; field_simp
  simp only [K1δδδ, K1δ, K1, base, OneAxis.Machine.K₁, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (-12 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
      t) * Real.sin_sq_add_cos_sq m.δ0 -
    12 * (-Real.cos m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) * t -
      Real.sin m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) +
      m.E0 * m.V / (m.Xd' + m.Xe) * t) * htS

set_option maxHeartbeats 4000000 in
/-- **`harmG harmData 2` on the threshold is a positive multiple of `G̃`.** At the Hopf point, on
the threshold `hthr'` of `orbit_at_threshold_third` (no condition on `Q`): with
`w = ω₀`, `c = −K₂/(2H)`, `V = V̂/T'_{d0}`, `e = −1/τ`, `s = σ`, `t = cot δ₀`,
`x = ω₀K₁δ/(2H)`,
`harmG harmData 2 = (w c V)⁴ K G̃ / (W_d² (3t² + 1)² qHD)`,
`K = 1296 ν¹² (s² + 4ν²)(e² + ν²)(s² + ν²)²`, `W_d = 36 ν⁶ (4ν² + s²)`, `G̃ = gTil e s ν t x`. -/
@[tmio M, powerlib_domain] theorem harmG_two_locus (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) :
    harmG m.harmData 2 =
      (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 4 * locK (-1 / m.tau) m.sigma m.ν *
          gTil (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
            (m.ω₀ * (m.K1δ / (2 * m.H))) /
        (wD m.sigma m.ν ^ 2 * (3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1) ^ 2 *
          qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν) := by
  -- the one-axis data: `K₂ ≠ 0`, `sin δ₀ ≠ 0`, `c ≠ 0`
  obtain ⟨hK2, -, -⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have hsin : Real.sin m.δ0 ≠ 0 := by
    intro h0; apply hK2; simp [K2, base, OneAxis.Machine.K₂, h0]
  have hH2 : (2 * m.H) ≠ 0 := by positivity
  have hc : -m.K2 / (2 * m.H) ≠ 0 := div_ne_zero (neg_ne_zero.2 hK2) hH2
  have hw : m.ω₀ ≠ 0 := hω.ne'
  -- the Hopf relation `w c d = D` (as in `Loaded.harmG_two_closed`)
  have hK3 : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
      m.ω₀ * (-m.K1 / (2 * m.H)) := by
    have hβ' := hβ
    simp only [tau] at hβ'; rw [hβ']; field_simp; ring
  have h2 : m.ω₀ * (-m.K1 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
        -m.K2 / (2 * m.H) * (-m.K4 / m.Td0)) =
        -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) * m.ν ^ 2 := by
    have hγ' := hγ
    simp only [tau, sigma] at hγ'
    rw [show -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) = 1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)
      by ring, ← hγ']
    field_simp
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hDd : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  have hdp : -m.K4 / m.Td0 = dL (-1 / m.tau) m.sigma m.ν / (m.ω₀ * (-m.K2 / (2 * m.H))) := by
    simp only [dL, tau]
    rw [eq_div_iff (mul_ne_zero hw hc)]
    linear_combination hDd
  -- `κ = ω₀K₁/(2H)`
  have hκ : kapL (-1 / m.tau) m.sigma m.ν = m.ω₀ * m.K1 / (2 * m.H) := by
    simp only [kapL, sigma]; rw [hβ]; ring
  -- the threshold `k² W_d = (w c V)² W`
  have hk : (m.Dh / (2 * m.H)) ^ 2 * wD m.sigma m.ν =
      (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 2 *
        wL (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
          (m.ω₀ * (m.K1δ / (2 * m.H))) := by
    have h' := hthr'
    simp only [wD, wL, sigma] at h' ⊢
    linear_combination (-1) * h'
  have hWd : wD m.sigma m.ν ≠ 0 := by simp only [wD]; positivity
  have hqd : qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν ≠ 0 := by
    simp only [qHD, fS1, fS4, fS9, fS16]; positivity
  have hloc := qHR_locus m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν
    (Real.cos m.δ0 / Real.sin m.δ0) (m.ω₀ * (m.K1δ / (2 * m.H))) (m.Dh / (2 * m.H))
    (m.Vh / m.Td0) hw hc hk hWd
  rw [locus_G] at hloc
  rw [m.harmG_two_closed hH hT ha hq hd hω hν hD0 hβ hγ hσ]
  -- the slopes and curvatures on the locus
  obtain ⟨t, ht⟩ : ∃ t, t = Real.cos m.δ0 / Real.sin m.δ0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = m.ω₀ * (m.K1δ / (2 * m.H)) := ⟨_, rfl⟩
  rw [← ht, ← hx] at hloc ⊢
  have hP : 0 < 3 * t ^ 2 + 1 := by positivity
  have hαi : m.K1δ / (2 * m.H) = x / m.ω₀ := by rw [hx]; field_simp
  have hβi : m.K1E / (2 * m.H) = -(-m.K2 / (2 * m.H)) * t := by
    rw [ht]; simp only [K1E, K2, base, OneAxis.Machine.K₂]; field_simp
  have hγi : m.K4δ / m.Td0 = -(-m.K4 / m.Td0) * t := by
    rw [ht]; simp only [K4δ, K4, base, OneAxis.Machine.K₄]; field_simp
  have hβ₂i : m.K1δE / (2 * m.H) = -m.K2 / (2 * m.H) := by
    simp only [K1δE, K2, base, OneAxis.Machine.K₂]
  have hγ₂i : m.K4δδ / m.Td0 = -m.K4 / m.Td0 := by
    simp only [K4δδ, K4, base, OneAxis.Machine.K₄]
  have hα₂i : m.K1δδ / (2 * m.H) = a2L (-1 / m.tau) m.sigma m.ν t x / (m.ω₀ * (3 * t ^ 2 + 1)) := by
    have hc2 := m.K1δδ_locus hsin
    rw [← ht] at hc2
    rw [eq_div_iff (mul_ne_zero hw hP.ne'), a2L, hκ, hx]
    linear_combination (m.ω₀ / (2 * m.H)) * hc2
  have hα₃i : m.K1δδδ / (2 * m.H) =
      a3L (-1 / m.tau) m.sigma m.ν t x / (m.ω₀ * (3 * t ^ 2 + 1)) := by
    have hc3 := m.K1δδδ_locus hsin
    rw [← ht] at hc3
    rw [eq_div_iff (mul_ne_zero hw hP.ne'), a3L, hκ, hx]
    linear_combination (m.ω₀ / (2 * m.H)) * hc3
  rw [hαi, hβi, hγi, hβ₂i, hγ₂i, hα₂i, hα₃i, hdp]
  rw [div_eq_div_iff hqd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hWd) (pow_ne_zero _ hP.ne')) hqd)]
  linear_combination qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν * hloc

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
