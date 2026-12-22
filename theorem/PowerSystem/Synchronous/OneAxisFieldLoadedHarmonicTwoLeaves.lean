import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain18

/-! # The loaded one-axis machine: the inputs of the chain of `harmG G 2` in closed form

The chain `OneAxisFieldLoadedHarmonicTwoChain01` … `Chain18` carries every intermediate quantity
`X` of the composition `Loaded.harmG_two_loaded` in the form `X · qXD = qXR + qXI j` and proves
the step from the forms of its inputs to the form of its output. This file gives the forms of
the 34 inputs (leaves) of the chain, each as one identity between rational functions of the
reduced variables `w, c, e, s, ν, α, β, γ, α₂, β₂, γ₂, α₃, k, V` of
`OneAxisFieldLoadedResponse.Loaded.response_closed`:
* the base vectors: the entries `u₁, u₂` of `hopfLeft`, `ℓ₁, ℓ₂` of `hopfFieldLeft`, `r₀, r₁, r₂`
  of `hopfRight` and `p₀, p₁, p₂` of `hopfFieldRight`, at the Hopf point (`b = −s − e`,
  `d = −(e + s)(e² + ν²)/(w c)`);
* the first-order response `z₀, z₂` and the real and imaginary parts of `z₀, z₂`, through
  `zClosed` (the first-order forced response in closed form, `Loaded.z_closed`);
* the entries of `w0Closed`, `w1Closed`, `w2Closed`, `v0Closed`, `v1Closed`, `kyCClosed`,
  `r3PiecesClosed`.

Scope.
* Pure algebra in the reduced variables, under the nonvanishing hypotheses each identity needs
  (`ν ≠ 0`, `s ≠ 0`, `w ≠ 0`, `c ≠ 0`, `e + s ≠ 0`); `Loaded.z_closed` holds at the Hopf point
  of the loaded one-axis machine (the hypotheses of `response_closed` it uses).
* The identification of the machine's vectors and amplitudes with these closed forms, and the
  composition of the chain into `harmG harmData 2 = qHR / qHD`, are in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoClosed.lean`.

Source: `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoChain01.lean` (the forms
`qXD`, `qXR`, `qXI` of the leaves); `Loaded.response_closed`, `Loaded.v1_closed`,
`Loaded.kyC_closed`, `Loaded.r3_pieces_closed`; `HopfThree.hopfForced`, `HopfThree.hopfLeft`,
`HopfThree.hopfRight`, `HopfThree.hopfFieldLeft`, `HopfThree.hopfFieldRight`.

Results.
* `Loaded.zClosed`, `Loaded.z_closed` — the first-order forced response `z` in closed form.
* `HarmTwoChain.leaf_u1`, `HarmTwoChain.leaf_u2`, `HarmTwoChain.leaf_l1`, `HarmTwoChain.leaf_l2`,
    `HarmTwoChain.leaf_r0`, `HarmTwoChain.leaf_r1`, `HarmTwoChain.leaf_r2`, `HarmTwoChain.leaf_p0`,
    `HarmTwoChain.leaf_p1`, `HarmTwoChain.leaf_p2`, `HarmTwoChain.leaf_z0`, `HarmTwoChain.leaf_z2`,
    `HarmTwoChain.leaf_z0r`, `HarmTwoChain.leaf_z0i`, `HarmTwoChain.leaf_z2r`,
    `HarmTwoChain.leaf_z2i`, `HarmTwoChain.leaf_w00`, `HarmTwoChain.leaf_w02`,
    `HarmTwoChain.leaf_w10`, `HarmTwoChain.leaf_w12`, `HarmTwoChain.leaf_w20`,
    `HarmTwoChain.leaf_w22`, `HarmTwoChain.leaf_v00`, `HarmTwoChain.leaf_v02`,
    `HarmTwoChain.leaf_v10`, `HarmTwoChain.leaf_v12`, `HarmTwoChain.leaf_kc0`,
    `HarmTwoChain.leaf_kc1`, `HarmTwoChain.leaf_kc2`, `HarmTwoChain.leaf_q0`,
    `HarmTwoChain.leaf_q1`, `HarmTwoChain.leaf_q2`, `HarmTwoChain.leaf_q3`, `HarmTwoChain.leaf_q4` —
    the forms of the leaves.

Corrections.
None: an extension (the inputs of the chain of `harmG harmData 2`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance

namespace Loaded

variable (m : Loaded)

/-- The first-order forced response `z` in the reduced variables
`w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`, `V = V̂/T'_{d0}`. -/
def zClosed (w c e s ν V : ℝ) : Fin 3 → ℂ :=
  ![(((-w*c*s*V) / (3*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(2:ℕ)) : ℝ) : ℂ) +
    (((2*w*c*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I,
    (((-4*c*V) / (3*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) +
    (((-2*c*s*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I,
    (((-e^(2:ℕ)*s*V - e*s^(2:ℕ)*V - 4*e*ν^(2:ℕ)*V - s*ν^(2:ℕ)*V) /
      (3*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(2:ℕ)) : ℝ) : ℂ) +
    (((2*e^(2:ℕ)*V - 2*s^(2:ℕ)*V - 6*ν^(2:ℕ)*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I]

/-- **The first-order forced response in closed form.** At the Hopf point, in the reduced
variables of `response_closed`: `z = zClosed` (`Loaded.z`). -/
@[tmio M, powerlib_domain] theorem z_closed (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau)) (hσ : 0 < m.sigma) :
    m.z = zClosed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.Vh / m.Td0) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) - m.ω₀ * (-m.K1 / (2 * m.H)) := by
    simp only [tau] at hβ; rw [hβ]; field_simp; ring
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  rw [hb] at h1
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  rw [show (-1 / m.tau) = -1 / (m.K3 * m.Td0) from rfl]
  set e := -1 / (m.K3 * m.Td0) with he
  set c := -m.K2 / (2 * m.H) with hcd
  set a := -m.K1 / (2 * m.H) with had
  set V := m.Vh / m.Td0 with hV
  set w := m.ω₀ with hw
  set s := m.sigma with hs
  set ν := m.ν with hνd
  have hw0 : w ≠ 0 := hω.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  have hs0 : s ≠ 0 := hσ.ne'
  have h4' : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have ha' : a = ((-s - e) * e - ν ^ 2) / w := by rw [eq_div_iff hw0]; linarith
  simp only [zClosed, z]; rw [hb]
  simp only [← he, ← hcd, ← had, ← hw, ← hV, ← hνd]
  funext j; fin_cases j <;> apply Complex.ext <;>
    simp [HopfThree.hopfForced, Complex.div_re, Complex.div_im, Complex.normSq, pow_two, ha'] <;>
        field_simp <;> ring

end Loaded

namespace HarmTwoChain

open Loaded
open powerlib.ParametricResonance.HopfThree (hopfLeft hopfRight hopfFieldLeft hopfFieldRight)

/-- A complex number with nonzero imaginary part is nonzero. -/
@[tmio M, powerlib_domain] private theorem cne {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 :=
  fun h0 => h (by rw [h0]; simp)

set_option maxHeartbeats 4000000 in
/-- The leaf `u1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    hopfLeft w (-s - e) c e ν 1 * ((qu1D w c e s ν : ℝ) : ℂ) =
      ((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  have hu1 : (ν : ℂ) * I - e ≠ 0 := cne (by simpa using hν)
  have hu2 : (ν : ℂ) * I - (((-s - e : ℝ) : ℂ) + e) ≠ 0 := cne (by simpa using hν)
  have hu3 : (ν : ℂ) * I ≠ 0 := cne (by simpa using hν)
  have hu0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  simp only [hopfLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero hu0 hu1)
    (mul_ne_zero (mul_ne_zero two_ne_zero hu3) hu2))]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qu1D, qu1R, qu1I, pu1i0, pu1r0, fS1]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qu1D, qu1R, qu1I, pu1i0, pu1r0, fS1]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `u2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    hopfLeft w (-s - e) c e ν 2 * ((qu2D w c e s ν : ℝ) : ℂ) =
      ((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  have hu1 : (ν : ℂ) * I - e ≠ 0 := cne (by simpa using hν)
  have hu2 : (ν : ℂ) * I - (((-s - e : ℝ) : ℂ) + e) ≠ 0 := cne (by simpa using hν)
  have hu3 : (ν : ℂ) * I ≠ 0 := cne (by simpa using hν)
  have hu0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  simp only [hopfLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero hu0 hu1)
    (mul_ne_zero (mul_ne_zero two_ne_zero hu3) hu2))]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qu2D, qu2R, qu2I, pu2i0, pu2r0, fEN, fS1]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qu2D, qu2R, qu2I, pu2i0, pu2r0, fEN, fS1]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `l1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_l1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    ((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) : ℂ) * ((ql1D w c e s ν : ℝ) : ℂ) =
      ((ql1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfFieldLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, ql1D, ql1R, ql1I, pl1r0, fS1]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, ql1D, ql1R, ql1I, pl1r0, fS1]

set_option maxHeartbeats 4000000 in
/-- The leaf `l2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_l2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) : ℂ) * ((ql2D w c e s ν : ℝ) : ℂ) =
      ((ql2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfFieldLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, ql2D, ql2R, ql2I, pl1r0, fES, fS1]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, ql2D, ql2R, ql2I, pl1r0, fES, fS1]

set_option maxHeartbeats 4000000 in
/-- The leaf `r0` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_r0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0 * ((qr0D w c e s ν : ℝ) : ℂ) =
      ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr0D, qr0R, qr0I, pr0r0, pu1r0]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr0D, qr0R, qr0I, pr0r0, pu1r0]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `r1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_r1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1 * ((qr1D w c e s ν : ℝ) : ℂ) =
      ((qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr1D, qr1R, qr1I, pr1i0, pr1r0]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr1D, qr1R, qr1I, pr1i0, pr1r0]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `r2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_r2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2 * ((qr2D w c e s ν : ℝ) : ℂ) =
      ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr2D, qr2R, qr2I, pr2r0]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qr2D, qr2R, qr2I, pr2r0]

set_option maxHeartbeats 4000000 in
/-- The leaf `p0` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_p0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    ((hopfFieldRight w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ) * ((qp0D w c e
        s ν : ℝ) : ℂ) =
      ((qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfFieldRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp0D, qp0R, qp0I, pp0r0]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp0D, qp0R, qp0I, pp0r0]

set_option maxHeartbeats 4000000 in
/-- The leaf `p1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_p1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    ((hopfFieldRight w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ) * ((qp1D w c e
        s ν : ℝ) : ℂ) =
      ((qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfFieldRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp1D, qp1R, qp1I, pp1r0]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp1D, qp1R, qp1I, pp1r0]

set_option maxHeartbeats 4000000 in
/-- The leaf `p2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_p2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((hopfFieldRight w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ) * ((qp2D w c e
        s ν : ℝ) : ℂ) =
      ((qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [hopfFieldRight, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp2D, qp2R, qp2I, pr2r0]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qp2D, qp2R, qp2I, pr2r0]

set_option maxHeartbeats 4000000 in
/-- The leaf `z0` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    zClosed w c e s ν V 0 * ((qz0D w c e s ν : ℝ) : ℂ) =
      ((qz0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0D, qz0R, qz0I, pu1i0, pz0i0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0D, qz0R, qz0I, pu1i0, pz0i0, fS4]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `z2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    zClosed w c e s ν V 2 * ((qz2D w c e s ν : ℝ) : ℂ) =
      ((qz2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2D, qz2R, qz2I, pz2i0, pz2r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2D, qz2R, qz2I, pz2i0, pz2r0, fS4]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `z0r` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    (((zClosed w c e s ν V 0).re : ℝ) : ℂ) * ((qz0rD w c e s ν : ℝ) : ℂ) =
      ((qz0rR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz0rI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0rD, qz0rR, qz0rI, pu1i0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0rD, qz0rR, qz0rI, pu1i0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `z0i` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    (((zClosed w c e s ν V 0).im : ℝ) : ℂ) * ((qz0iD w c e s ν : ℝ) : ℂ) =
      ((qz0iR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz0iI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0iD, qz0iR, qz0iI, pz0ir0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz0iD, qz0iR, qz0iI, pz0ir0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `z2r` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    (((zClosed w c e s ν V 2).re : ℝ) : ℂ) * ((qz2rD w c e s ν : ℝ) : ℂ) =
      ((qz2rR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz2rI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2rD, qz2rR, qz2rI, pz2r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2rD, qz2rR, qz2rI, pz2r0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `z2i` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_z2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    (((zClosed w c e s ν V 2).im : ℝ) : ℂ) * ((qz2iD w c e s ν : ℝ) : ℂ) =
      ((qz2iR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qz2iI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [zClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2iD, qz2iR, qz2iI, pz2ir0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qz2iD, qz2iR, qz2iI, pz2ir0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `w00` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w00 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((w0Closed w c e s ν α β γ V 0 : ℝ) : ℂ) * ((qw00D w c e s ν : ℝ) : ℂ) =
      ((qw00R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw00I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w0Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw00D, qw00R, qw00I, pl1r0, pr0r0, pw00r0, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw00D, qw00R, qw00I, pl1r0, pr0r0, pw00r0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `w02` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w02 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    ((w0Closed w c e s ν α β γ V 2 : ℝ) : ℂ) * ((qw02D w c e s ν : ℝ) : ℂ) =
      ((qw02R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw02I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w0Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw02D, qw02R, qw02I, pr2r0, pw02r0, pw02r2, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw02D, qw02R, qw02I, pr2r0, pw02r0, pw02r2, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `w10` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w10 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    w1Closed w c e s ν k V 0 * ((qw10D w c e s ν : ℝ) : ℂ) =
      ((qw10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w1Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw10D, qw10R, qw10I, pw10i0, pw10r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw10D, qw10R, qw10I, pw10i0, pw10r0, fS4]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `w12` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w12 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    w1Closed w c e s ν k V 2 * ((qw12D w c e s ν : ℝ) : ℂ) =
      ((qw12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w1Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw12D, qw12R, qw12I, pw12i0, pw12r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw12D, qw12R, qw12I, pw12i0, pw12r0, fS4]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The leaf `w20` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w20 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    w2Closed w c e s ν α β γ V 0 * ((qw20D w c e s ν : ℝ) : ℂ) =
      ((qw20R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw20I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w2Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw20D, qw20R, qw20I, pw20i0, pw20i1, pw20i2, pw20r0, pw20r1,
      pw20r2, fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw20D, qw20R, qw20I, pw20i0, pw20i1, pw20i2, pw20r0, pw20r1,
      pw20r2, fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `w22` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_w22 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    w2Closed w c e s ν α β γ V 2 * ((qw22D w c e s ν : ℝ) : ℂ) =
      ((qw22R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qw22I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [w2Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw22D, qw22R, qw22I, pw22i0, pw22i1, pw22i2, pw22r0, pw22r1,
      pw22r2, fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qw22D, qw22R, qw22I, pw22i0, pw22i1, pw22i2, pw22r0, pw22r1,
      pw22r2, fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `v00` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_v00 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((v0Closed w c e s ν α β γ k V 0 : ℝ) : ℂ) * ((qv00D w c e s ν : ℝ) : ℂ) =
      ((qv00R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qv00I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [v0Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv00D, qv00R, qv00I, pv00r0, pv00r1, pv00r2, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv00D, qv00R, qv00I, pv00r0, pv00r1, pv00r2, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `v02` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_v02 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hes : e + s ≠ 0) :
    ((v0Closed w c e s ν α β γ k V 2 : ℝ) : ℂ) * ((qv02D w c e s ν : ℝ) : ℂ) =
      ((qv02R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qv02I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [v0Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv02D, qv02R, qv02I, pv02r0, pv02r1, pv02r2, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv02D, qv02R, qv02I, pv02r0, pv02r1, pv02r2, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `v10` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_v10 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    v1Closed w c e s ν α β γ α₂ β₂ γ₂ k V 0 * ((qv10D w c e s ν : ℝ) : ℂ) =
      ((qv10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qv10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [v1Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv10D, qv10R, qv10I, pv10i0, pv10i1, pv10i2, pv10i3, pv10i4,
      pv10i5, pv10i6, pv10i7, pv10i8, pv10i9, pv10r0, pv10r1, pv10r2, pv10r3, pv10r4, pv10r5,
      pv10r6, pv10r7, pv10r8, pv10r9, fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv10D, qv10R, qv10I, pv10i0, pv10i1, pv10i2, pv10i3, pv10i4,
      pv10i5, pv10i6, pv10i7, pv10i8, pv10i9, pv10r0, pv10r1, pv10r2, pv10r3, pv10r4, pv10r5,
      pv10r6, pv10r7, pv10r8, pv10r9, fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `v12` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_v12 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hes : e + s ≠ 0) :
    v1Closed w c e s ν α β γ α₂ β₂ γ₂ k V 2 * ((qv12D w c e s ν : ℝ) : ℂ) =
      ((qv12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qv12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [v1Closed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv12D, qv12R, qv12I, pv12i0, pv12i1, pv12i2, pv12i3, pv12i4,
      pv12i5, pv12i6, pv12i7, pv12i8, pv12i9, pv12r0, pv12r1, pv12r2, pv12r3, pv12r4, pv12r5,
      pv12r6, pv12r7, pv12r8, pv12r9, fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qv12D, qv12R, qv12I, pv12i0, pv12i1, pv12i2, pv12i3, pv12i4,
      pv12i5, pv12i6, pv12i7, pv12i8, pv12i9, pv12r0, pv12r1, pv12r2, pv12r3, pv12r4, pv12r5,
      pv12r6, pv12r7, pv12r8, pv12r9, fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `kc0` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_kc0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((kyCClosed w c e s ν k V 0 : ℝ) : ℂ) * ((qkc0D w c e s ν : ℝ) : ℂ) =
      ((qkc0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qkc0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [kyCClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc0D, qkc0R, qkc0I, pv00r2, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc0D, qkc0R, qkc0I, pv00r2, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `kc1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_kc1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((kyCClosed w c e s ν k V 1 : ℝ) : ℂ) * ((qkc1D w c e s ν : ℝ) : ℂ) =
      ((qkc1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qkc1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [kyCClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc1D, qkc1R, qkc1I, pkc1r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc1D, qkc1R, qkc1I, pkc1r0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `kc2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_kc2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    ((kyCClosed w c e s ν k V 2 : ℝ) : ℂ) * ((qkc2D w c e s ν : ℝ) : ℂ) =
      ((qkc2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qkc2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
          ℝ) : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [kyCClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc2D, qkc2R, qkc2I, pkc2r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qkc2D, qkc2R, qkc2I, pkc2r0, fS4]

set_option maxHeartbeats 4000000 in
/-- The leaf `q0` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_q0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    r3PiecesClosed w c e s ν α β γ V 0 * ((qq0D w c e s ν : ℝ) : ℂ) =
      ((qq0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qq0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [r3PiecesClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq0D, qq0R, qq0I, pu1i0, pz0i0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq0D, qq0R, qq0I, pu1i0, pz0i0, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `q1` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_q1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    r3PiecesClosed w c e s ν α β γ V 1 * ((qq1D w c e s ν : ℝ) : ℂ) =
      ((qq1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qq1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [r3PiecesClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq1D, qq1R, qq1I, pq1i0, pq1r0, fS4]
    field_simp
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq1D, qq1R, qq1I, pq1i0, pq1r0, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `q2` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_q2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    r3PiecesClosed w c e s ν α β γ V 2 * ((qq2D w c e s ν : ℝ) : ℂ) =
      ((qq2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qq2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [r3PiecesClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq2D, qq2R, qq2I, pq2i0, pq2i1, pq2i2, pq2r0, pq2r1, pq2r2,
      fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq2D, qq2R, qq2I, pq2i0, pq2i1, pq2i2, pq2r0, pq2r1, pq2r2,
      fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `q3` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_q3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    r3PiecesClosed w c e s ν α β γ V 3 * ((qq3D w c e s ν : ℝ) : ℂ) =
      ((qq3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qq3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [r3PiecesClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq3D, qq3R, qq3I, pq3i0, pq3i1, pq3i2, pq3r0, pq3r1, pq3r2,
      fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq3D, qq3R, qq3I, pq3i0, pq3i1, pq3i2, pq3r0, pq3r1, pq3r2,
      fS16, fS4]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
/-- The leaf `q4` of the chain of `harmG harmData 2` in closed form. -/
@[tmio M, powerlib_domain] theorem leaf_q4 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (hs :
    s ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hes : e + s ≠ 0) :
    r3PiecesClosed w c e s ν α β γ V 4 * ((qq4D w c e s ν : ℝ) : ℂ) =
      ((qq4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qq4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)
          : ℂ) * I := by
  have h1 : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h4 : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have hen : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
  simp only [r3PiecesClosed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq4D, qq4R, qq4I, pq4i0, pq4i1, pq4i2, pq4r0, pq4r1, pq4r2,
      fS16, fS4]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero,
      add_zero, zero_add, zero_sub, qq4D, qq4R, qq4I, pq4i0, pq4i1, pq4i2, pq4r0, pq4r1, pq4r2,
      fS16, fS4]
    field_simp
    ring

end HarmTwoChain

end powerlib.Synchronous.OneAxisFieldPumped
