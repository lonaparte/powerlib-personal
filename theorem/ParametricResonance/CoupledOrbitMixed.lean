import theorem.ParametricResonance.CoupledAllOrders

/-! # `Δ` and `Δ₃` of a forced orbit as harmonic determinants

`SeriesAllOrders.physSeries_kappa_low` gives the first two coefficients of the critical exponent of
a forced orbit through the second-order quantity `Δ = ForcedOrbitSecond.orbitMixed P Q A_s ω A₀'
A₁ R₂` and the third-order quantity `Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ R₂ R₃`;
`CoupledAllOrders.coupled_kappa` gives the same coefficients through the graded harmonic
recursion `G = CoupledThirdOrder.physCoupledN P Q A_s ω A₀' A₁ L R̂` once the lower harmonic
decisive quantities `harmG G i` vanish. This file compares the two on the first-order boundary
`|λ₁| = |g/2|`, `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`), for remainders `R₂`, `R₃` with
finitely many harmonics `R_k(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{k−2,h}`:
* `a₁ = λ₁`, `b₁ = ḡ/2` and `harmG G 0 = |λ₁|² − |g/2|²` for every remainder (`first_coeffs`);
* `Δ = T harmG G 1`, and on `Δ = 0`: `Δ₃ = T² harmG G 2` (`orbit_mixed_harmonic`), `T = 2π/ω`.
So the hypothesis `harmG G 1 = 0` of `CoupledThirdOrder.coupled_third_order` is exactly the
second-order boundary `Δ = 0` of `ForcedOrbitSecond`, and both decisive quantities of a forced
orbit are the determinants `harmG G 1 = mixedDet(G₁, G₂)`, `harmG G 2 = det G₂ + mixedDet(G₁, G₃)`
(`CoupledAllOrders.harmG_pairs`), `G_j = realify2 (a_j, b_j)`.

Scope.
* Generic: real modal coordinates `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`,
  `ω > 0`; first-order data `A₀'`, `A₁` arbitrary; continuous remainders `R₂`, `R₃` with
  finitely many harmonics (`L ≥ 1`); the first-order boundary with `Re λ₁ < 0`.
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` (Scope:
`Δ₃` in closed form, possibly through `CoupledThirdOrder.coupled_third_order`);
`SeriesAllOrders.physSeries_kappa_low`, `CoupledAllOrders.coupled_kappa`,
`CoupledAllOrders.aG_one_physCoupledN`, `CoupledAllOrders.bG_one_physCoupledN`,
`BlockAveraging.shift_conj`, `BlockAveraging.pump_conj`, `CriticalBranch.detCoeff_low`,
`BlockThirdOrderClosedForm.det_realify2`.

Results.
* `first_coeffs` — `a₁ = λ₁`, `b₁ = ḡ/2`, `harmG G 0 = |λ₁|² − |g/2|²`.
* `orbit_mixed_harmonic` — `Δ = T harmG G 1`; on `Δ = 0`, `Δ₃ = T² harmG G 2`.
* `pumpRe_add`, `pumpRe_smul` — `NormalForm.pumpRe c ω t = Re{c e^{jωt}}` is real-linear in `c`.
* `pumpRe_laurent` — `Re{c e^{jkωt}}` as a Laurent polynomial in `e^{jωt}`.
* `tsum5`, `tsum5_add`, `tsum5_smul`, `tsum5_three` — real trigonometric polynomials of
  degree `4` by their one-sided amplitudes.
* `quartAmp`, `kkyAmp`, `kuAmp`, `yyAmp`, `quart_harm`, `kky_harm`, `ku_harm`, `yy_harm` — the
  harmonics of the products `k³k'`, `kk'y`, `ku`, `yy'` of harmonics `k`, `k'` of `ωt` and
  trigonometric polynomials `y`, `y'` of degree `2`, `u` of degree `3`.
* `pumpRe_mul`, `pumpRe_mul_two`, `pumpRe_mul_mul` — the products `ω × ω`, `ω × 2ω` and
  `ω × ω × ω` of pumps as sums of pumps at `0`, `ω`, `2ω`, `3ω` (harmonic balance); `cube1`,
  `cube3` — the amplitudes at `ω` and `3ω` of the triple product.
* `trigCoeffs4`, `trig_four` — a real trigonometric matrix polynomial of degree `4`,
  `c + Re{A e^{jωt}} + … + Re{D e^{4jωt}}`, as the harmonic sum
  `∑_{|h| ≤ 4} e^{jhωt} trigCoeffs4 c A B C D h` that `CoupledAllOrders.coupled_kappa` takes;
  `trigCoeffs`, `trigCoeffs4_zero`, `trig_three` — the same in degree `3`
  (`trigCoeffs c A B C = trigCoeffs4 c A B C 0`), the form that `CoupledThirdOrder.physCoupledN`
  takes.

Corrections.
None: an extension (`CoupledThirdOrder.coupled_third_order` with its hypothesis `harmG G 1 = 0`
identified with `Δ = 0`, and `Δ` itself in harmonic form).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledOrbitMixed

open Matrix Complex Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm (realify2 modU modV)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open SeriesAllOrders
open BlockAveraging (expS physLeft physRight)
open CoupledThirdOrder (norm_le_of_trig harmG ser2 physCoupledN)
open RemainderThird (physThird)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
/-- **The first coefficients of the graded recursion are the physical ones**: for every harmonic
order `L ≥ 1` and remainder data `R̂`, `a₁ = λ₁ = u A₀' r`, `b₁ = ḡ/2` (`g = u A₁ r̄`), so
`harmG G 0 = |λ₁|² − |g/2|²` (`CoupledAllOrders.aG_one_physCoupledN`,
`CoupledAllOrders.bG_one_physCoupledN`, `BlockAveraging.shift_conj`, `BlockAveraging.pump_conj`):
`harmG G 0 = 0` is the first-order boundary `|λ₁| = |g/2|`. -/
@[tmio T, powerlib_foundation] theorem first_coeffs (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    (physCoupledN P Q As ω A0' A1 L Rh).aG 1 =
      physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P) ∧
    (physCoupledN P Q As ω A0' A1 L Rh).bG 1 =
      star (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P))) / 2 ∧
    harmG (physCoupledN P Q As ω A0' A1 L Rh) 0 =
      ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 -
        ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2 := by
  have ha : (physCoupledN P Q As ω A0' A1 L Rh).aG 1 =
      physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P) := by
    rw [CoupledAllOrders.aG_one_physCoupledN, BlockAveraging.shift_conj]
    simp [modU, modV, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      BlockAveraging.shiftRe, BlockAveraging.shiftIm, Matrix.toBlocks₁₁]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hb : (physCoupledN P Q As ω A0' A1 L Rh).bG 1 =
      star (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P))) / 2 := by
    rw [CoupledAllOrders.bG_one_physCoupledN P Q As ω A0' A1 hL, ← BlockAveraging.pump_conj]
    simp [modU, modV, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Element.pump, Matrix.toBlocks₁₁, TwoToOne.left, TwoToOne.right, dotProduct, Matrix.mulVec]
    ring_nf
  refine ⟨ha, hb, ?_⟩
  rw [harmG, (CriticalBranch.detCoeff_low _).1, BlockThirdOrderClosedForm.det_realify2, ha, hb,
    norm_div, norm_div, norm_star]


/-- **`Δ` and `Δ₃` as harmonic determinants.** Let the variational matrix be
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R₂(t) + ε³R₃(t)` with real modal coordinates
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, continuous remainders
`R₂(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{0,h}`, `R₃(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{1,h}` (`L ≥ 1`), and
let it lie on the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`. With
`G = physCoupledN P Q A_s ω A₀' A₁ L R̂`: `harmG G 0 = 0`,
`Δ = orbitMixed P Q A_s ω A₀' A₁ R₂ = T harmG G 1`, and if `Δ = 0` then
`Δ₃ = physThird P Q A_s ω A₀' A₁ R₂ R₃ = T² harmG G 2`. The proof compares the two expressions of
`κ₁`, `κ₂` (`SeriesAllOrders.physSeries_kappa_low`, `CoupledAllOrders.coupled_kappa`) for the
remainder series `R₂, R₃, 0, …` (`CoupledThirdOrder.ser2`). -/
@[tmio T, powerlib_foundation] theorem orbit_mixed_harmonic {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L : ℕ}
    (hL : 1 ≤ L) {R₂ R₃ : ℝ → Matrix X X ℝ} (hR₂c : Continuous R₂) (hR₃c : Continuous R₃)
    {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hR₂ : ∀ t, (R₂ t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh 0 h)
    (hR₃ : ∀ t, (R₃ t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh 1 h)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2) :
    harmG (physCoupledN P Q As ω A0' A1 L Rh) 0 = 0 ∧
    ForcedOrbitSecond.orbitMixed P Q As ω A0' A1 R₂ =
      2 * Real.pi / ω * harmG (physCoupledN P Q As ω A0' A1 L Rh) 1 ∧
    (harmG (physCoupledN P Q As ω A0' A1 L Rh) 1 = 0 →
      physThird P Q As ω A0' A1 R₂ R₃ =
        (2 * Real.pi / ω) ^ 2 * harmG (physCoupledN P Q As ω A0' A1 L Rh) 2) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set G := physCoupledN P Q As ω A0' A1 L Rh with hG
  set R := ser2 R₂ R₃ with hRdef
  obtain ⟨ha1, -, h0⟩ := first_coeffs P Q As ω A0' A1 hL Rh
  rw [← hG] at ha1 h0
  have hG0 : harmG G 0 = 0 := by rw [h0, hb, sub_self]
  set s := (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re with hsdef
  have has : (G.aG 1).re = s := by rw [ha1]
  have hRc : ∀ n, Continuous (R n) := by
    intro n
    rcases n with _ | _ | n
    · simpa [hRdef, ser2] using hR₂c
    · simpa [hRdef, ser2] using hR₃c
    · simp only [hRdef, ser2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      split_ifs <;> first | omega | exact continuous_const
  have hR0 : R 0 = R₂ := by simp [hRdef, ser2]
  have hR1 : R 1 = R₃ := by simp [hRdef, ser2]
  have hRh : ∀ n < 2, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h := by
    intro n hn t
    interval_cases n
    · rw [hR0]; exact hR₂ t
    · rw [hR1]; exact hR₃ t
  set CR := ∑ h ∈ hR L, ‖Rh 0 h‖ + ∑ h ∈ hR L, ‖Rh 1 h‖ with hCR
  have hC2 : 0 ≤ ∑ h ∈ hR L, ‖Rh 0 h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC3 : 0 ≤ ∑ h ∈ hR L, ‖Rh 1 h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRb : ∀ n t, ‖R n t‖ ≤ CR * 1 ^ n := by
    intro n t
    rw [one_pow, mul_one]
    rcases n with _ | _ | n
    · have := norm_le_of_trig hR₂ t
      rw [hR0]
      linarith
    · have := norm_le_of_trig hR₃ t
      rw [hR1]
      linarith
    · have : ser2 R₂ R₃ (n + 2) = 0 := by simp [ser2]
      rw [hRdef, this, Pi.zero_apply, norm_zero]
      linarith
  obtain ⟨k1, k2⟩ := physSeries_kappa_low hω P Q As A0' A1 hRc zero_le_one hRb hs
  rw [hR0, ← hsdef] at k1 k2
  rw [hR1] at k2
  have ha0 : (G.aG 1).re ≠ 0 := by rw [has]; exact hs.ne
  obtain ⟨-, c1⟩ := CoupledAllOrders.coupled_kappa hω hPQ hQP As hA0 A0' A1 hρ hL hRc hRh
    le_rfl (by norm_num) ha0 (fun i hi => by interval_cases i; exact hG0)
  rw [← hG, has] at c1
  have hM : ForcedOrbitSecond.orbitMixed P Q As ω A0' A1 R₂ = 2 * Real.pi / ω * harmG G 1 := by
    have e := k1.symm.trans c1
    have hs0 : s ≠ 0 := hs.ne
    field_simp at e
    field_simp
    linarith
  refine ⟨hG0, hM, fun hG1 => ?_⟩
  obtain ⟨-, c2⟩ := CoupledAllOrders.coupled_kappa hω hPQ hQP As hA0 A0' A1 hρ hL hRc hRh
    (by norm_num) le_rfl ha0 (fun i hi => by interval_cases i; exacts [hG0, hG1])
  rw [← hG, has] at c2
  have e := (k2 (by rw [hM, hG1, mul_zero])).symm.trans c2
  have hs0 : s ≠ 0 := hs.ne
  field_simp at e
  field_simp
  linarith

/-! ## Trigonometric products and trigonometric remainders -/

/-- `Re{(a + b) e^{jωt}} = Re{a e^{jωt}} + Re{b e^{jωt}}`. -/
@[tmio T, powerlib_foundation] theorem pumpRe_add (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe (a + b) ω t = NormalForm.pumpRe a ω t + NormalForm.pumpRe b ω t := by
  simp only [NormalForm.pumpRe, Complex.add_re, Complex.add_im]; ring

/-- `Re{(r a) e^{jωt}} = r Re{a e^{jωt}}` for real `r`. -/
@[tmio T, powerlib_foundation] theorem pumpRe_smul (r : ℝ) (a : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe (r • a) ω t = r * NormalForm.pumpRe a ω t := by
  simp only [NormalForm.pumpRe, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

/-- **`Re{c e^{jkωt}}` as a Laurent polynomial in `E = e^{jωt}`**:
`Re{c e^{jkωt}} = (c Eᵏ + c̄ E⁻ᵏ)/2`. -/
@[tmio T, powerlib_foundation] theorem pumpRe_laurent (c : ℂ) (k : ℕ) (ω t : ℝ) :
    ((NormalForm.pumpRe c (k * ω) t : ℝ) : ℂ) =
      (c * Complex.exp ((ω * t : ℝ) * I) ^ k +
        star c * (Complex.exp ((ω * t : ℝ) * I) ^ k)⁻¹) / 2 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  have hs : star c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  simp only [NormalForm.pumpRe, hs]
  generalize c.re = x at hc
  generalize c.im = y at hc
  subst hc
  push_cast
  rw [Complex.cos, Complex.sin]
  have e1 : (k : ℂ) * ((ω : ℂ) * t * I) = k * ω * t * I := by ring
  have e2 : -((k : ℂ) * ω * t) * I = -(k * ω * t * I) := by ring
  rw [e1, e2]
  ring

/-- `pumpRe_laurent` at the harmonics `1, 2, 3, 4`. -/
@[tmio T, powerlib_foundation] private theorem pumpRe_laurent_four (c : ℂ) (ω t : ℝ) :
    ((NormalForm.pumpRe c ω t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) + star c * (exp ((ω * t : ℝ) * I))⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (2 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 2 + star c * (exp ((ω * t : ℝ) * I) ^ 2)⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (3 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 3 + star c * (exp ((ω * t : ℝ) * I) ^ 3)⁻¹) / 2 ∧
    ((NormalForm.pumpRe c (4 * ω) t : ℝ) : ℂ) =
        (c * exp ((ω * t : ℝ) * I) ^ 4 + star c * (exp ((ω * t : ℝ) * I) ^ 4)⁻¹) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using pumpRe_laurent c 1 ω t
  · simpa using pumpRe_laurent c 2 ω t
  · simpa using pumpRe_laurent c 3 ω t
  · simpa using pumpRe_laurent c 4 ω t

/-- The real trigonometric polynomial of degree `4` with one-sided amplitudes `A`:
`Re A₀ + Re{A₁ e^{jωt}} + Re{A₂ e^{2jωt}} + Re{A₃ e^{3jωt}} + Re{A₄ e^{4jωt}}`. -/
def tsum5 (A : Fin 5 → ℂ) (ω t : ℝ) : ℝ :=
  (A 0).re + NormalForm.pumpRe (A 1) ω t + NormalForm.pumpRe (A 2) (2 * ω) t +
    NormalForm.pumpRe (A 3) (3 * ω) t + NormalForm.pumpRe (A 4) (4 * ω) t

/-- `tsum5` is additive in the amplitudes. -/
@[tmio T, powerlib_foundation] theorem tsum5_add (A B : Fin 5 → ℂ) (ω t : ℝ) :
    tsum5 (A + B) ω t = tsum5 A ω t + tsum5 B ω t := by
  simp only [tsum5, NormalForm.pumpRe, Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

/-- `tsum5` is homogeneous under real scalars. -/
@[tmio T, powerlib_foundation] theorem tsum5_smul (r : ℝ) (A : Fin 5 → ℂ) (ω t : ℝ) :
    tsum5 (r • A) ω t = r * tsum5 A ω t := by
  simp only [tsum5, NormalForm.pumpRe, Pi.smul_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

/-- A trigonometric polynomial of degree `3` in the form `tsum5`. -/
@[tmio T, powerlib_foundation] theorem tsum5_three (r : ℝ) (c₁ c₂ c₃ : ℂ) (ω t : ℝ) :
    tsum5 ![(r : ℂ), c₁, c₂, c₃, 0] ω t = r + NormalForm.pumpRe c₁ ω t +
      NormalForm.pumpRe c₂ (2 * ω) t + NormalForm.pumpRe c₃ (3 * ω) t := by
  simp [tsum5, NormalForm.pumpRe]

/-- The amplitudes of `Re{a e^{jωt}}³ Re{b e^{jωt}}`. -/
def quartAmp (a b : ℂ) : Fin 5 → ℂ :=
  ![3 / 16 * (a ^ (2 : ℕ) * star a * star b + a * star a ^ (2 : ℕ) * b), 0,
    (a ^ (3 : ℕ) * star b + 3 * a ^ (2 : ℕ) * star a * b) / 8, 0, a ^ (3 : ℕ) * b / 8]

/-- The amplitudes of `Re{a e^{jωt}} Re{b e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}})`. -/
def kkyAmp (a b : ℂ) (r : ℝ) (c₁ c₂ : ℂ) : Fin 5 → ℂ :=
  ![r * (a * star b + star a * b) / 4 + (a * b * star c₂ + star a * star b * c₂) / 8,
    (a * b * star c₁ + a * star b * c₁ + star a * b * c₁) / 4,
    r * a * b / 2 + (a * star b + star a * b) * c₂ / 4, a * b * c₁ / 4, a * b * c₂ / 4]

/-- The amplitudes of
`Re{a e^{jωt}} (r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}} + Re{c₃ e^{3jωt}})`. -/
def kuAmp (a : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) : Fin 5 → ℂ :=
  ![(a * star c₁ + star a * c₁) / 4, r * a + star a * c₂ / 2, (a * c₁ + star a * c₃) / 2,
    a * c₂ / 2, a * c₃ / 2]

/-- The amplitudes of
`(r + Re{c₁ e^{jωt}} + Re{c₂ e^{2jωt}}) (s + Re{d₁ e^{jωt}} + Re{d₂ e^{2jωt}})`. -/
def yyAmp (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ : ℂ) : Fin 5 → ℂ :=
  ![r * s + (c₁ * star d₁ + star c₁ * d₁ + c₂ * star d₂ + star c₂ * d₂) / 4,
    c₁ * s + d₁ * r + (star c₁ * d₂ + c₂ * star d₁) / 2, c₂ * s + d₂ * r + c₁ * d₁ / 2,
    (c₁ * d₂ + c₂ * d₁) / 2, c₂ * d₂ / 2]

/-- **The harmonics of `Re{a e^{jωt}}³ Re{b e^{jωt}}`** (`quartAmp`). -/
@[tmio T, powerlib_foundation] theorem quart_harm (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t ^ 3 * NormalForm.pumpRe b ω t = tsum5 (quartAmp a b) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, quartAmp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_pow, map_ofNat, map_zero,
    Complex.conj_conj]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} Re{b e^{jωt}} y(t)`** for `y` of degree `2` (`kkyAmp`). -/
@[tmio T, powerlib_foundation] theorem kky_harm (a b : ℂ) (r : ℝ) (c₁ c₂ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t *
        (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) =
      tsum5 (kkyAmp a b r c₁ c₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, kkyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `Re{a e^{jωt}} u(t)`** for `u` of degree `3` (`kuAmp`). -/
@[tmio T, powerlib_foundation] theorem ku_harm (a : ℂ) (r : ℝ) (c₁ c₂ c₃ : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t +
        NormalForm.pumpRe c₃ (3 * ω) t) = tsum5 (kuAmp a r c₁ c₂ c₃) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, kuAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The harmonics of `y(t) y'(t)`** for `y`, `y'` of degree `2` (`yyAmp`). -/
@[tmio T, powerlib_foundation] theorem yy_harm (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) (d₁ d₂ : ℂ)
    (ω t : ℝ) :
    (r + NormalForm.pumpRe c₁ ω t + NormalForm.pumpRe c₂ (2 * ω) t) *
        (s + NormalForm.pumpRe d₁ ω t + NormalForm.pumpRe d₂ (2 * ω) t) =
      tsum5 (yyAmp r c₁ c₂ s d₁ d₂) ω t := by
  apply Complex.ofReal_injective
  have hE : exp ((ω * t : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have l1 := fun c => (pumpRe_laurent_four c ω t).1
  have l2 := fun c => (pumpRe_laurent_four c ω t).2.1
  have l3 := fun c => (pumpRe_laurent_four c ω t).2.2.1
  have l4 := fun c => (pumpRe_laurent_four c ω t).2.2.2
  simp only [tsum5, yyAmp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, l1, l2, l3, l4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Complex.star_def, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring

/-- **The product of two harmonics of `ωt`**: `Re{a e^{jωt}} Re{b e^{jωt}} =
½ Re(a b̄) + Re{(ab/2) e^{2jωt}}` (`yy_harm`). -/
@[tmio T, powerlib_foundation] theorem pumpRe_mul (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t =
      (a * star b).re / 2 + NormalForm.pumpRe (a * b / 2) (2 * ω) t := by
  have h := yy_harm 0 a 0 0 b 0 ω t
  simp only [tsum5, yyAmp, NormalForm.pumpRe, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im, Complex.normSq_ofNat,
    Complex.re_ofNat, Complex.im_ofNat] at h ⊢
  linear_combination h

/-- **The product of a harmonic of `ωt` and one of `2ωt`**: `Re{a e^{jωt}} Re{b e^{2jωt}} =
Re{(āb/2) e^{jωt}} + Re{(ab/2) e^{3jωt}}` (`yy_harm`). -/
@[tmio T, powerlib_foundation] theorem pumpRe_mul_two (a b : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b (2 * ω) t =
      NormalForm.pumpRe (star a * b / 2) ω t + NormalForm.pumpRe (a * b / 2) (3 * ω) t := by
  have h := yy_harm 0 a 0 0 0 b ω t
  simp only [tsum5, yyAmp, NormalForm.pumpRe, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im, Complex.normSq_ofNat,
    Complex.re_ofNat, Complex.im_ofNat] at h ⊢
  linear_combination h

/-- `(ab c̄ + a b̄ c + ā b c)/4`: the `e^{jθ}` amplitude of
`Re{a e^{jθ}} Re{b e^{jθ}} Re{c e^{jθ}}`. -/
def cube1 (a b c : ℂ) : ℂ := (a * b * star c + a * star b * c + star a * b * c) / 4

/-- `abc/4`: the `e^{3jθ}` amplitude of `Re{a e^{jθ}} Re{b e^{jθ}} Re{c e^{jθ}}`. -/
def cube3 (a b c : ℂ) : ℂ := a * b * c / 4

/-- **The product of three harmonics of `ωt`**: `Re{a e^{jωt}} Re{b e^{jωt}} Re{c e^{jωt}} =
Re{cube1 a b c e^{jωt}} + Re{cube3 a b c e^{3jωt}}` (`kky_harm`). -/
@[tmio T, powerlib_foundation] theorem pumpRe_mul_mul (a b c : ℂ) (ω t : ℝ) :
    NormalForm.pumpRe a ω t * NormalForm.pumpRe b ω t * NormalForm.pumpRe c ω t =
      NormalForm.pumpRe (cube1 a b c) ω t + NormalForm.pumpRe (cube3 a b c) (3 * ω) t := by
  have h := kky_harm a b 0 c 0 ω t
  simp only [tsum5, kkyAmp, cube1, cube3, NormalForm.pumpRe, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im, Complex.normSq_ofNat,
    Complex.re_ofNat, Complex.im_ofNat] at h ⊢
  linear_combination h

/-- The harmonic coefficients `R̂_h` (`|h| ≤ 4`) of `c + Re{A e^{jωt}} + Re{B e^{2jωt}} +
Re{C e^{3jωt}} + Re{D e^{4jωt}}`: `R̂₀ = c`, `R̂_{±n}` the half amplitudes and their conjugates. -/
def trigCoeffs4 (c : Matrix X X ℝ) (A B C D : Matrix X X ℂ) (h : ℤ) : Matrix X X ℂ :=
  if h = 0 then c.map (algebraMap ℝ ℂ) else
  if h = 1 then (1 / 2 : ℂ) • A else if h = -1 then (1 / 2 : ℂ) • A.map star else
  if h = 2 then (1 / 2 : ℂ) • B else if h = -2 then (1 / 2 : ℂ) • B.map star else
  if h = 3 then (1 / 2 : ℂ) • C else if h = -3 then (1 / 2 : ℂ) • C.map star else
  if h = 4 then (1 / 2 : ℂ) • D else if h = -4 then (1 / 2 : ℂ) • D.map star else 0

omit [Fintype X] [DecidableEq X] in
/-- **A real trigonometric polynomial of degree `4` in `ωt` in the harmonic form of
`CoupledAllOrders.coupled_kappa`**: `c + Re{A e^{jωt}} + Re{B e^{2jωt}} + Re{C e^{3jωt}} +
Re{D e^{4jωt}} = ∑_{|h| ≤ 4} e^{jhωt} R̂_h` with `R̂ = trigCoeffs4 c A B C D`. -/
@[tmio T, powerlib_foundation] theorem trig_four (c : Matrix X X ℝ) (A B C D : Matrix X X ℂ)
    (ω t : ℝ) :
    (c + TwoToOne.modReal A ω t + TwoToOne.modReal B (2 * ω) t +
        TwoToOne.modReal C (3 * ω) t + TwoToOne.modReal D (4 * ω) t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR 4, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • trigCoeffs4 c A B C D h := by
  have hS : hR 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  have he : ∀ h : ℤ, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) =
      ((Real.cos (h * (ω * t)) : ℝ) : ℂ) + ((Real.sin (h * (ω * t)) : ℝ) : ℂ) * I := fun h => by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  have e2 : 2 * ω * t = 2 * (ω * t) := by ring
  have e3 : 3 * ω * t = 3 * (ω * t) := by ring
  have e4 : 4 * ω * t = 4 * (ω * t) := by ring
  rw [hS]
  ext i j
  simp (config := {decide := true}) only [Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, he, TwoToOne.modReal, NormalForm.pumpRe, e2, e3, e4, trigCoeffs4,
    Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, neg_mul, zero_mul, one_mul,
    Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg, ite_true, ite_false]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.coe_algebraMap,
      neg_mul, smul_eq_mul,
      Complex.normSq_ofNat] <;>
    ring_nf

/-- The harmonic coefficients `R̂_h` (`|h| ≤ 3`) of `c + Re{A e^{jωt}} + Re{B e^{2jωt}} +
Re{C e^{3jωt}}`: `R̂₀ = c`, `R̂_{±1} = A/2, Ā/2`, `R̂_{±2} = B/2, B̄/2`, `R̂_{±3} = C/2, C̄/2`. -/
def trigCoeffs (c : Matrix X X ℝ) (A B C : Matrix X X ℂ) (h : ℤ) : Matrix X X ℂ :=
  if h = 0 then c.map (algebraMap ℝ ℂ) else
  if h = 1 then (1 / 2 : ℂ) • A else if h = -1 then (1 / 2 : ℂ) • A.map star else
  if h = 2 then (1 / 2 : ℂ) • B else if h = -2 then (1 / 2 : ℂ) • B.map star else
  if h = 3 then (1 / 2 : ℂ) • C else if h = -3 then (1 / 2 : ℂ) • C.map star else 0

omit [Fintype X] [DecidableEq X] in
/-- `trigCoeffs` is `trigCoeffs4` without the fourth harmonic. -/
@[tmio T, powerlib_foundation] theorem trigCoeffs4_zero (c : Matrix X X ℝ) (A B C : Matrix X X ℂ) :
    trigCoeffs4 c A B C 0 = trigCoeffs c A B C := by
  funext h
  simp [trigCoeffs4, trigCoeffs]

omit [Fintype X] [DecidableEq X] in
/-- **A real trigonometric polynomial of degree `3` in `ωt` in the harmonic form of
`CoupledAllOrders.coupled_kappa`**: `c + Re{A e^{jωt}} + Re{B e^{2jωt}} + Re{C e^{3jωt}} =
∑_{|h| ≤ 3} e^{jhωt} R̂_h` with `R̂ = trigCoeffs c A B C` (`trig_four` with `D = 0`). -/
@[tmio T, powerlib_foundation] theorem trig_three (c : Matrix X X ℝ) (A B C : Matrix X X ℂ)
    (ω t : ℝ) :
    (c + TwoToOne.modReal A ω t + TwoToOne.modReal B (2 * ω) t +
        TwoToOne.modReal C (3 * ω) t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR 3, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • trigCoeffs c A B C h := by
  have h4 := trig_four c A B C 0 ω t
  have hD : TwoToOne.modReal (0 : Matrix X X ℂ) (4 * ω) t = 0 := by
    ext i j; simp [TwoToOne.modReal, NormalForm.pumpRe]
  rw [hD, add_zero, trigCoeffs4_zero] at h4
  rw [h4]
  refine (Finset.sum_subset (by decide : hR 3 ⊆ hR 4) fun h hh h3 => ?_).symm
  have : h = 4 ∨ h = -4 := by simp only [hR, Finset.mem_Icc] at hh h3; omega
  rcases this with rfl | rfl <;> simp [trigCoeffs]

end powerlib.ParametricResonance.CoupledOrbitMixed
