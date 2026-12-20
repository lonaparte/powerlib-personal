import theorem.ParametricResonance.CoupledAllOrders

/-! # `Δ` and `Δ₃` of a forced orbit as harmonic determinants

`SeriesAllOrders.physSeries_kappa_low` gives the first two coefficients of the critical exponent of
a forced orbit through the second-order quantity `Δ = ForcedOrbitSecond.orbitMixed P Q A_s ω A₀'
A₁ R₂` and the third-order quantity `Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ R₂ R₃`;
`CoupledAllOrders.coupled_kappa` gives the same coefficients through the graded harmonic
recursion `G = CoupledAllOrders.physCoupledN P Q A_s ω A₀' A₁ L R̂` once the lower harmonic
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
open CoupledThirdOrder (norm_le_of_trig harmG ser2)
open CoupledAllOrders (physCoupledN)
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

end powerlib.ParametricResonance.CoupledOrbitMixed
