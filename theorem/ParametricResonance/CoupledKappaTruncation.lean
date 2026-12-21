import theorem.ParametricResonance.CoupledSecondCoeffs

/-! # Coupled block cores: no fixed truncation of the remainder harmonics gives `κ₃`

`CoupledAllOrders.coupled_kappa` gives the critical exponent `κₖ = T harmG G k/(2 Re a₁)` of a
coupled block core whose remainder grades are trigonometric polynomials `|h| ≤ L`, and
`CoupledAllOrders.coupled_kappa_limit` gives it for remainders with infinitely many harmonics as a
limit over truncations. This file shows that the limit is needed from `k = 3` on: for a single far
harmonic pair `R̂_{0,±H}` of the first remainder grade, `harmG 0 … harmG 2` do not see it, but
`harmG 3` does, through `a₄ = x y/(j(2 − 2H)ν)`, so every truncation `|h| ≤ L < H` misses `κ₃`.

* `rhsG_zero`, `rhsG_two`, `drive_three`: the right-hand sides of orders one and three and the
  forcing of order three of the graded recursion (generic graded data).
* `coeffs_far_harmonic` (generic graded data): grade 0 supported on `|h| ≤ 1` with critical column
  `lin₀ c₀(m) = a c₀(m) + b conj c₀(−m)`, grade 1 acting as `c ↦ K₊ c(m − 2H) + K₋ c(m + 2H)`
  (`K₊ e_p = 0`, `(K₊)_{pq} = x`, `K₋ e_p = y e_q`), higher grades `0`, `H ≥ 4`: then `c₁ = 0`,
  `c₂` is `y/(j(2 − 2H)ν) e_q` at `m = 1 − 2H` only, `a₁ = a`, `b₁ = b`,
  `a₂ = b₂ = a₃ = b₃ = b₄ = 0` and `a₄ = x y/(j(2 − 2H)ν)`.
* `harmG_far_harmonic`: then `harmG 0 = |a|² − |b|²`, `harmG 1 = harmG 2 = 0` and
  `harmG 3 = 2 Re(ā x y/(j(2 − 2H)ν))`.
* `farRem`, `harmG_truncation`: the same for `physCoupledN P Q A_s ω A₀' A₁ L (farRem H R_x R_y)`
  with the critical columns `C e_p = a e_p`, `A₊ e_p = 0`, `A₋ e_p = b e_q` of the modal core and
  `K_H e_p = 0`, `(K_H)_{pq} = x`, `K_{−H} e_p = y e_q` of the remainder: `harmG 3` is
  `2 Re(ā x y/(j(2 − 2H)ω/2))` for `L ≥ H` and `0` for every truncation `L < H`.
* `truncation_witness`: explicit data. Two states (`Y = Fin 0`, `P = Q = 1`),
  `A₀' = [[−3, −4], [4, −3]]`, `A₁ = 5 [[1, −j], [−j, −1]]`, so `a = −3 + 4j`, `b = 5` (on the
  first-order boundary `|a| = |b|`, `Re a < 0`), and the real remainder
  `R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]])`, `H ≥ 4`: `harmG 0 = harmG 1 = harmG 2 = 0`, and
  `harmG 3 = 8/((H − 1)ω) > 0` for `L ≥ H`, `0` for `1 ≤ L < H`.
* `witnessRem`, `kappa_truncation_witness`: the same data as a forced orbit, at the level of the
  critical exponent itself (`CoupledAllOrders.coupled_kappa` for the real remainder
  `R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]])` truncated to `|h| ≤ L`): `κ₀ = κ₁ = κ₂ = 0` and
  `κ₃ = −(8π/3)/((H − 1)ω²)` for `L ≥ H`, `κ₃ = 0` for `L < H`; for `L ≥ H` every Floquet
  multiplier lies inside the unit circle for all small `ε > 0`
  (`CoupledAllOrders.physical_coupled_all_orders`).

Scope.
* Generic mathematics; no model family.
* `truncation_witness` is at the level of the harmonic decisive quantities `harmG k`;
  `kappa_truncation_witness` instantiates `CoupledAllOrders.coupled_kappa` (`k = 3`,
  `Re a₁ = −3 ≠ 0`, `harmG i = 0` for `i < 3`, continuous `R₀`, `ρ(e^{TA_s}) = 0` for the empty
  stable block) and gives the critical exponent `κ₃ = T harmG 3/(2 Re a₁)` of the full and of the
  truncated remainder, and the verdict for the full one.
* `H ≥ 4` keeps the far harmonic out of `c₃(m)`, `|m| ≤ 3`; smaller `H` add further terms.

Source: the wave-14 question of this library (whether a fixed truncation `|h| ≤ H` gives `κₖ`
exactly, left open in `theorem/ParametricResonance/CoupledAllOrders.lean`, Scope);
`GradedHarmonic.GData.cG_succ`, `CoupledAllOrders.harmG_pairs`, `CoupledAllOrders.physCoupledN`,
`CoupledSecondCoeffs.rhsG_one`, `CoupledSecondCoeffs.drive_two`, `CoupledAllOrders.coupled_kappa`,
`CoupledAllOrders.physical_coupled_all_orders`
(`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/CoupledAllOrders.lean`,
`theorem/ParametricResonance/CoupledSecondCoeffs.lean`).

Results.
* `rhsG_zero`, `rhsG_two`, `drive_three` — the recursion at orders one to three.
* `coeffs_far_harmonic` — the coefficients up to fourth order with one far harmonic.
* `harmG_far_harmonic` — the harmonic decisive quantities up to third order.
* `farRem` — a single far harmonic pair of the first remainder grade (definition).
* `harmG_truncation` — `harmG 3` sees the far harmonic, every truncation `L < H` misses it.
* `truncation_witness` — explicit two-state data.
* `witnessRem` — the real remainder of the witness, truncated to `|h| ≤ L` (definition).
* `kappa_truncation_witness` — the witness at the level of `κ₃`, and its verdict.

Corrections.
None: it settles the open question of `CoupledAllOrders` (no fixed truncation is exact for `κ₃`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledKappaTruncation

open Matrix Complex Finset
open CoupledThirdOrder (grade0)
open CoupledAllOrders (coupledDataN physCoupledN)
open BlockThirdOrderClosedForm (HData modU modV c0 cj realify2)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (harmG)
open CoupledAllOrders (harmG_pairs)
open CoupledSecondCoeffs (rhsG_one drive_two)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The right-hand side of order one of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_zero (G : GData Y) (m : ℤ) :
    G.rhsG 0 m = G.linG 0 (G.cG 0) m - (G.aG 1 • G.cG 0 m + G.bG 1 • cj (G.cG 0 (-m))) := by
  simp only [GData.rhsG, GData.rhsD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub]
  simp only [GData.aD, zero_smul, GData.bD, zero_add, GData.aG, GData.bG]

/-- The right-hand side of order three of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_two (G : GData Y) (m : ℤ) :
    G.rhsG 2 m = G.drive G.cG 2 m - (G.aG 1 • G.cG 2 m + G.bG 1 • cj (G.cG 2 (-m)) +
      (G.aG 2 • G.cG 1 m + G.bG 2 • cj (G.cG 1 (-m))) +
      (G.aG 3 • G.cG 0 m + G.bG 3 • cj (G.cG 0 (-m)))) := by
  simp only [GData.rhsG, GData.rhsD, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp only [GData.aD, zero_smul, GData.bD, zero_add, GData.aG, GData.bG, add_assoc]

omit [DecidableEq Y] in
/-- The forcing of order three of a coefficient sequence. -/
@[tmio T, powerlib_foundation] theorem drive_three (G : GData Y)
    (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) : G.drive c 3 m =
      G.linG 0 (c 3) m + G.linG 1 (c 2) m + G.linG 2 (c 1) m + G.linG 3 (c 0) m := by
  simp only [GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- **The graded coefficients up to fourth order with a single far remainder harmonic.** Let the
grade-0 action of `G` be supported on `|h| ≤ 1` with `lin₀ c₀ (m) = a c₀(m) + b conj c₀(−m)`
(the critical column of the core is `a e_p` at `h = 0`, `b e_q` at `h = −1`, `0` at `h = 1`), let
grade 1 act as `c ↦ K₊ c(m − 2H) + K₋ c(m + 2H)` with `K₊ e_p = 0`, `K₋ e_p = y e_q`,
`(K₊)_{pq} = x`, and let the higher grades vanish. For `H ≥ 4`: `a₁ = a`, `b₁ = b`,
`a₂ = b₂ = a₃ = b₃ = b₄ = 0` and `a₄ = x y/(j(2 − 2H)ν)`. -/
@[tmio T, powerlib_foundation] theorem coeffs_far_harmonic (G : GData Y) (a b x y : ℂ)
    {H : ℤ} (hH : 4 ≤ H)
    (h0 : ∀ m, G.linG 0 c0 m = a • c0 m + b • cj (c0 (-m)))
    (hK0 : ∀ h, h ≠ 0 → h ≠ 1 → h ≠ -1 → G.K 0 h = 0)
    {Kp Km : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (h1 : ∀ c m, G.linG 1 c m = Kp *ᵥ c (m - 2 * H) + Km *ᵥ c (m + 2 * H))
    (h2 : ∀ g, 2 ≤ g → ∀ c m, G.linG g c m = 0)
    (hp : Kp *ᵥ Pi.single (Sum.inl 0) 1 = 0) (hm : Km *ᵥ Pi.single (Sum.inl 0) 1 =
      y • Pi.single (Sum.inl 1) 1) (hx : Kp (Sum.inl 0) (Sum.inl 1) = x) :
    G.aG 1 = a ∧ G.bG 1 = b ∧ G.aG 2 = 0 ∧ G.bG 2 = 0 ∧ G.aG 3 = 0 ∧ G.bG 3 = 0 ∧
      G.aG 4 = x * y / (I * ((2 - 2 * H : ℤ) : ℂ) * (G.ν : ℂ)) ∧ G.bG 4 = 0 := by
  have cjs : cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
    funext i; rcases i with i | i
    · fin_cases i <;> simp [cj]
    · simp [cj]
  have cj0 : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by funext i; simp [cj]
  have c0e : ∀ m : ℤ, m ≠ 1 → (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := fun m hm => by simp [c0, hm]
  have c01 : (c0 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 0) 1 := by simp [c0]
  have lz : ∀ g m, G.linG g (0 : ℤ → Fin 2 ⊕ Y → ℂ) m = 0 := fun g m => by
    simp [GData.linG]
  have L0 : ∀ (c : ℤ → Fin 2 ⊕ Y → ℂ) m,
      (∀ h : ℤ, (h = 0 ∨ h = 1 ∨ h = -1) → c (m - 2 * h) = 0) → G.linG 0 c m = 0 := by
    intro c m hc
    simp only [GData.linG]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : h = 0 ∨ h = 1 ∨ h = -1
    · rw [hc h hh, Matrix.mulVec_zero]
    · push Not at hh
      rw [hK0 h hh.1 hh.2.1 hh.2.2, Matrix.zero_mulVec]
  have ha1 : G.aG 1 = a := by
    simp only [GData.aG, GData.aD, GData.drive, zero_add, Finset.sum_range_one, Nat.sub_zero,
      GData.cG_zero]
    rw [h0, c01, c0e (-(1 : ℤ)) (by norm_num), cj0]; simp
  have hb1 : G.bG 1 = b := by
    simp only [GData.bG, GData.bD, GData.drive, zero_add, Finset.sum_range_one, Nat.sub_zero,
      GData.cG_zero]
    rw [h0, c0e (-1) (by norm_num), neg_neg, c01, cjs]; simp
  have hc1 : G.cG 1 = 0 := by
    funext m
    rw [GData.cG_succ, rhsG_zero, GData.cG_zero, h0, ha1, hb1, sub_self, HData.solve_zero]
    rfl
  have ha2 : G.aG 2 = 0 := by
    simp only [GData.aG, GData.aD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero]
    rw [hc1, lz, h1, c0e (1 - 2 * H) (by omega), c0e (1 + 2 * H) (by omega)]
    simp
  have hb2 : G.bG 2 = 0 := by
    simp only [GData.bG, GData.bD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero]
    rw [hc1, lz, h1, c0e (-1 - 2 * H) (by omega), c0e (-1 + 2 * H) (by omega)]
    simp
  set d := y / (I * ((2 - 2 * H : ℤ) : ℂ) * (G.ν : ℂ)) with hd
  have hc2 : ∀ m, G.cG 2 m = if m = 1 - 2 * H then d • Pi.single (Sum.inl 1) 1 else 0 := by
    intro m
    rw [GData.cG_succ, rhsG_one, hc1, GData.cG_zero, ha2, hb2, lz, h1]
    simp only [Pi.zero_apply, smul_zero, cj0, zero_smul, add_zero, zero_add, sub_zero]
    by_cases hm1 : m = 1 - 2 * H
    · rw [ite_eq_left hm1, hm1, c0e (1 - 2 * H - 2 * H) (by omega),
        show 1 - 2 * H + 2 * H = 1 by ring, c01, hm, Matrix.mulVec_zero, zero_add]
      funext i
      rcases i with i | i
      · fin_cases i
        · simp [HData.solve, GData.base]
        · simp only [HData.solve, GData.base, Sum.elim_inl, hd]
          simp
          ring_nf
      · simp [HData.solve, GData.base, Matrix.mulVec, dotProduct]
    · rw [ite_eq_right hm1, c0e (m + 2 * H) (by omega)]
      by_cases hm2 : m - 2 * H = 1
      · rw [hm2, c01, hp]
        simp only [Matrix.mulVec_zero, add_zero]
        exact HData.solve_zero _ _
      · rw [c0e _ hm2]
        simp only [Matrix.mulVec_zero, add_zero]
        exact HData.solve_zero _ _
  have c2z : ∀ m, m ≠ 1 - 2 * H → G.cG 2 m = 0 := fun m hm => by rw [hc2, ite_eq_right hm]
  have ha3 : G.aG 3 = 0 := by
    simp only [GData.aG, GData.aD, drive_two]
    rw [L0 _ _ fun h hh => c2z _ (by omega), hc1, lz, h2 2 le_rfl]
    simp
  have hb3 : G.bG 3 = 0 := by
    simp only [GData.bG, GData.bD, drive_two]
    rw [L0 _ _ fun h hh => c2z _ (by omega), hc1, lz, h2 2 le_rfl]
    simp
  have hc3 : ∀ m : ℤ, -3 ≤ m → m ≤ 3 → G.cG 3 m = 0 := by
    intro m hm1 hm2
    rw [GData.cG_succ, rhsG_two, drive_two, L0 _ _ fun h hh => c2z _ (by omega), hc1, lz,
      h2 2 le_rfl, c2z m (by omega), c2z (-m) (by omega), ha3, hb3]
    simp only [Pi.zero_apply, smul_zero, cj0, zero_smul, add_zero, sub_zero]
    exact HData.solve_zero _ _
  refine ⟨ha1, hb1, ha2, hb2, ha3, hb3, ?_, ?_⟩
  · simp only [GData.aG, GData.aD, drive_three]
    rw [L0 _ _ fun h hh => hc3 _ (by omega) (by omega), hc1, lz, h2 3 (by norm_num),
      h1, hc2, hc2, ite_eq_left rfl, ite_eq_right (by omega)]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hx, hd]
    ring
  · simp only [GData.bG, GData.bD, drive_three]
    rw [L0 _ _ fun h hh => hc3 _ (by omega) (by omega), hc1, lz, h2 3 (by norm_num),
      h1, c2z _ (by omega), c2z _ (by omega)]
    simp

/-- **The harmonic decisive quantities with a single far remainder harmonic** (hypotheses of
`coeffs_far_harmonic`): `harmG 0 = |a|² − |b|²`, `harmG 1 = harmG 2 = 0` and
`harmG 3 = 2 Re(ā x y/(j(2 − 2H)ν))`. -/
@[tmio T, powerlib_foundation] theorem harmG_far_harmonic (G : GData Y) (a b x y : ℂ)
    {H : ℤ} (hH : 4 ≤ H)
    (h0 : ∀ m, G.linG 0 c0 m = a • c0 m + b • cj (c0 (-m)))
    (hK0 : ∀ h, h ≠ 0 → h ≠ 1 → h ≠ -1 → G.K 0 h = 0)
    {Kp Km : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (h1 : ∀ c m, G.linG 1 c m = Kp *ᵥ c (m - 2 * H) + Km *ᵥ c (m + 2 * H))
    (h2 : ∀ g, 2 ≤ g → ∀ c m, G.linG g c m = 0)
    (hp : Kp *ᵥ Pi.single (Sum.inl 0) 1 = 0) (hm : Km *ᵥ Pi.single (Sum.inl 0) 1 =
      y • Pi.single (Sum.inl 1) 1) (hx : Kp (Sum.inl 0) (Sum.inl 1) = x) :
    harmG G 0 = ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧ harmG G 1 = 0 ∧ harmG G 2 = 0 ∧
      harmG G 3 = 2 * (star a * (x * y / (I * ((2 - 2 * H : ℤ) : ℂ) * (G.ν : ℂ)))).re := by
  obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4⟩ :=
    coeffs_far_harmonic G a b x y hH h0 hK0 h1 h2 hp hm hx
  obtain ⟨e0, e1⟩ := harmG_pairs G 0
  obtain ⟨e2, e3⟩ := harmG_pairs G 1
  simp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero] at e0 e1 e2 e3
  have r0 : realify2 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [realify2]
  have md : ∀ M, Boundary.mixedDet M 0 = 0 := fun M => by simp [Boundary.mixedDet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; simp [ha1, hb1]
  · rw [e1]; simp [ha2, hb2, r0, md]
  · rw [e2]; simp [ha2, hb2, ha3, hb3, r0, md]
  · rw [e3]
    simp only [ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, r0, md, add_zero]
    simp only [Boundary.mixedDet, realify2, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      add_zero, sub_zero, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    ring

/-- **A single far harmonic of the first remainder grade**: `R̂_{0,H} = R_x`, `R̂_{0,−H} = R_y`,
all other remainder harmonics `0`. -/
def farRem (H : ℕ) (Rx Ry : Matrix X X ℂ) (n : ℕ) (h : ℤ) : Matrix X X ℂ :=
  if n = 0 then (if h = (H : ℤ) then Rx else if h = -(H : ℤ) then Ry else 0) else 0

omit [DecidableEq X] in
/-- **No fixed truncation of the remainder harmonics gives `κ₃`.** Let the modal core of
`physCoupledN P Q A_s ω A₀' A₁` have the critical columns `C e_p = a e_p`, `A₊ e_p = 0`,
`A₋ e_p = b e_q` (`C = modU Q A₀' P modV`, `A₊ = modU (A/2) modV`, `A₋ = modU (Ā/2) modV`,
`A = Q A₁ P`), and let the first remainder grade have the single harmonic pair
`R̂_{0,±H}` (`H ≥ 4`, `farRem`) with modal columns `K_H e_p = 0`, `(K_H)_{pq} = x`,
`K_{−H} e_p = y e_q` (`K_h = modU Q R̂_{0,h} P modV`). Then for every harmonic order `L ≥ 1`:
`harmG 0 = |a|² − |b|²`, `harmG 1 = harmG 2 = 0`, and `harmG 3 = 2 Re(ā x y/(j(2 − 2H)ω/2))`
if `L ≥ H`, `harmG 3 = 0` if `L < H`. So on the boundary `|a| = |b|`, `Re a ≠ 0`, every
truncation `|h| ≤ L < H` gives `κ₃ = T harmG 3/(2 Re a) = 0`
(`CoupledAllOrders.coupled_kappa`), while the remainder itself gives
`κ₃ = T Re(ā x y/(j(2 − 2H)ω/2))/Re a`. -/
@[tmio T, powerlib_foundation] theorem harmG_truncation (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (a b x y : ℂ) {H : ℕ} (hH : 4 ≤ H) (Rx Ry : Matrix X X ℂ)
    (hC : (modU * (Q * A0' * P).map (algebraMap ℝ ℂ) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
      *ᵥ Pi.single (Sum.inl 0) 1 = a • Pi.single (Sum.inl 0) 1)
    (hAp : (modU * ((1 / 2 : ℂ) • (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))) *
      modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 = 0)
    (hAm : (modU * ((1 / 2 : ℂ) • (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).map
      star) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 =
        b • Pi.single (Sum.inl 1) 1)
    (hRx : (modU * (Q.map (algebraMap ℝ ℂ) * Rx * P.map (algebraMap ℝ ℂ)) * modV :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 = 0)
    (hx : (modU * (Q.map (algebraMap ℝ ℂ) * Rx * P.map (algebraMap ℝ ℂ)) * modV :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 0) (Sum.inl 1) = x)
    (hRy : (modU * (Q.map (algebraMap ℝ ℂ) * Ry * P.map (algebraMap ℝ ℂ)) * modV :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 =
        y • Pi.single (Sum.inl 1) 1) {L : ℕ} (hL : 1 ≤ L) :
    harmG (physCoupledN P Q As ω A0' A1 L (farRem H Rx Ry)) 0 = ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧
      harmG (physCoupledN P Q As ω A0' A1 L (farRem H Rx Ry)) 1 = 0 ∧
      harmG (physCoupledN P Q As ω A0' A1 L (farRem H Rx Ry)) 2 = 0 ∧
      harmG (physCoupledN P Q As ω A0' A1 L (farRem H Rx Ry)) 3 =
        if H ≤ L then 2 * (star a * (x * y / (I * ((2 - 2 * H : ℤ) : ℂ) *
          ((ω / 2 : ℝ) : ℂ)))).re else 0 := by
  set G := physCoupledN P Q As ω A0' A1 L (farRem H Rx Ry) with hG
  set Kx : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
    modU * (Q.map (algebraMap ℝ ℂ) * Rx * P.map (algebraMap ℝ ℂ)) * modV
  set Ky : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
    modU * (Q.map (algebraMap ℝ ℂ) * Ry * P.map (algebraMap ℝ ℂ)) * modV
  have ite_mv : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) v,
      (if p then M else 0) *ᵥ v = if p then M *ᵥ v else 0 := by
    intro p _ M v; split_ifs <;> simp
  have m0 : (0 : ℤ) ∈ hR L := by simp [hR]
  have m1 : (1 : ℤ) ∈ hR L := by simp only [hR, Finset.mem_Icc]; omega
  have m2 : (-1 : ℤ) ∈ hR L := by simp only [hR, Finset.mem_Icc]; omega
  have hHm : ((H : ℤ) ∈ hR L) ↔ H ≤ L := by simp only [hR, Finset.mem_Icc]; omega
  have hHm' : (-(H : ℤ) ∈ hR L) ↔ H ≤ L := by simp only [hR, Finset.mem_Icc]; omega
  have hH0 : H ≠ 0 := by omega
  have cjs : cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
    funext i; rcases i with i | i
    · fin_cases i <;> simp [cj]
    · simp [cj]
  have cj0 : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by funext i; simp [cj]
  have c0e : ∀ m : ℤ, m ≠ 1 → (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := fun m hm => by simp [c0, hm]
  have c01 : (c0 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 0) 1 := by simp [c0]
  have hν : G.ν = ω / 2 := rfl
  have L3 : ∀ (c : ℤ → Fin 2 ⊕ Y → ℂ) m, G.linG 0 c m =
      (modU * (Q * A0' * P).map (algebraMap ℝ ℂ) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
        *ᵥ c m + (modU * ((1 / 2 : ℂ) • (Q.map (algebraMap ℝ ℂ) * A1 *
          P.map (algebraMap ℝ ℂ))) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ c (m - 2) +
      (modU * ((1 / 2 : ℂ) • (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).map
        star) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) *ᵥ c (m + 2) := by
    intro c m
    simp only [hG, GData.linG, physCoupledN, coupledDataN, ite_true, grade0, Matrix.add_mulVec,
      ite_mv, Finset.sum_add_distrib, Finset.sum_ite_eq', m0, m1, m2, mul_zero, sub_zero,
      mul_one, mul_neg, sub_neg_eq_add]
    rfl
  have h0 : ∀ m, G.linG 0 c0 m = a • c0 m + b • cj (c0 (-m)) := by
    intro m
    rw [L3]
    by_cases e1 : m = 1
    · subst e1
      rw [c01, c0e (1 - 2) (by norm_num), c0e (1 + 2) (by norm_num), c0e (-1) (by norm_num), hC,
        cj0]
      simp
    by_cases e3 : m = 3
    · subst e3
      rw [c0e 3 (by norm_num), show (3 : ℤ) - 2 = 1 by norm_num, c01, c0e (3 + 2) (by norm_num),
        c0e (-3) (by norm_num), hAp, cj0]
      simp
    by_cases e5 : m = -1
    · subst e5
      rw [c0e (-1) (by norm_num), c0e (-1 - 2) (by norm_num), show (-1 : ℤ) + 2 = 1 by norm_num,
        c01, neg_neg, c01, hAm, cjs]
      simp
    · rw [c0e m e1, c0e (m - 2) (by omega), c0e (m + 2) (by omega), c0e (-m) (by omega), cj0]
      simp
  have hK0 : ∀ h, h ≠ 0 → h ≠ 1 → h ≠ -1 → G.K 0 h = 0 := by
    intro h e0 e1 e2
    simp [hG, physCoupledN, coupledDataN, grade0, e0, e1, e2]
  have h1 : ∀ c m, G.linG 1 c m = (if H ≤ L then Kx else 0) *ᵥ c (m - 2 * H) +
      (if H ≤ L then Ky else 0) *ᵥ c (m + 2 * H) := by
    intro c m
    have e : ∀ h : ℤ, G.K 1 h *ᵥ c (m - 2 * h) = (if h = (H : ℤ) then Kx *ᵥ c (m - 2 * H)
        else 0) + (if h = -(H : ℤ) then Ky *ᵥ c (m + 2 * H) else 0) := by
      intro h
      simp only [hG, physCoupledN, coupledDataN, farRem, one_ne_zero, ite_false, Nat.sub_self,
        ite_true]
      by_cases eH : h = (H : ℤ)
      · have : h ≠ -(H : ℤ) := by omega
        simp [eH, hH0]; rfl
      · by_cases eH' : h = -(H : ℤ)
        · simp [eH', sub_eq_add_neg, hH0]; rfl
        · simp [eH, eH']
    simp only [GData.linG, e, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases hHL : H ≤ L
    · simp [hG, physCoupledN, coupledDataN, hHL, hHm.2 hHL, hHm'.2 hHL]
    · have n1 : (H : ℤ) ∉ hR L := fun h => hHL (hHm.1 h)
      have n2 : -(H : ℤ) ∉ hR L := fun h => hHL (hHm'.1 h)
      simp [hG, physCoupledN, coupledDataN, hHL, n1, n2]
  have h2 : ∀ g, 2 ≤ g → ∀ c m, G.linG g c m = 0 := by
    intro g hg c m
    have : g ≠ 0 := by omega
    have : g - 1 ≠ 0 := by omega
    simp [GData.linG, physCoupledN, coupledDataN, farRem, *]
  have hp : (if H ≤ L then Kx else 0) *ᵥ Pi.single (Sum.inl 0) 1 = 0 := by
    split_ifs
    · exact hRx
    · exact Matrix.zero_mulVec _
  have hm : (if H ≤ L then Ky else 0) *ᵥ Pi.single (Sum.inl 0) 1 =
      (if H ≤ L then y else 0) • Pi.single (Sum.inl 1) 1 := by
    split_ifs
    · exact hRy
    · rw [Matrix.zero_mulVec, zero_smul]
  have hx' : (if H ≤ L then Kx else 0) (Sum.inl 0) (Sum.inl 1) = if H ≤ L then x else 0 := by
    split_ifs
    · exact hx
    · rfl
  obtain ⟨e0, e1, e2, e3⟩ := harmG_far_harmonic G a b _ _ (H := H) (by exact_mod_cast hH) h0 hK0
    h1 h2 hp hm hx'
  refine ⟨e0, e1, e2, ?_⟩
  rw [e3, hν]
  split_ifs <;> simp

/-- **The explicit two-state data of `truncation_witness`**: `P = Q = 1` on `Fin 2 ⊕ Fin 0`, no
stable block, `A₀' = [[−3, −4], [4, −3]]`, `A₁ = 5 [[1, −j], [−j, −1]]` and the single remainder
harmonic pair `R̂_{0,±H} = ½ [[1, ∓j], [∓j, −1]]`, i.e. `R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]])`,
truncated to `|h| ≤ L`. -/
def witnessG (ω : ℝ) (H L : ℕ) : GData (Fin 0) :=
  physCoupledN (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) 1 0 ω
    (fromBlocks !![-3, -4; 4, -3] 0 0 0) (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0) L
    (farRem H (fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0)
      (fromBlocks ((1 / 2 : ℂ) • !![1, I; I, -1]) 0 0 0))

/-- **Explicit witness: no fixed truncation gives `κ₃`.** For the two-state data `witnessG ω H L`
(`ω > 0`, `H ≥ 4`, harmonic order `L ≥ 1`): `a₁ = −3 + 4j`, `b₁ = 5` lie on the first-order
boundary, `harmG 0 = harmG 1 = harmG 2 = 0`, and `harmG 3 = 8/((H − 1)ω)` if `L ≥ H`, `0` if
`L < H`. The remainder `R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]])` thus has
`κ₃ = T harmG 3/(2 Re a₁) = −(8π/3)/((H − 1)ω²) ≠ 0`, while each of its truncations `|h| ≤ L < H`
(all `0`) has `κ₃ = 0`. -/
@[tmio T, powerlib_foundation] theorem truncation_witness {ω : ℝ} (hω : 0 < ω) {H : ℕ}
    (hH : 4 ≤ H) {L : ℕ} (hL : 1 ≤ L) :
    (witnessG ω H L).aG 1 = -3 + 4 * I ∧ (witnessG ω H L).bG 1 = 5 ∧
      harmG (witnessG ω H L) 0 = 0 ∧ harmG (witnessG ω H L) 1 = 0 ∧
      harmG (witnessG ω H L) 2 = 0 ∧
      harmG (witnessG ω H L) 3 = if H ≤ L then 8 / ((H - 1) * ω) else 0 := by
  have hC : (modU * ((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) *
      (fromBlocks !![-3, -4; 4, -3] 0 0 0) * 1).map (algebraMap ℝ ℂ) * modV :
        Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 =
        (-3 + 4 * I) • Pi.single (Sum.inl 0) 1 := by
    funext i
    rcases i with i | i
    · fin_cases i <;>
      simp [modU, modV, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks] <;> ring_nf <;> norm_num [Complex.ext_iff]
    · exact i.elim0
  have hAp : (modU * ((1 / 2 : ℂ) • (((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ)).map
      (algebraMap ℝ ℂ) * (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0) *
        (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map (algebraMap ℝ ℂ))) * modV :
          Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 = 0 := by
    funext i
    rcases i with i | i
    · fin_cases i <;>
      simp [modU, modV, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks] <;> ring_nf <;> simp
    · exact i.elim0
  have hAm : (modU * ((1 / 2 : ℂ) • (((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ)).map
      (algebraMap ℝ ℂ) * (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0) *
        (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map (algebraMap ℝ ℂ)).map star) * modV :
          Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 =
        (5 : ℂ) • Pi.single (Sum.inl 1) 1 := by
    funext i
    rcases i with i | i
    · fin_cases i <;>
      simp [modU, modV, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks] <;> ring_nf <;> norm_num [Complex.ext_iff]
    · exact i.elim0
  have hRx : (modU * (((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ)).map (algebraMap ℝ ℂ) *
      (fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0) *
        (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map (algebraMap ℝ ℂ)) * modV :
          Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 = 0 := by
    funext i
    rcases i with i | i
    · fin_cases i <;>
      simp [modU, modV, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks] <;> ring_nf <;> simp
    · exact i.elim0
  have hx : (modU * (((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ)).map (algebraMap ℝ ℂ) *
      (fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0) *
        (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map (algebraMap ℝ ℂ)) * modV :
          Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) (Sum.inl 0) (Sum.inl 1) = 1 := by
    simp [modU, modV, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
    ring_nf; simp [Complex.ext_iff]; norm_num
  have hRy : (modU * (((1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ)).map (algebraMap ℝ ℂ) *
      (fromBlocks ((1 / 2 : ℂ) • !![1, I; I, -1]) 0 0 0) *
        (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map (algebraMap ℝ ℂ)) * modV :
          Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ) *ᵥ Pi.single (Sum.inl 0) 1 =
        (1 : ℂ) • Pi.single (Sum.inl 1) 1 := by
    funext i
    rcases i with i | i
    · fin_cases i <;>
      simp [modU, modV, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks] <;> ring_nf <;> norm_num [Complex.ext_iff]
    · exact i.elim0
  obtain ⟨e0, e1, e2, e3⟩ := harmG_truncation (Y := Fin 0) 1 1 0 ω _ _ (-3 + 4 * I) 5 1 1 hH _ _
    hC hAp hAm hRx hx hRy hL
  refine ⟨?_, ?_, ?_, e1, e2, ?_⟩
  · rw [witnessG, CoupledAllOrders.aG_one_physCoupledN]
    have := congrFun hC (Sum.inl 0)
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  · rw [witnessG, CoupledAllOrders.bG_one_physCoupledN _ _ _ _ _ _ hL]
    have := congrFun hAm (Sum.inl 1)
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  · rw [witnessG, e0]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; norm_num
  · rw [witnessG, e3]
    split_ifs
    · have hc : ((2 : ℝ) - 2 * H) * (ω / 2) ≠ 0 := by
        have : (4 : ℝ) ≤ H := by exact_mod_cast hH
        apply mul_ne_zero <;> [linarith; positivity]
      have e : I * ((2 - 2 * H : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) =
          I * (((2 - 2 * H) * (ω / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      set c : ℝ := (2 - 2 * H) * (ω / 2) with hcdef
      have : star (-3 + 4 * I) * (1 * 1 / (I * (c : ℂ))) =
          ((-4 / c : ℝ) : ℂ) + ((3 / c : ℝ) : ℂ) * I := by
        have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
        simp only [star_add, star_neg, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        field_simp
        push_cast
        ring_nf
        simp [I_sq, hc']
        ring
      rw [this]
      simp
      rw [hcdef]
      have : (4 : ℝ) ≤ H := by exact_mod_cast hH
      rw [mul_div_assoc', div_eq_div_iff hc (by apply mul_ne_zero <;> [linarith; positivity])]
      ring
    · rfl

/-! ## The witness at the level of `κ₃` -/

section Kappa

open SeriesAllOrders (seriesKappa physSeries)
open BlockAveraging (expS physJ physLeft physRight)
open Transform (complexSymm)
open Filter Topology
open scoped Matrix.Norms.Operator

/-- **The real remainder of `truncation_witness`, truncated to `|h| ≤ L`**: grade 0 is
`R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]]) = [[cos Hωt, sin Hωt], [sin Hωt, −cos Hωt]]` if
`H ≤ L` (the truncation keeps the harmonic pair `±H`), `0` if `L < H`; the other grades vanish. -/
def witnessRem (ω : ℝ) (H L : ℕ) (n : ℕ) (t : ℝ) : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ :=
  if n = 0 ∧ H ≤ L then
    fromBlocks !![Real.cos (H * ω * t), Real.sin (H * ω * t);
      Real.sin (H * ω * t), -Real.cos (H * ω * t)] 0 0 0
  else 0

set_option maxHeartbeats 1000000 in
/-- **Explicit witness at the level of `κ₃`.** For the two-state forced orbit
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` with `A₀c = complexSymm(0, ω/2)`,
`A₀' = [[−3, −4], [4, −3]]`, `A₁ = 5 [[1, −j], [−j, −1]]` and the remainder
`witnessRem ω H L` (`R₀(t) = Re(e^{jHωt} [[1, −j], [−j, −1]])` truncated to `|h| ≤ L`; `ω > 0`,
`H ≥ 4`, `L ≥ 1`), the Taylor coefficients of the critical exponent
(`SeriesAllOrders.seriesKappa` of `SeriesAllOrders.physSeries`) satisfy `κ₀ = κ₁ = κ₂ = 0` and
`κ₃ = −(8π/3)/((H − 1)ω²)` if `L ≥ H`, `κ₃ = 0` if `L < H`
(`CoupledAllOrders.coupled_kappa` with `truncation_witness`). So the remainder `R₀` (`L = H`) has
`κ₃ ≠ 0`, while every truncation `|h| ≤ L < H` of it has `κ₃ = 0`. For `L ≥ H` the sign decides:
for all small `ε > 0` every Floquet multiplier lies inside the unit circle
(`CoupledAllOrders.physical_coupled_all_orders`, `harmG 3 = 8/((H − 1)ω) > 0`); for `L < H`
the order-three verdict is undecided (`κ₃ = 0`). -/
@[tmio T, powerlib_foundation] theorem kappa_truncation_witness {ω : ℝ} (hω : 0 < ω) {H : ℕ}
    (hH : 4 ≤ H) {L : ℕ} (hL : 1 ≤ L) :
    (∀ j < 3, seriesKappa (physSeries (X := Fin 2 ⊕ Fin 0) (Y := Fin 0) 1 1 0 ω
      (fromBlocks !![-3, -4; 4, -3] 0 0 0)
      (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0) (witnessRem ω H L))
        (2 * Real.pi / ω)
        (expS 0 (2 * Real.pi / ω)) j = 0) ∧
    (seriesKappa (physSeries (X := Fin 2 ⊕ Fin 0) (Y := Fin 0) 1 1 0 ω
      (fromBlocks !![-3, -4; 4, -3] 0 0 0)
      (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0) (witnessRem ω H L))
        (2 * Real.pi / ω)
        (expS 0 (2 * Real.pi / ω)) 3 =
      if H ≤ L then -(8 * Real.pi / 3) / ((H - 1) * ω ^ 2) else 0) ∧
    (H ≤ L → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 0 → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ (fromBlocks (complexSymm 0 (ω / 2)) 0 0 0)
        (fromBlocks !![-3, -4; 4, -3] 0 0 0) (fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0)
        (fun ε t => ∑' n, ε ^ n • witnessRem ω H L n t) ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  obtain ⟨ha1, -, h0, h1, h2, h3⟩ := truncation_witness hω hH hL
  have hH0 : (H : ℤ) ≠ -(H : ℤ) := by omega
  have hA0 : (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) *
      fromBlocks (complexSymm 0 (ω / 2)) 0 0 0 * 1 =
      fromBlocks (complexSymm 0 (ω / 2)) 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one]
  have hρ : spectralRadius ℂ ((expS (0 : Matrix (Fin 0) (Fin 0) ℝ) (2 * Real.pi / ω)).map
      (algebraMap ℝ ℂ)) < 1 := by
    rw [Subsingleton.elim ((expS (0 : Matrix (Fin 0) (Fin 0) ℝ) (2 * Real.pi / ω)).map
      (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have hRc : ∀ n, Continuous (witnessRem ω H L n) := by
    intro n
    unfold witnessRem
    split_ifs
    · refine Continuous.matrix_fromBlocks ?_ continuous_const continuous_const continuous_const
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    · exact continuous_const
  have hRh : ∀ n < 3, ∀ t, (witnessRem ω H L n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) •
        farRem H (fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0)
          (fromBlocks ((1 / 2 : ℂ) • !![1, I; I, -1]) 0 0 0) n h := by
    intro n _ t
    set Rx : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ :=
      fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0
    set Ry : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ :=
      fromBlocks ((1 / 2 : ℂ) • !![1, I; I, -1]) 0 0 0
    have e : ∀ h : ℤ, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • farRem H Rx Ry n h =
        (if h = (H : ℤ) then (if n = 0 then Complex.exp (I * ((H : ℤ) : ℂ) * ω * t) • Rx else 0)
          else 0) + (if h = -(H : ℤ) then
            (if n = 0 then Complex.exp (I * ((-(H : ℤ) : ℤ) : ℂ) * ω * t) • Ry else 0) else 0) := by
      intro h
      unfold farRem
      by_cases hn : n = 0
      · by_cases e1 : h = (H : ℤ)
        · subst e1; simp [hn, hH0]
        · by_cases e2 : h = -(H : ℤ)
          · subst e2; simp [hn, hH0.symm]
          · simp [hn, e1, e2]
      · simp [hn]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hHm : ((H : ℤ) ∈ hR L) ↔ H ≤ L := by simp only [hR, Finset.mem_Icc]; omega
    have hHm' : (-(H : ℤ) ∈ hR L) ↔ H ≤ L := by simp only [hR, Finset.mem_Icc]; omega
    by_cases hn : n = 0
    · subst hn
      by_cases hHL : H ≤ L
      · simp only [hHm.2 hHL, hHm'.2 hHL, ite_true, witnessRem, true_and, hHL]
        set θ : ℝ := H * ω * t with hθ
        have e1 : Complex.exp (I * ((H : ℤ) : ℂ) * ω * t) =
            (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
          rw [show I * ((H : ℤ) : ℂ) * ω * t = (θ : ℂ) * I by rw [hθ]; push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have e2 : Complex.exp (I * ((-(H : ℤ) : ℤ) : ℂ) * ω * t) =
            (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
          rw [show I * ((-(H : ℤ) : ℤ) : ℂ) * ω * t = (-θ : ℝ) * I by rw [hθ]; push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
            Real.sin_neg]
          push_cast; ring
        rw [e1, e2]
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · fin_cases i <;> fin_cases j <;> simp [Rx, Ry, fromBlocks] <;> ring_nf <;>
            simp [I_sq]
        all_goals first | exact i.elim0 | exact j.elim0
      · have n1 : (H : ℤ) ∉ hR L := fun h => hHL (hHm.1 h)
        have n2 : -(H : ℤ) ∉ hR L := fun h => hHL (hHm'.1 h)
        simp [n1, n2, witnessRem, hHL]
    · simp [hn, witnessRem]
  have hK : ∀ i < 3, harmG (witnessG ω H L) i = 0 := by
    intro i hi
    interval_cases i <;> assumption
  have ha : ((witnessG ω H L).aG 1).re ≠ 0 := by rw [ha1]; norm_num
  obtain ⟨k0, k3⟩ := CoupledAllOrders.coupled_kappa hω (Matrix.one_mul 1) (Matrix.one_mul 1) 0 hA0
    _ _ hρ hL hRc hRh (by norm_num) le_rfl ha hK
  refine ⟨k0, ?_, fun hHL => ?_⟩
  swap
  · have hpos : 0 < harmG (witnessG ω H L) 3 := by
      rw [h3]; simp only [hHL, ite_true]
      have : (4 : ℝ) ≤ H := by exact_mod_cast hH
      apply div_pos (by norm_num); apply mul_pos (by linarith) hω
    have hs : (physLeft (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) ⬝ᵥ
        ((fromBlocks !![-3, -4; 4, -3] 0 0 0 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ).map
          (algebraMap ℝ ℂ) *ᵥ physRight (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ))) =
          -3 + 4 * I := by
      simp [physLeft, physRight, TwoToOne.left, TwoToOne.right, dotProduct, Matrix.mulVec,
        vecMul, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
      ring_nf; simp [I_sq]; ring
    have hg : physLeft (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) ⬝ᵥ
        ((fromBlocks ((5 : ℂ) • !![1, -I; -I, -1]) 0 0 0 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℂ)
          *ᵥ star (physRight (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ))) / 2 = 5 := by
      simp [physLeft, physRight, TwoToOne.left, TwoToOne.right, dotProduct, Matrix.mulVec,
        vecMul, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
      ring_nf; simp [I_sq]; ring
    have hRb : ∀ n t, ‖witnessRem ω H L n t‖ ≤
        (∑ h ∈ hR L, ‖farRem (X := Fin 2 ⊕ Fin 0) H
          (fromBlocks ((1 / 2 : ℂ) • !![1, -I; -I, -1]) 0 0 0)
          (fromBlocks ((1 / 2 : ℂ) • !![1, I; I, -1]) 0 0 0) 0 h‖) * 1 ^ n := by
      intro n t
      rw [one_pow, mul_one]
      by_cases hn : n = 0
      · subst hn
        exact CoupledThirdOrder.norm_le_of_trig (hRh 0 (by norm_num)) t
      · simp only [witnessRem, hn, false_and, ite_false, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hv := CoupledAllOrders.physical_coupled_all_orders hω (Matrix.one_mul 1)
      (Matrix.one_mul 1) 0 hA0 _ _ hρ hL hRc zero_le_one hRb hRh (by rw [hs]; norm_num)
      (by rw [hs, hg, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply]; simp; norm_num) (by norm_num) le_rfl
      (by change ((witnessG ω H L).aG 1).re < 0; rw [ha1]; norm_num) hK
    exact hv.1 hpos
  rw [k3]
  change 2 * Real.pi / ω * harmG (witnessG ω H L) 3 / (2 * ((witnessG ω H L).aG 1).re) = _
  rw [h3, ha1]
  have hT : (4 : ℝ) ≤ H := by exact_mod_cast hH
  split_ifs
  · simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    norm_num
    field_simp
    ring
  · simp

end Kappa

end powerlib.ParametricResonance.CoupledKappaTruncation
