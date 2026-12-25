import theorem.ParametricResonance.GradedHarmonic
import theorem.ParametricResonance.BlockFourthOrderClosedForm

/-! # Block cores at every order: the harmonic recursion

`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` and
`theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` build, for a block core
`BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε`, an approximate critical Floquet subbundle from harmonics
to third and fourth order. At every order `N` it is the graded subbundle of
`theorem/ParametricResonance/GradedHarmonic.lean` for the harmonic data `D` read as graded data
with one grade (`ofHData D`: grade 0 `C + A₊ e^{jωt} + A₋ e^{−jωt}`, `L = 1`), so that the critical
exponent is decided by the harmonic recursion at every order
(`theorem/ParametricResonance/AllOrdersIdentification.lean`, through
`GradedHarmonic.GData.subXG_monodromy` and `modM_ofHData`).

* Harmonic data as graded data (`grade0`, `ofHData`): a grade 0 with the coefficients `grade0 D`
  acts as `D.lin` and is `D.modC` in time (`linG_grade0`, `modK_grade0`), so the system matrix of
  `ofHData D` with `N + 1` grades is `Λ + ε modC` (`modM_ofHData`).
* The recursion at every order (`cS`, `aS`, `bS` the graded `cG`, `aG`, `bG` of `ofHData D`;
  `rhsS`): `c₀ = e_p` at `m = 1`, `a_{n+1} = (lin c_n)(1)_p`, `b_{n+1} = (lin c_n)(−1)_q`
  (`a₀ = b₀ = 0`; `aS_succ`, `bS_succ`) and `c_{n+1}(m) = solve m (lin c_n (m) −
  ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m)))` (`cS_succ`, `rhsS_ofHData`); `c_n` has
  odd harmonics `|m| ≤ 2n + 1` (`cS_eq_zero`); the first orders (`c₁ … c₄`, `a₁ … a₄`,
  `b₁ … b₄`) are those of the third- and fourth-order files (`cS_low`). The stable block enters
  only through the resolvents `(jmν − A_s)⁻¹`, odd `m`.

Scope.
* Generic: harmonic data `HData Y` (`Y` finite) and the block cores of
  `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` (`fullN 0 0 ω A_s A₁ B 0 ε`,
  `coreData`); every order `N`. The subbundle of order `N`, its residual and its one-period map
  are those of `GradedHarmonic` (`GData.subXG_monodromy` with the `N + 1` grades of
  `modM_ofHData`, `GData.subXG_zero`, `GData.subGG_eq`).
* The construction is asymptotic at each order; the convergence of the harmonic series is not
  claimed (and not needed: the frame family is analytic, `BlockAllOrders.frame_family`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` (the
harmonic recursion at fifth and higher order), the wave-11 question of this library; the reduction
of a linear periodic system to an invariant (Floquet) subbundle by a near-identity harmonic
transformation (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*; Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5); `GradedHarmonic.GData.cG_succ`,
`GradedHarmonic.GData.cG_eq_zero`, `BlockThirdOrderClosedForm.fullB_modal`.

Results.
* `grade0`, `ofHData`, `linG_grade0`, `modK_grade0`, `driveL_ofHData`, `modM_ofHData` — harmonic
  data as graded data.
* `cS`, `aS`, `bS`, `rhsS`, `cS_zero`, `aS_zero`, `bS_zero`, `aS_succ`, `bS_succ`,
  `rhsS_ofHData`, `cS_succ`, `cS_eq_zero`, `cS_low` — the recursion at every order.

Corrections.
None: an extension (every order of the harmonic recursion of `BlockThirdOrderClosedForm`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAllOrdersHarmonic

open Matrix Complex Finset
open BlockThirdOrderClosedForm
open GradedHarmonic

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Harmonic data as graded data -/

/-- The grade-0 coefficients of harmonic data: `C` at `h = 0`, `A₊` at `h = 1`, `A₋` at
`h = −1`. -/
def grade0 (D : HData Y) (h : ℤ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  (if h = 0 then D.C else 0) + (if h = 1 then D.Ap else 0) + (if h = -1 then D.Am else 0)

/-- **Harmonic data as graded data**: the single grade `0` with the coefficients `grade0 D`
(`L = 1`); `ν`, `A_s` (hence `solve`, `Λ`, `eh`) are those of `D`. -/
def ofHData (D : HData Y) : GData Y :=
  ⟨D.ν, D.As, 1, fun g h => if g = 0 then grade0 D h else 0⟩

omit [DecidableEq Y] in
/-- **A grade `0` with the coefficients `grade0 D` acts as `D.lin`.** -/
@[tmio T, powerlib_foundation] theorem linG_grade0 {G : GData Y} {D : HData Y} (hL : 1 ≤ G.L)
    (hK : ∀ h, G.K 0 h = grade0 D h) (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    G.linG 0 c m = D.lin c m := by
  have h0 : (0 : ℤ) ∈ hR G.L := by simp [hR]
  have h1 : (1 : ℤ) ∈ hR G.L := by simp [hR]; omega
  have h2 : (-1 : ℤ) ∈ hR G.L := by simp [hR]; omega
  have ite_mv : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) v,
      (if p then M else 0) *ᵥ v = if p then M *ᵥ v else 0 := by
    intro p _ M v; split_ifs <;> simp
  simp only [GData.linG, hK, grade0, Matrix.add_mulVec, ite_mv, Finset.sum_add_distrib,
    Finset.sum_ite_eq', h0, h1, h2, ite_true, HData.lin]
  congr 3; ring

omit [Fintype Y] [DecidableEq Y] in
/-- **A grade `0` with the coefficients `grade0 D` is `D.modC` in time.** -/
@[tmio T, powerlib_foundation] theorem modK_grade0 {G : GData Y} {D : HData Y} (hν : G.ν = D.ν)
    (hL : 1 ≤ G.L) (hK : ∀ h, G.K 0 h = grade0 D h) (t : ℝ) : G.modK 0 t = D.modC t := by
  have h0 : (0 : ℤ) ∈ hR G.L := by simp [hR]
  have h1 : (1 : ℤ) ∈ hR G.L := by simp [hR]; omega
  have h2 : (-1 : ℤ) ∈ hR G.L := by simp [hR]; omega
  have b : ∀ m : ℤ, G.base.eh m t = D.eh m t := fun m => by simp [HData.eh, GData.base, hν]
  simp only [GData.modK, hK, grade0, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', h0, h1, h2, ite_true, HData.modC, b]
  simp [HData.eh]

variable (D : HData Y)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem linG_ofHData_succ (g : ℕ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) : (ofHData D).linG (g + 1) c = 0 := by
  funext m; simp [GData.linG, ofHData]

omit [DecidableEq Y] in
/-- The forcing of order `n` of `ofHData D` is `D.lin c_n`. -/
@[tmio T, powerlib_foundation] theorem driveL_ofHData (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ)
    (m : ℤ) : driveL (ofHData D).linG c n m = D.lin (c n) m := by
  rw [driveL, Finset.sum_range_succ', Finset.sum_eq_zero fun g _ => by
    rw [linG_ofHData_succ, Pi.zero_apply], zero_add, Nat.sub_zero,
    linG_grade0 le_rfl fun _ => rfl]

omit [Fintype Y] [DecidableEq Y] in
/-- **The system matrix of `ofHData D` with `N + 1` grades is `Λ + ε modC(t)`.** -/
@[tmio T, powerlib_foundation] theorem modM_ofHData (N : ℕ) (ε t : ℝ) :
    (ofHData D).modM (N + 1) ε t = D.Λ + (ε : ℂ) • D.modC t := by
  have hk : ∀ g, (ofHData D).modK (g + 1) t = 0 := fun g => by simp [GData.modK, ofHData]
  rw [GData.modM, Finset.sum_range_succ', Finset.sum_eq_zero fun g _ => by rw [hk, smul_zero],
    zero_add, zero_add, pow_one, modK_grade0 rfl le_rfl fun _ => rfl]
  rfl

/-! ## The harmonic recursion at every order -/

/-- **The harmonic coefficients at every order**: those of `ofHData D`, `c₀ = e^{jνt} e_p`
(`c0`) and `c_{n+1}(m) = solve m (rhs_n(m))` (`cS_succ`). -/
def cS : ℕ → ℤ → Fin 2 ⊕ Y → ℂ := (ofHData D).cG

/-- The shift coefficients `a_n` at every order (`a₀ = 0`, `a_{n+1} = (lin c_n)(1)_p`). -/
def aS (j : ℕ) : ℂ := (ofHData D).aG j

/-- The pump coefficients `b_n` at every order (`b₀ = 0`, `b_{n+1} = (lin c_n)(−1)_q`). -/
def bS (j : ℕ) : ℂ := (ofHData D).bG j

/-- The right-hand side at order `n + 1`:
`lin c_n (m) − ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m))`. -/
def rhsS (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.lin (cS D n) m - ∑ j ∈ range (n + 2),
    (aS D j • cS D (n + 1 - j) m + bS D j • cj (cS D (n + 1 - j) (-m)))

@[tmio T, powerlib_foundation] theorem cS_zero : cS D 0 = c0 := GData.cG_zero _

@[tmio T, powerlib_foundation] theorem aS_zero : aS D 0 = 0 := rfl

@[tmio T, powerlib_foundation] theorem bS_zero : bS D 0 = 0 := rfl

@[tmio T, powerlib_foundation] theorem aS_succ (n : ℕ) :
    aS D (n + 1) = D.lin (cS D n) 1 (Sum.inl 0) :=
  driveL_ofHData D _ n 1 ▸ rfl

@[tmio T, powerlib_foundation] theorem bS_succ (n : ℕ) :
    bS D (n + 1) = D.lin (cS D n) (-1) (Sum.inl 1) :=
  driveL_ofHData D _ n (-1) ▸ rfl

/-- The right-hand side of `ofHData D` is `rhsS`. -/
@[tmio T, powerlib_foundation] theorem rhsS_ofHData (n : ℕ) (m : ℤ) :
    (ofHData D).rhsG n m = rhsS D n m := by
  rw [GData.rhsG, rhsL, driveL_ofHData]; rfl

@[tmio T, powerlib_foundation] theorem cS_succ (n : ℕ) (m : ℤ) :
    cS D (n + 1) m = D.solve m (rhsS D n m) := by
  rw [← rhsS_ofHData]; exact GData.cG_succ _ n m

/-- **Supports**: `c_n` has odd harmonics `|m| ≤ 2n + 1` only. -/
@[tmio T, powerlib_foundation] theorem cS_eq_zero (n : ℕ) (m : ℤ)
    (h : ¬Odd m ∨ 2 * (n : ℤ) + 1 < |m|) : cS D n m = 0 :=
  (ofHData D).cG_eq_zero n m (by simpa [ofHData] using h)

/-! ### The first orders are those of the third- and fourth-order files -/

section Low

/-- **The recursion at every order extends the first four orders**: `c₁, c₂, c₃` are
`HData.c1`, `HData.c2`, `HData.c3`, `a_k`, `b_k` (`k ≤ 4`) are `HData.a1` … `HData.b3`,
`BlockFourthOrderClosedForm.a4`, `b4`, and `c₄` is `BlockFourthOrderClosedForm.c4`. -/
@[tmio T, powerlib_foundation] theorem cS_low :
    cS D 1 = D.c1 ∧ cS D 2 = D.c2 ∧ cS D 3 = D.c3 ∧
      aS D 1 = D.a1 ∧ aS D 2 = D.a2 ∧ aS D 3 = D.a3 ∧ aS D 4 = BlockFourthOrderClosedForm.a4 D ∧
      bS D 1 = D.b1 ∧ bS D 2 = D.b2 ∧ bS D 3 = D.b3 ∧ bS D 4 = BlockFourthOrderClosedForm.b4 D ∧
      cS D 4 = BlockFourthOrderClosedForm.c4 D := by
  have e0 := cS_zero D
  have hza := aS_zero D
  have hzb := bS_zero D
  have ha1 : aS D 1 = D.a1 := by rw [aS_succ, e0]; rfl
  have hb1 : bS D 1 = D.b1 := by rw [bS_succ, e0]; rfl
  have e1 : cS D 1 = D.c1 := by
    funext m
    rw [cS_succ, rhsS, HData.c1, HData.rhs1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, e0, hza, hzb,
      zero_smul, Nat.sub_self, Nat.sub_zero]
    congr 1
    abel
  have ha2 : aS D 2 = D.a2 := by rw [aS_succ, e1]; rfl
  have hb2 : bS D 2 = D.b2 := by rw [bS_succ, e1]; rfl
  have e2 : cS D 2 = D.c2 := by
    funext m
    rw [cS_succ, rhsS, HData.c2, HData.rhs2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, ha2, hb2, e0, e1,
      hza, hzb, zero_smul, Nat.reduceSub, Nat.reduceAdd]
    congr 1
    abel
  have ha3 : aS D 3 = D.a3 := by rw [aS_succ, e2]; rfl
  have hb3 : bS D 3 = D.b3 := by rw [bS_succ, e2]; rfl
  have e3 : cS D 3 = D.c3 := by
    funext m
    rw [cS_succ, rhsS, HData.c3, HData.rhs3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, ha2, hb2, ha3,
      hb3, e0, e1, e2, hza, hzb, zero_smul, Nat.reduceSub, Nat.reduceAdd]
    congr 1
    abel
  have ha4 : aS D 4 = BlockFourthOrderClosedForm.a4 D := by rw [aS_succ, e3]; rfl
  have hb4 : bS D 4 = BlockFourthOrderClosedForm.b4 D := by rw [bS_succ, e3]; rfl
  have e4 : cS D 4 = BlockFourthOrderClosedForm.c4 D := by
    funext m
    rw [cS_succ, rhsS, BlockFourthOrderClosedForm.c4, BlockFourthOrderClosedForm.rhs4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, ha2, hb2, ha3,
      hb3, ha4, hb4, e0, e1, e2, e3, hza, hzb, zero_smul, Nat.reduceSub, Nat.reduceAdd]
    congr 1
    abel
  exact ⟨e1, e2, e3, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, e4⟩

end Low

end powerlib.ParametricResonance.BlockAllOrdersHarmonic
