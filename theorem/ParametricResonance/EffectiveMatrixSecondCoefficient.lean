import theorem.ParametricResonance.EffectiveMatrixIdentification
import theorem.ParametricResonance.ModalThirdOrder

/-! # Block cores: the second-order coefficient `W₂` of the critical rows in closed form

`theorem/ParametricResonance/EffectiveMatrixIdentification.lean` conjugates the critical block of a
block core through the critical rows `I + εW₁ + ε²W₂ + O(ε³)` of the subbundle basis `X(ε, 0)`,
with `W₁ = subW₁ D` in closed form (`EffectiveMatrixIdentification.subW₁_eq`) and
`W₂ = subW₂ D = realify2 (∑ₘ c₂(m)_p, ∑ₘ c₂(m)_q)` left as a sum over the harmonic recursion
`HData.c2`. This file gives `W₂` in closed form through the stable resolvents
`R(m) = (jmν − A_s)⁻¹` (`HData.res`), for real harmonic data (`conj C_ij = C_{σi σj}`,
`conj (A₊)_ij = (A₋)_{σi σj}`, `σ = ModalThirdOrder.swapS`):

* `W₂ = realify2 (p₂, q₂)` (`subW₂_resolvent_form`), with `p₂ = resW2p ν R C P M`,
  `q₂ = resW2q ν R C P M` (`P = A₊`, `M = A₋`, `(jν)⁻¹ = ci ν`). These are polynomials in the
  critical entries of `C`, `P`, `M`, `(jν)⁻¹` and the paths `u R(m) w` (`ModalThirdOrder.path1`)
  between the couplings `rowS X a = X_{a,·}`, `colS X a = X_{·,a}`, at `m = −1, 1, 3`; e.g. the
  path part of `p₂` is
  `(P_p· R(1) C_·p + C_p· R(3) P_·p − C_p· R(−1) M_·p − M_p· R(1) C_·p)/(2jν) +
  (P_p· R(3) P_·p − M_p· R(−1) M_·p)/(4jν)`.
* The harmonics that enter are `c₂(m)`, `m = −3, −1, 1, 3, 5` (`HData.c2_eq_zero`);
  `c₂(−1)_q = c₂(1)_p = 0`. Their resolvent forms are `ModalThirdOrder.c2_m3`, `c2_m1`, `c2_p1`,
  `c2_p3`, `c2_p5`, from the first-order harmonics `c₁(−1)`, `c₁(1)`, `c₁(3)`
  (`ModalThirdOrder.c1_m1`, `c1_p1`, `c1_p3`) through `lin c₁`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite), every real `A_s`, every `ν`
  (with Lean's matrix inverse in `R(m)`; for the cores of
  `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` with `ρ(e^{TA_s}) < 1`, `ω > 0`
  the matrices `jmν − A_s`, `m` odd, are invertible). For diagonalizable `A_s` every path is a
  modal sum (`ModalThirdOrder.path1_modalRes`).
* Not covered: `W₃`, which does not enter the third-order invariants
  (`EffectiveMatrixIdentification.basis_invariants`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/EffectiveMatrixIdentification.lean` (Scope:
"`W₂` is given by the harmonic recursion, not in closed form"); `HData.c2`, `HData.c2_eq_zero`
(`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`); `ModalThirdOrder.c2_m3`,
`ModalThirdOrder.c2_m1`, `ModalThirdOrder.c2_p1`, `ModalThirdOrder.c2_p3`,
`ModalThirdOrder.c2_p5` (`theorem/ParametricResonance/ModalThirdOrder.lean`); harmonic balance for
linear periodic systems (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*).

Results.
* `resW2p`, `resW2q` — the critical components of `W₂` in resolvent form.
* `subW₂_resolvent_form` — `W₂ = realify2 (resW2p …, resW2q …)`.

Corrections.
* None.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.EffectiveMatrixSecondCoefficient

open Matrix Complex
open BlockThirdOrderClosedForm (HData realify2 hr ci)
open ModalThirdOrder (ip iq swapS rowS colS path1)
open EffectiveMatrixIdentification (subW₂)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The `p` component of `W₂` in resolvent form: `∑ₘ c₂(m)_p`, `m = −3, −1, 3, 5`. -/
def resW2p (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (path1 R 1 (rowS P 0) (colS C 0) + path1 R 3 (rowS C 0) (colS P 0) -
      path1 R (-1) (rowS C 0) (colS M 0) - path1 R 1 (rowS M 0) (colS C 0)) * ci ν / 2 +
    (path1 R 3 (rowS P 0) (colS P 0) - path1 R (-1) (rowS M 0) (colS M 0)) * ci ν / 4 +
    ci ν ^ 2 * ((M ip ip ^ 2 + P ip ip ^ 2) / 8 +
      (P ip iq * P iq ip - M ip iq * M iq ip) / 16 +
      (C iq ip * P ip iq - C ip iq * M iq ip - C iq ip * M ip iq) / 4 +
      C ip iq * P iq ip / 8)

/-- The `q` component of `W₂` in resolvent form: `∑ₘ c₂(m)_q`, `m = −3, 1, 3, 5`. -/
def resW2q (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (path1 R (-1) (rowS P 1) (colS M 0) + path1 R 1 (rowS C 1) (colS C 0) +
      path1 R 3 (rowS M 1) (colS P 0) - path1 R (-1) (rowS M 1) (colS M 0)) * ci ν / 2 +
    (path1 R 1 (rowS P 1) (colS C 0) + path1 R 3 (rowS C 1) (colS P 0)) * ci ν / 4 +
    path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 +
    ci ν ^ 2 * ((M ip ip * M iq ip - M iq ip * M iq iq + C iq ip * C iq iq -
        C ip ip * C iq ip - M ip ip * P iq ip - M iq ip * P iq iq + M iq ip * P ip ip) / 4 +
      (M iq iq * P iq ip + C iq ip * P ip ip + C iq ip * P iq iq) / 8 +
      (C iq iq * P iq ip - C ip ip * P iq ip) / 16 +
      P iq ip * P ip ip / 12 + P iq iq * P iq ip / 24)

/-- **The second-order coefficient `W₂` of the critical rows in closed form.** For harmonic data
`D` from a real system (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`),
`W₂ = subW₂ D = realify2 (resW2p, resW2q)` of `(ν, R, C, A₊, A₋)`, `R(m) = (jmν − A_s)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem subW₂_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    subW₂ D = realify2 (resW2p D.ν D.res D.C D.Ap D.Am) (resW2q D.ν D.res D.C D.Ap D.Am) := by
  have hsum : ∀ i : Fin 2, ∑ m ∈ hr, D.c2 m (Sum.inl i) =
      D.c2 (-3) (Sum.inl i) + D.c2 (-1) (Sum.inl i) + D.c2 1 (Sum.inl i) +
        D.c2 3 (Sum.inl i) + D.c2 5 (Sum.inl i) := by
    intro i
    rw [← Finset.sum_subset (s₁ := ({-3, -1, 1, 3, 5} : Finset ℤ)) (by decide)]
    · simp; ring
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [HData.c2_eq_zero D ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩]; rfl
  rw [subW₂, hsum, hsum, ModalThirdOrder.c2_m3 D hP, ModalThirdOrder.c2_m1 D hC,
    ModalThirdOrder.c2_p1 D hP, ModalThirdOrder.c2_p3 D, ModalThirdOrder.c2_p5 D,
    ModalThirdOrder.resC2m3, ModalThirdOrder.resC2m1, ModalThirdOrder.resC2p1,
    ModalThirdOrder.resC2p3]
  congr 1
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, resW2p]
    ring
  · simp only [Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero, resW2q]
    ring

end powerlib.ParametricResonance.EffectiveMatrixSecondCoefficient
