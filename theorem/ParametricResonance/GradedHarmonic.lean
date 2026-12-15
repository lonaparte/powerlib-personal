import theorem.ParametricResonance.BlockAllOrdersHarmonic

/-! # Graded harmonic data: the harmonic recursion when every order of `ε` is modulated

`theorem/ParametricResonance/BlockAllOrdersHarmonic.lean` builds the approximate critical Floquet
subbundle of a block core whose modulation is first order in `ε`
(`Λ + ε(C + A₊ e^{jωt} + A₋ e^{−jωt})`). A variational matrix along a forced orbit carries
modulated terms at every order, `Λ + ∑_g ε^{g+1} M_g(t)`, and its first-order data may couple the
stable block to the critical pair. This file builds the subbundle for such graded data, with
every grade a trigonometric polynomial `M_g(t) = ∑_{|h| ≤ L} e^{j2hνt} K_{g,h}` in complex modal
coordinates.

* The graded recursion (`GData`, `GData.linG`, `GData.drive`, `GData.cG`, `GData.aG`,
  `GData.bG`, `GData.rhsG`): `c₀ = e_p` at `m = 1`, the forcing of order `n`
  `d_n(m) = ∑_{g ≤ n} ∑_{|h| ≤ L} K_{g,h} c_{n−g}(m − 2h)`, `a_{n+1} = d_n(1)_p`,
  `b_{n+1} = d_n(−1)_q` and
  `c_{n+1}(m) = solve m (d_n(m) − ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m)))`
  (`cG_succ`); `(jmν − Λ) c_{n+1}(m) = rhs_n(m)` (`coeffG`); `c_n` has odd harmonics
  `|m| ≤ 2Ln + 1` (`cG_eq_zero`). `solve`, the resolvents `(jmν − A_s)⁻¹` and `Λ` are those of
  `BlockThirdOrderClosedForm.HData` (`GData.base`).
* Harmonic sums and the equations of each order (`modK`, `evR_linG`, `ode_G`, `ode_G_zero`).

Scope.
* Generic: graded harmonic data on `Fin 2 ⊕ Y` (`Y` finite), finitely many harmonics `|h| ≤ L`
  per grade, every order `n`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/TwoStateThirdOrder.lean` (first-order
data coupling the stable block to the pair), the wave-14 question of this library; the
reduction of a linear periodic system to an invariant (Floquet) subbundle by a near-identity
harmonic transformation (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*; Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5);
`BlockThirdOrderClosedForm.HData.solve_spec`, `BlockAllOrdersHarmonic.evR`,
`BlockAllOrdersHarmonic.sum_hR_shift`, `BlockAllOrdersHarmonic.hasDerivAt_evR_of_coeff`.

Results.
* `GData`, `GData.base`, `GData.linG`, `GData.drive`, `GData.aD`, `GData.bD`, `GData.rhsD`,
  `GData.cG`, `GData.aG`, `GData.bG`, `GData.rhsG`, `GData.drive_congr`, `GData.rhsD_congr`,
  `GData.cG_zero`, `GData.cG_succ`, `GData.cG_eq_zero`, `GData.coeffG`, `GData.coeffG_zero` —
  the graded recursion.
* `GData.modK`, `GData.evR_linG`, `GData.ode_G`, `GData.ode_G_zero` — harmonic sums and the
  equations of each order.

Corrections.
None: an extension (graded modulation of the harmonic recursion of `BlockAllOrdersHarmonic`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.GradedHarmonic

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic

/-- **Graded harmonic data**: half the pump frequency `ν`, the stable block `A_s`, a harmonic
bound `L` and the coefficients `K g h` of `ε^{g+1} e^{j2hνt}` (`|h| ≤ L`) of the modulation in
complex modal coordinates. -/
structure GData (Y : Type*) where
  /-- Half the pump frequency. -/
  ν : ℝ
  /-- The stable block. -/
  As : Matrix Y Y ℝ
  /-- The harmonic bound of every grade. -/
  L : ℕ
  /-- The coefficient of `ε^{g+1} e^{j2hνt}` in modal coordinates. -/
  K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

namespace GData

variable (G : GData Y)

/-- The harmonic data of the unmodulated part (`ν`, `A_s`): its `solve`, `res`, `Λ`, `eh` are
those of the graded recursion. -/
def base : HData Y := ⟨G.ν, G.As, 0, 0, 0⟩

/-- The action of grade `g` on harmonic coefficients: `∑_{|h| ≤ L} K_{g,h} c(m − 2h)`. -/
def linG (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑ h ∈ hR G.L, G.K g h *ᵥ c (m - 2 * h)

/-- The forcing of order `n`: `∑_{g ≤ n} (lin_g c_{n−g})(m)`. -/
def drive (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑ g ∈ range (n + 1), G.linG g (c (n - g)) m

/-- The shift coefficients of a coefficient sequence (`a₀ = 0`, `a_{j+1} = d_j(1)_p`). -/
def aD (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => G.drive c j 1 (Sum.inl 0)

/-- The pump coefficients of a coefficient sequence (`b₀ = 0`, `b_{j+1} = d_j(−1)_q`). -/
def bD (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => G.drive c j (-1) (Sum.inl 1)

/-- The right-hand side of order `n + 1` of a coefficient sequence. -/
def rhsD (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  G.drive c n m - ∑ j ∈ range (n + 2),
    (G.aD c j • c (n + 1 - j) m + G.bD c j • cj (c (n + 1 - j) (-m)))

/-- **The graded harmonic coefficients**: `c₀ = c0`, `c_{n+1}(m) = solve m (rhs_n(m))`. -/
def cG : ℕ → ℤ → Fin 2 ⊕ Y → ℂ
  | 0 => c0
  | n + 1 => fun m => G.base.solve m
      (G.rhsD (fun i => if _hi : i ≤ n then cG i else 0) n m)
termination_by n => n
decreasing_by omega

/-- The shift coefficients `a_n` of the graded recursion. -/
def aG (j : ℕ) : ℂ := G.aD G.cG j

/-- The pump coefficients `b_n` of the graded recursion. -/
def bG (j : ℕ) : ℂ := G.bD G.cG j

/-- The right-hand side of order `n + 1` of the graded recursion. -/
def rhsG (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ := G.rhsD G.cG n m

variable {G}

omit [DecidableEq Y] in
/-- The forcing of order `n` depends only on the coefficients of order `≤ n`. -/
@[tmio T, powerlib_foundation] theorem drive_congr {c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : G.drive c n = G.drive c' n := by
  funext m
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h (n - g) (Nat.sub_le n g)]

omit [DecidableEq Y] in
/-- The right-hand side of order `n + 1` depends only on the coefficients of order `≤ n`. -/
@[tmio T, powerlib_foundation] theorem rhsD_congr {c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : G.rhsD c n = G.rhsD c' n := by
  funext m
  rw [rhsD, rhsD, drive_congr h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rcases j with _ | j
  · simp [aD, bD]
  · have hd : ∀ m', G.drive c j m' = G.drive c' j m' := fun m' => by
      rw [drive_congr fun i hi => h i (by omega)]
    simp only [aD, bD, hd, h (n + 1 - (j + 1)) (by omega)]

variable (G)

@[tmio T, powerlib_foundation] theorem cG_zero : G.cG 0 = c0 := by
  rw [cG]

@[tmio T, powerlib_foundation] theorem cG_succ (n : ℕ) (m : ℤ) :
    G.cG (n + 1) m = G.base.solve m (G.rhsG n m) := by
  rw [cG]
  beta_reduce
  rw [rhsG, rhsD_congr (c' := G.cG) fun i hi => by simp [hi]]

@[tmio T, powerlib_foundation] private theorem odd_of_sub_two_mul {m h : ℤ}
    (ho : Odd (m - 2 * h)) : Odd m := by
  have := ho.add_even (even_two_mul h); simpa using this

/-- **Supports**: `c_n` has odd harmonics `|m| ≤ 2Ln + 1` only. -/
@[tmio T, powerlib_foundation] theorem cG_eq_zero (n : ℕ) (m : ℤ)
    (h : ¬Odd m ∨ 2 * (G.L : ℤ) * n + 1 < |m|) : G.cG n m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | n
    · rw [cG_zero]
      have : m ≠ 1 := by
        rintro rfl
        rcases h with h | h
        · exact h (by decide)
        · simp at h
      simp [c0, this]
    · rw [cG_succ]
      have hL : (0 : ℤ) ≤ G.L := Int.natCast_nonneg _
      have hlow : ∀ k ≤ n, ∀ m' : ℤ, (¬Odd m' ∨ 2 * (G.L : ℤ) * n + 1 < |m'|) →
          G.cG k m' = 0 := by
        intro k hk m' hm'
        refine ih k (by omega) m' ?_
        rcases hm' with h' | h'
        · exact Or.inl h'
        · right
          have : (k : ℤ) ≤ n := by exact_mod_cast hk
          nlinarith
      have hm1 : ¬Odd m ∨ 2 * (G.L : ℤ) * n + 1 < |m| := by
        rcases h with h | h
        · exact Or.inl h
        · right; push_cast at h; nlinarith
      have e1 : G.drive G.cG n m = 0 := by
        refine Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        rw [hlow (n - g) (Nat.sub_le n g) (m - 2 * k) ?_, Matrix.mulVec_zero]
        rcases h with h | h
        · exact Or.inl fun ho => h (odd_of_sub_two_mul ho)
        · right
          push_cast at h
          have e : 2 * (G.L : ℤ) * ((n : ℤ) + 1) = 2 * G.L * n + 2 * G.L := by ring
          rw [e] at h
          have := abs_cases m; have := abs_cases (m - 2 * k); omega
      have e2 : ∀ j ∈ range (n + 2), G.aD G.cG j • G.cG (n + 1 - j) m +
          G.bD G.cG j • cj (G.cG (n + 1 - j) (-m)) = 0 := by
        intro j hj
        rcases j with _ | j
        · simp [aD, bD]
        · have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
          rw [hlow (n + 1 - (j + 1)) (by omega) m hm1, hlow (n + 1 - (j + 1)) (by omega) (-m)
            (by
              rcases hm1 with h' | h'
              · left; intro ho; exact h' (by simpa using ho.neg)
              · right; rw [abs_neg]; exact h'), cj_zero, smul_zero, smul_zero, add_zero]
      rw [rhsG, rhsD, e1, Finset.sum_eq_zero e2, sub_zero, HData.solve_zero]

@[tmio T, powerlib_foundation] private theorem cG_one_p (n : ℕ) :
    G.cG (n + 1) 1 (Sum.inl 0) = 0 := by
  rw [cG_succ]; simp [HData.solve]

@[tmio T, powerlib_foundation] private theorem cG_neg_one_q (n : ℕ) :
    G.cG (n + 1) (-1) (Sum.inl 1) = 0 := by
  rw [cG_succ]; simp [HData.solve]

/-- Solvability at `m = 1`: the `p`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsG_p (n : ℕ) :
    G.rhsG n 1 (Sum.inl 0) = 0 := by
  rw [rhsG, rhsD, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · simp [cG_zero, c0, cj, aD]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (0 : Fin 2) = 1 := rfl
    simp [hk, cG_one_p, cj, hr, cG_neg_one_q]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Solvability at `m = −1`: the `q`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsG_q (n : ℕ) :
    G.rhsG n (-1) (Sum.inl 1) = 0 := by
  rw [rhsG, rhsD, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [cG_zero, c0, cj, bD, hr]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [hk, cG_neg_one_q, cj, hr, cG_one_p]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

@[tmio T, powerlib_foundation] private theorem rhsG_even (n : ℕ) {m : ℤ} (hm : ¬Odd m) :
    G.rhsG n m = 0 := by
  have e1 : G.drive G.cG n m = 0 := by
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
    rw [G.cG_eq_zero _ _ (Or.inl fun ho => hm (odd_of_sub_two_mul ho)), Matrix.mulVec_zero]
  have e2 : ∀ j ∈ range (n + 2), G.aD G.cG j • G.cG (n + 1 - j) m +
      G.bD G.cG j • cj (G.cG (n + 1 - j) (-m)) = 0 := by
    intro j _
    rw [G.cG_eq_zero _ m (Or.inl hm), G.cG_eq_zero _ (-m) (Or.inl fun ho => hm (by
      simpa using ho.neg)), cj_zero, smul_zero, smul_zero, add_zero]
  rw [rhsG, rhsD, e1, Finset.sum_eq_zero e2, sub_zero]

variable {G}

/-- **The harmonic equation at every order**: `(jmν − Λ) c_{n+1}(m) = rhs_n(m)`. -/
@[tmio T, powerlib_foundation] theorem coeffG (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) (m : ℤ) :
    (I * (m : ℂ) * (G.ν : ℂ)) • G.cG (n + 1) m - G.base.Λ *ᵥ G.cG (n + 1) m = G.rhsG n m := by
  by_cases hm : Odd m
  · rw [cG_succ]
    exact G.base.solve_spec hν (hres m hm) (fun h => h ▸ rhsG_p G n)
      (fun h => h ▸ rhsG_q G n)
  · rw [G.cG_eq_zero (n + 1) m (Or.inl hm), rhsG_even G n hm, smul_zero, Matrix.mulVec_zero,
      sub_zero]

/-- The order-zero coefficients satisfy `(jmν − Λ) c₀(m) = 0`. -/
@[tmio T, powerlib_foundation] theorem coeffG_zero (m : ℤ) :
    (I * (m : ℂ) * (G.ν : ℂ)) • G.cG 0 m - G.base.Λ *ᵥ G.cG 0 m = 0 := by
  rw [cG_zero]; exact G.base.coeff0 m

/-! ## Harmonic sums and the equations of each order -/

variable (G)

/-- The grade `g` of the modulation in modal coordinates, `∑_{|h| ≤ L} e^{j2hνt} K_{g,h}`. -/
def modK (g : ℕ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  ∑ h ∈ hR G.L, G.base.eh (2 * h) t • G.K g h

omit [DecidableEq Y] in
/-- **Reindexing a grade** over `|m| ≤ R`, for coefficients supported in `|m| ≤ R − 2L`. -/
@[tmio T, powerlib_foundation] theorem evR_linG (R : ℕ) (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (hc : ∀ m, c m ≠ 0 → -(R : ℤ) + 2 * G.L ≤ m ∧ m ≤ R - 2 * G.L) (t : ℝ) :
    evR G.base R (G.linG g c) t = G.modK g t *ᵥ evR G.base R c t := by
  simp only [evR, linG, modK, Finset.smul_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := Finset.mem_Icc.mp hh
  have hs := sum_hR_shift R (fun m => G.base.eh (m + 2 * h) t • (G.K g h *ᵥ c m)) (-(2 * h))
    (fun m hm => by
      have hcm : c m ≠ 0 := fun h0 => hm (by simp [h0])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hR, Finset.mem_Icc]; omega)
  simp only [← sub_eq_add_neg, sub_add_cancel] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, G.base.eh_add, mul_comm]

/-- **The equation of order `n + 1`** of the graded solution
(`Z_k = ∑_{|m| ≤ R} e^{jmνt} c_k(m)`, `2L(n + 1) + 1 ≤ R`):
`Z_{n+1}' = ΛZ_{n+1} + ∑_{g ≤ n} M_g(t)Z_{n−g} − ∑_{j ≤ n+1} (a_j Z_{n+1−j} + b_j Z̄_{n+1−j})`. -/
@[tmio T, powerlib_foundation] theorem ode_G (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) {R : ℕ} (hR : 2 * G.L * (n + 1) + 1 ≤ R)
    (t : ℝ) :
    HasDerivAt (evR G.base R (G.cG (n + 1))) (G.base.Λ *ᵥ evR G.base R (G.cG (n + 1)) t +
      (∑ g ∈ range (n + 1), G.modK g t *ᵥ evR G.base R (G.cG (n - g)) t -
        ∑ j ∈ range (n + 2), (G.aG j • evR G.base R (G.cG (n + 1 - j)) t +
          G.bG j • cj (evR G.base R (G.cG (n + 1 - j)) t)))) t := by
  have h := hasDerivAt_evR_of_coeff G.base R (coeffG hν hres n) t
  have e1 : G.rhsG n = (∑ g ∈ range (n + 1), G.linG g (G.cG (n - g))) -
      ∑ j ∈ range (n + 2), (G.aG j • G.cG (n + 1 - j) +
        G.bG j • fun m => cj (G.cG (n + 1 - j) (-m))) := by
    funext m
    simp [rhsG, rhsD, drive, Finset.sum_apply, aG, bG]
  rw [e1, evR_sub, evR_sum, evR_sum] at h
  convert h using 3
  · refine Finset.sum_congr rfl fun g hg => (evR_linG G R g _ (fun m hm => ?_) t).symm
    have hg' := Finset.mem_range.mp hg
    have hb : 2 * G.L * (n - g) + 1 + 2 * G.L ≤ R := by
      have := Nat.mul_le_mul_left (2 * G.L) (Nat.sub_le n g)
      have e : 2 * G.L * (n + 1) = 2 * G.L * n + 2 * G.L := by ring
      omega
    have hb' : 2 * (G.L : ℤ) * ((n - g : ℕ) : ℤ) + 1 + 2 * G.L ≤ R := by exact_mod_cast hb
    by_contra hc
    exact hm (G.cG_eq_zero (n - g) m (Or.inr (by have := abs_cases m; omega)))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [evR_add, evR_smul, evR_smul, evR_cj]

@[tmio T, powerlib_foundation] theorem ode_G_zero (R : ℕ) (t : ℝ) :
    HasDerivAt (evR G.base R (G.cG 0)) (G.base.Λ *ᵥ evR G.base R (G.cG 0) t) t := by
  have h := hasDerivAt_evR_of_coeff G.base R (r := 0) (fun m => coeffG_zero (G := G) m) t
  have e : evR G.base R 0 t = 0 := by simp [evR]
  rwa [e, add_zero] at h

end GData

end powerlib.ParametricResonance.GradedHarmonic
