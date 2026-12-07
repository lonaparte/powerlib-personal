import theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopfData

/-! # Dynamic Q–V loop behind a dynamic line: the right and left eigenvectors

Part of the closed-form spectral data of the dynamic Q–V loop behind a dynamic line, split from
`VoltageModulationQVNetworkHopf` (the header there gives the derivation and the end-to-end
statements); the definitions are in `VoltageModulationQVNetworkHopfData`.

Scope.
* The six-state Jacobian `njac` at any state `x` and any grid voltage `V`; `X, ω₀, H, τ ≠ 0`,
  `Δ(s) ≠ 0`, `Λ(s) ≠ 0`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2, §5; the dynamic Q–V loop
with a dynamic line is new.

Results.
* `nright_res` — `J r(s) = s r(s) + (P(s)/(ω₀Λ(s))) e_{P_f}` for every `s` (row by row);
  `nright_eig` — at a root of the sextic `P`, `r(s)` is a right eigenvector.
* `nlv_eig`, `nleft_eig` — at a root of `P`, `nlv` and `nleft` are left eigenvectors.

Corrections.
None: an extension.

Family and connection conclusions.
None: static evidence on the dynamic Q–V core with a dynamic line.
-/
noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace DynQV
open Complex Matrix Filter Topology

variable (c : DynQV) (R X ωb : ℝ)

/-- Row `i` of the right residual identity `nright_res`. -/
private def nrightResRow (x : Fin 6 → ℝ) (V : ℝ) (s : ℂ) (i : Fin 6) : Prop :=
  ((c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ) *ᵥ c.nright R X ωb x s) i =
    ((s • c.nright R X ωb x s +
      (c.ncharP R X ωb x s / (c.ω0 * c.nΛ R X ωb x s)) • ![0, 0, 1, 0, 0, 0] :
        Fin 6 → ℂ)) i

@[powerlib_foundation] private theorem nright_res_row0 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) :
    c.nrightResRow R X ωb x V s 0 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  field_simp

@[powerlib_foundation] private theorem nright_res_row1 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) :
    c.nrightResRow R X ωb x V s 1 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  field_simp
  ring

@[powerlib_foundation] private theorem nright_res_row2 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nrightResRow R X ωb x V s 2 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have htr := Complex.cos_sq_add_sin_sq ((x 0 : ℝ) : ℂ)
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  linear_combination (norm := skip) (c.ωc * x 3 * c.nw R X ωb x s) * htr
  simp only [nw, ny, nr3]
  field_simp
  simp only [ncharP, nN, nΛ, nΔ, nT, nρ, npδ, npE, nqδ, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nright_res_row3 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nrightResRow R X ωb x V s 3 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have htr := Complex.cos_sq_add_sin_sq ((x 0 : ℝ) : ℂ)
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  linear_combination (norm := skip) (-(c.kq * x 3 * c.ny R X ωb x s / c.τ)) * htr
  simp only [nw, ny, nr3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, nqδ, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nright_res_row4 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nrightResRow R X ωb x V s 4 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  simp only [nw, ny, nr3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, nqδ, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nright_res_row5 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nrightResRow R X ωb x V s 5 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nrightResRow, njac, npδ, npE, nqδ, nqE, nright, mulVec, dotProduct, Fin.sum_univ_six]
  simp only [nw, ny, nr3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, nqδ, nqE]
  push_cast
  ring

/-- The right residual: `J r(s) = s r(s) + (P(s)/(ω₀Λ(s))) e_{P_f}` for every `s` with
`Δ(s), Λ(s) ≠ 0`. -/
@[tmio M, powerlib_domain] theorem nright_res (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ} (hX : X ≠ 0)
    (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0)
    (hΛ : c.nΛ R X ωb x s ≠ 0) :
    (c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ) *ᵥ c.nright R X ωb x s =
      s • c.nright R X ωb x s +
        (c.ncharP R X ωb x s / (c.ω0 * c.nΛ R X ωb x s)) • ![0, 0, 1, 0, 0, 0] := by
  funext i
  fin_cases i
  · exact c.nright_res_row0 R X ωb x V hX hω0 hH hτ
  · exact c.nright_res_row1 R X ωb x V hX hω0 hH hτ
  · exact c.nright_res_row2 R X ωb x V hX hω0 hH hτ hΔ hΛ
  · exact c.nright_res_row3 R X ωb x V hX hω0 hH hτ hΔ hΛ
  · exact c.nright_res_row4 R X ωb x V hX hω0 hH hτ hΔ hΛ
  · exact c.nright_res_row5 R X ωb x V hX hω0 hH hτ hΔ hΛ

/-- At a root `s` of the sextic `P`, `nright` is a right eigenvector of `njac` for `s`. -/
@[tmio M, powerlib_domain] theorem nright_eig (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ} (hX : X ≠ 0)
    (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0)
    (hΛ : c.nΛ R X ωb x s ≠ 0) (hP : c.ncharP R X ωb x s = 0) :
    (c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ) *ᵥ c.nright R X ωb x s =
      s • c.nright R X ωb x s := by
  rw [c.nright_res R X ωb x V hX hω0 hH hτ hΔ hΛ, hP, zero_div, zero_smul, add_zero]

/-- Column `j` of the left eigenvector equation `nlv J = s nlv` (`nlv_eig`). -/
private def nlvEigRow (x : Fin 6 → ℝ) (V : ℝ) (s : ℂ) (j : Fin 6) : Prop :=
  (c.nlv R X ωb x s ᵥ* (c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ)) j =
    ((s • c.nlv R X ωb x s : Fin 6 → ℂ)) j

@[powerlib_foundation] private theorem nlv_eig_row0 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0)
    (hP : c.ncharP R X ωb x s = 0) : c.nlvEigRow R X ωb x V s 0 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have htr := Complex.cos_sq_add_sin_sq ((x 0 : ℝ) : ℂ)
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  linear_combination (norm := skip) (1 / (c.ω0 * c.nΛ R X ωb x s)) * hP +
    (ωb / X * x 3 * c.nφ R X ωb x s) * htr
  simp only [nψ, nφ, nu3]
  field_simp
  simp only [ncharP, nN, nΛ, nΔ, nT, nρ, npδ, npE, nqδ, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nlv_eig_row1 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) :
    c.nlvEigRow R X ωb x V s 1 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  field_simp
  ring

@[powerlib_foundation] private theorem nlv_eig_row2 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) :
    c.nlvEigRow R X ωb x V s 2 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  field_simp
  ring

@[powerlib_foundation] private theorem nlv_eig_row3 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nlvEigRow R X ωb x V s 3 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have htr := Complex.cos_sq_add_sin_sq ((x 0 : ℝ) : ℂ)
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  linear_combination (norm := skip) (ωb / X * c.nψ R X ωb x s) * htr
  simp only [nψ, nφ, nu3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, npE, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nlv_eig_row4 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nlvEigRow R X ωb x V s 4 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  simp only [nψ, nφ, nu3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, npE, nqE]
  push_cast
  ring

@[powerlib_foundation] private theorem nlv_eig_row5 (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ}
    (hX : X ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0)
    (hΔ : nΔ R X ωb s ≠ 0) (hΛ : c.nΛ R X ωb x s ≠ 0) :
    c.nlvEigRow R X ωb x V s 5 := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hτc : (c.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [nlvEigRow, njac, npδ, npE, nqδ, nqE, nlv, vecMul, dotProduct, Fin.sum_univ_six]
  simp only [nψ, nφ, nu3]
  field_simp
  simp only [nΛ, nΔ, nT, nρ, npE, nqE]
  push_cast
  ring

/-- At a root `s` of the sextic `P`, `nlv` is a left eigenvector of `njac` for `s`. -/
@[tmio M, powerlib_domain] theorem nlv_eig (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ} (hX : X ≠ 0)
    (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0)
    (hΛ : c.nΛ R X ωb x s ≠ 0) (hP : c.ncharP R X ωb x s = 0) :
    c.nlv R X ωb x s ᵥ* (c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ) = s • c.nlv R X ωb x s := by
  funext j
  fin_cases j
  · exact c.nlv_eig_row0 R X ωb x V hX hω0 hH hτ hΔ hΛ hP
  · exact c.nlv_eig_row1 R X ωb x V hX hω0 hH hτ
  · exact c.nlv_eig_row2 R X ωb x V hX hω0 hH hτ
  · exact c.nlv_eig_row3 R X ωb x V hX hω0 hH hτ hΔ hΛ
  · exact c.nlv_eig_row4 R X ωb x V hX hω0 hH hτ hΔ hΛ
  · exact c.nlv_eig_row5 R X ωb x V hX hω0 hH hτ hΔ hΛ

/-- At a root `s` of the sextic `P`, the normalized `nleft` is a left eigenvector of `njac`. -/
@[tmio M, powerlib_domain] theorem nleft_eig (x : Fin 6 → ℝ) (V : ℝ) {s : ℂ} (hX : X ≠ 0)
    (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0) (hτ : c.τ ≠ 0) (hΔ : nΔ R X ωb s ≠ 0)
    (hΛ : c.nΛ R X ωb x s ≠ 0) (hP : c.ncharP R X ωb x s = 0) :
    c.nleft R X ωb x s ᵥ* (c.njac R X ωb (x, V)).map (algebraMap ℝ ℂ) =
      s • c.nleft R X ωb x s := by
  rw [nleft, Matrix.smul_vecMul, c.nlv_eig R X ωb x V hX hω0 hH hτ hΔ hΛ hP, smul_comm]

end DynQV
end VoltageModulation
end powerlib.GFM

