import theorem.GridTiedConverter.GFM.VoltageModulationQVNetworkHopfData

/-! # Dynamic Q–V loop behind a dynamic line: the line part of the normalization

Part of the closed-form spectral data of the dynamic Q–V loop behind a dynamic line, split from
`VoltageModulationQVNetworkHopf` (the header there gives the derivation and the end-to-end
statements); the definitions are in `VoltageModulationQVNetworkHopfData`.

Scope.
* The current components of the right (`w`, `y`) and left (`ψ`, `φ`) eigenvectors in the EMF
  frame; `Δ(s) ≠ 0`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2, §5; the dynamic Q–V loop
with a dynamic line is new.

Results.
* `nrotation_pair` — the rotation by `δ` drops out of the current part of `u ⬝ r`:
  `(cos δ ψ − sin δ φ)(cos δ w + sin δ y) + (sin δ ψ + cos δ φ)(sin δ w − cos δ y) = ψw − φy`.
* `nlinePairClosed`, `nline_pair_closed` — `ψw − φy` in closed form.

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

/-- The rotation by `δ` drops out of the pairing of two current vectors written in the EMF
frame: `(cos δ ψ − sin δ φ)(cos δ w + sin δ y) + (sin δ ψ + cos δ φ)(sin δ w − cos δ y)
= ψw − φy`. -/
@[powerlib_foundation] theorem nrotation_pair
    (δ ψ φ w y : ℂ) :
    (Complex.cos δ * ψ - Complex.sin δ * φ) *
        (Complex.cos δ * w + Complex.sin δ * y) +
      (Complex.sin δ * ψ + Complex.cos δ * φ) *
        (Complex.sin δ * w - Complex.cos δ * y) = ψ * w - φ * y := by
  have htr := Complex.cos_sq_add_sin_sq δ
  linear_combination (ψ * w - φ * y) * htr

/-- The line part `ψw − φy` of `nlv ⬝ r` in closed form (`nline_pair_closed`). -/
def nlinePairClosed (x : Fin 6 → ℝ) (s : ℂ) : ℂ :=
  X * ωb / nΔ R X ωb s ^ 2 *
    ((nρ R X ωb s ^ 2 - X ^ 2 * ωb ^ 2) *
        (c.ωc * x 3 * c.nr3 R X ωb x s +
          (c.kq * x 3 / c.τ * c.nu3 R X ωb x s) * x 3) +
      2 * nρ R X ωb s * X * ωb *
        (c.ωc * x 3 * x 3 -
          (c.kq * x 3 / c.τ * c.nu3 R X ωb x s) * c.nr3 R X ωb x s))

/-- `ψw − φy = nlinePairClosed` where `Δ(s) ≠ 0`. -/
@[powerlib_foundation] theorem nline_pair_closed
    (x : Fin 6 → ℝ) {s : ℂ} (hΔ : nΔ R X ωb s ≠ 0) :
    c.nψ R X ωb x s * c.nw R X ωb x s -
      c.nφ R X ωb x s * c.ny R X ωb x s = c.nlinePairClosed R X ωb x s := by
  simp only [nlinePairClosed, nψ, nφ, nw, ny]
  field_simp
  ring

end DynQV
end VoltageModulation
end powerlib.GFM
