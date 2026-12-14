import theorem.Attributes
import dependencies.Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Smoothness of the coercion from real to complex numbers (foundation)

The coercion `x ↦ (x : ℂ)` is the continuous `ℝ`-linear map `Complex.ofRealCLM`, hence smooth of
every order. Mathlib states this only for the bundled map, so `fun_prop` does not see through the
coercion; the lemma here is registered for `fun_prop`, so that smoothness goals of complex-valued
fields built from real coordinates (phasors `x₀ + x₁ j`) are discharged automatically.

Scope.
* Generic real analysis of the coercion `ℝ → ℂ`; no model family.

Source: Mathlib's `Complex.ofRealCLM` and `ContinuousLinearMap.contDiff`; used by the smoothness
of the 13-state grid-forming field (`theorem/GridTiedConverter/GFM/FullModel/Saddle.lean`,
`DCSaddle.lean`).

Results.
* `contDiff_ofReal` (`fun_prop`) — `x ↦ (x : ℂ)` is `C^k` over `ℝ` for every `k`.
* `contDiff_re`, `contDiff_im`, `contDiff_conj`, `contDiff_cexp` (`fun_prop`) — `Re`, `Im`,
  conjugation and `exp` are `C^k` over `ℝ` (real-linear maps, resp. `Complex.contDiff_exp`).

Corrections.
None.

Family and connection conclusions.
None: static analysis.
-/

namespace powerlib.SpecialFunctions

/-- The coercion `x ↦ (x : ℂ)` is `C^k` over `ℝ` for every `k` (it is `Complex.ofRealCLM`). -/
@[tmio T, fun_prop, powerlib_foundation] theorem contDiff_ofReal {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

/-- `Re` is smooth over `ℝ`. -/
@[tmio T, fun_prop, powerlib_foundation] theorem contDiff_re {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => z.re) := Complex.reCLM.contDiff

/-- `Im` is smooth over `ℝ`. -/
@[tmio T, fun_prop, powerlib_foundation] theorem contDiff_im {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => z.im) := Complex.imCLM.contDiff

/-- Conjugation is smooth over `ℝ`. -/
@[tmio T, fun_prop, powerlib_foundation] theorem contDiff_conj {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => starRingEnd ℂ z) := Complex.conjCLE.contDiff

/-- `exp` is smooth over `ℝ`. -/
@[tmio T, fun_prop, powerlib_foundation] theorem contDiff_cexp {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => Complex.exp z) := Complex.contDiff_exp (𝕜 := ℝ)

end powerlib.SpecialFunctions
