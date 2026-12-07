import theorem.LTI.Oscillator2
import theorem.Transform.Planar

/-! # The matrix exponential of a complex-symmetric planar matrix (foundation)

The flow of `ẋ = [[a, −b], [b, a]] x`, the real form of `ż = (a + j b) z`: its matrix exponential
is `e^{at}` times the rotation by `bt`, the real form of
`e^{(a + jb)t} = e^{at}(cos bt + j sin bt)`.

Scope.
* Real `2 × 2` matrices `Transform.complexSymm a b = [[a, −b], [b, a]]`
  (`theorem/Transform/Planar.lean`), any real `a, b, t`; continuous time. Generic mathematics;
  no model family.

Source: the complex exponential in real form (any linear-systems text, e.g. Hespanha, *Linear
Systems Theory*, Ch. 6, the `2 × 2` real Jordan block of a complex eigenvalue pair).

Results.
* `exp_smul_complexSymm`: `e^{t [[a, −b], [b, a]]} = e^{at} [[cos bt, −sin bt], [sin bt, cos bt]]`
  (uniqueness of the matrix exponential, `exp_smul_eq_of_hasDerivAt`). Used by
  `theorem/Stochastic/RotatingOU.lean` for the drift `RotatingOU.rotMat γ ω₀ =
  complexSymm (−γ) ω₀` of the rotating OU process.

Corrections.
* None.

Family and connection conclusions.
* None: this module defines no family; the result is a closed form of an explicit matrix
  exponential.
-/

noncomputable section
namespace powerlib.LTI

open Matrix
open scoped Matrix.Norms.Frobenius

/-- **Exponential of a complex-symmetric matrix**: `e^{t [[a, −b], [b, a]]} = e^{at} R(bt)` with
the rotation `R(θ) = [[cos θ, −sin θ], [sin θ, cos θ]] = complexSymm (cos θ) (sin θ)`: the real
form of `e^{(a + jb)t}`. -/
@[tmio T, powerlib_foundation] theorem exp_smul_complexSymm (a b t : ℝ) :
    NormedSpace.exp (t • Transform.complexSymm a b) =
      Real.exp (a * t) • Transform.complexSymm (Real.cos (b * t)) (Real.sin (b * t)) := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := Transform.complexSymm 0 1 with hJ
  set f1 : ℝ → ℝ := fun s => Real.exp (a * s) * Real.cos (b * s) with hf1
  set f2 : ℝ → ℝ := fun s => Real.exp (a * s) * Real.sin (b * s) with hf2
  have he : ∀ s, HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s := by
    intro s; simpa using ((hasDerivAt_id s).const_mul a).exp
  have hd1 : ∀ s, HasDerivAt f1 (a * f1 s - b * f2 s) s := by
    intro s
    have hc : HasDerivAt (fun s => Real.cos (b * s)) (-Real.sin (b * s) * b) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul b).cos
    convert (he s).mul hc using 1
    simp only [hf1, hf2]; ring
  have hd2 : ∀ s, HasDerivAt f2 (a * f2 s + b * f1 s) s := by
    intro s
    have hs : HasDerivAt (fun s => Real.sin (b * s)) (Real.cos (b * s) * b) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul b).sin
    convert (he s).mul hs using 1
    simp only [hf1, hf2]; ring
  have hA : Transform.complexSymm a b = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Transform.complexSymm, hJ]
  have hJ2 : J * J = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hJ, Transform.complexSymm, Matrix.mul_apply, Fin.sum_univ_two]
  have key := exp_smul_eq_of_hasDerivAt (A := Transform.complexSymm a b)
    (E := fun s => f1 s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + f2 s • J)
    (by simp [hf1, hf2]) (fun s => by
      have h := ((hd1 s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add ((hd2 s).smul_const J)
      convert! h using 1
      rw [hA]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ2]
      module) t
  rw [← key]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hf1, hf2, hJ, Transform.complexSymm]

end powerlib.LTI
