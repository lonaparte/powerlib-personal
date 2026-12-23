import theorem.ParametricResonance.CoupledSecondCoeffs
import theorem.ParametricResonance.CoupledUnboundedCoeffs
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Coupled block cores with unbounded harmonic order: convergence and the limits

`CoupledSecondCoeffs.coupled_bounded_tendsto` shows that the coefficients `a_j`, `b_j` of
`CoupledAllOrders.physCoupledN` converge along trigonometric approximants `Rᵐₙ` of the remainders
(bounded on a period, pointwise convergent) whose harmonic order `Lₘ` stays bounded, and
`CoupledUnboundedCoeffs.coeffs_tendsto_of_l2` gives convergence for unbounded `Lₘ` when the modal
kernels are bounded and Cauchy in `ℓ²`. This file derives that `ℓ²` hypothesis from the
approximation itself, so every `a_j`, `b_j` converges with no bound on `Lₘ`, and identifies the
limit explicitly: it is `a_j`, `b_j` of the same graded recursion over all harmonics, the finite
harmonic sums `∑_{|h| ≤ L}` replaced by `∑'_{h∈ℤ}`, with the Fourier coefficients of the limit
remainders.

* `integral_norm_sq_trig`: Parseval's identity for trigonometric polynomials,
  `∫₀ᵀ |∑_{|h| ≤ L} e^{jhωt} aₕ|² dt = T ∑_{|h| ≤ L} |aₕ|²`, `T = 2π/ω`.
* `kernels_l2`: the modal kernels `modU Q R̂ᵐ_{n,h} P modV` (extended by `0`,
  `CoupledUnboundedCoeffs.kx`) of `Gₘ = physCoupledN … Lₘ R̂ᵐ` are uniformly bounded and Cauchy in
  `ℓ²`; those of the Fourier truncations `F_L = physCoupledN … L R̂`,
  `R̂_{n,h} = CoupledSecondCoeffs.fourierHat ω Rₙ h`, are bounded, and `Gₘ`, `F_L` are `ℓ²`-close
  for large `m`, `L`.
* `IData`, `IData.cG`, `IData.aG`, `IData.bG`, `IData.cG_zero_succ`: graded data over all
  harmonics (kernels `K g h`, `h ∈ ℤ`) and its recursion `c₀ = c0`,
  `c_{n+1}(m) = solve m (rhs_n(m))` with the action `∑'_h K_{g,h} c(m − 2h)` of every grade.
* `IData.trunc_tendsto`: for kernels in `ℓ²` (grades `g ≤ n`), the truncations `|h| ≤ L` have
  `cᵢ(m) → IData.cG i m` (`i ≤ n`) and `a_j → IData.aG j`, `b_j → IData.bG j` (`j ≤ n + 1`) as
  `L → ∞` (Tannery's theorem with the uniform bounds `CoupledUnboundedCoeffs.cG_uniform`).
* `physCoupledI`, `coupled_unbounded_tendsto`: `physCoupledN` over all harmonics; for every
  `j ≤ N + 1`, `a_j`, `b_j` of `Gₘ` (as `m → ∞`) and of `F_L` (as `L → ∞`) converge to `a_j`,
  `b_j` of `physCoupledI … R̂`, `R̂_{n,h} = fourierHat ω Rₙ h`.

Scope.
* Generic mathematics; no model family.
* The hypotheses are those of `CoupledSecondCoeffs.coupled_bounded_tendsto` without `Lₘ ≤ L̄`:
  `Lₘ ≥ 1`, the first `N` remainder grades bounded on `[0, T]` and pointwise convergent there; no
  continuity or measurability of the limits `Rₙ` is assumed (the limit is reached through the
  `ℓ²` Cauchy property of the approximants and Bessel's bound for the Fourier coefficients
  obtained from it).
* The limits are `IData.aG`, `IData.bG` of `physCoupledI … R̂`: the recursion over all harmonics,
  with tsums in place of the finite harmonic sums. They depend only on the limit remainders.
  At fourth order they are written as the truncation `|h| ≤ 3` plus explicit series in the
  `R̂_{0,h}` in `CoupledFourthSeries` (`aG_four_physCoupledI`, `bG_four_physCoupledI`); for every
  `j` they are finite sums of absolutely convergent series over explicit harmonic words in
  `CoupledWordSeries` (`coeffs_words_physCoupledI`, and the truncation `|h| ≤ L` plus a word tail
  in `coeffs_words_tail_physCoupledI`).
* Vectors carry the sup norm and matrices the `ℓ∞` operator norm.

Source: the wave-14 question of this library (convergence of `Im a_j`, `b_j` for `j ≥ 4` with
unbounded harmonic order, left open in `theorem/ParametricResonance/CoupledUnboundedCoeffs.lean`,
Scope); `CoupledSecondCoeffs.integral_coeff` (orthogonality of the harmonics over a period),
`CoupledSecondCoeffs.fourierHat_tendsto`, `CoupledUnboundedCoeffs.coeffs_uniform`
(`theorem/ParametricResonance/CoupledSecondCoeffs.lean`,
`theorem/ParametricResonance/CoupledUnboundedCoeffs.lean`); Mathlib's
`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, `summable_of_sum_le`,
`Summable.vanishing`, `tendsto_tsum_of_dominated_convergence` (Tannery's theorem);
Katznelson, *An Introduction to Harmonic Analysis*, Ch. I (Bessel and Parseval).

Results.
* `integral_norm_sq_trig` — Parseval's identity for trigonometric polynomials.
* `kernels_l2` — the modal kernels of the approximants and of the Fourier truncations in `ℓ²`.
* `IData` — graded data over all harmonics (structure); `IData.trunc`, `IData.base`,
  `IData.lin`, `IData.drive`, `IData.aD`, `IData.bD`, `IData.rhsD`, `IData.cG`, `IData.aG`,
  `IData.bG` — its truncations and recursion (definitions).
* `IData.cG_zero_succ` — the recursion over all harmonics.
* `IData.trunc_tendsto` — the truncations converge to the recursion over all harmonics.
* `physCoupledI` — the coupled block core over all harmonics (definition).
* `coupled_unbounded_tendsto` — unbounded harmonic order: every `a_j`, `b_j` converges, with the
  explicit limits `IData.aG`, `IData.bG` of `physCoupledI`.

Corrections.
None: it closes the open items of `CoupledUnboundedCoeffs` (the `ℓ²` hypothesis for bounded,
pointwise convergent approximants, and the explicit limits).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledUnboundedLimits

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData coreData modU modV c0 cj)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (grade0)
open CoupledAllOrders (coupledDataN physCoupledN)
open CoupledSecondCoeffs (fourierHat integral_coeff fourierHat_tendsto continuous_solve)
open CoupledUnboundedCoeffs (kx coeffs_uniform cG_uniform exists_weight_bound)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Parseval's identity for trigonometric polynomials**: over the period `T = 2π/ω`,
`∫₀ᵀ |∑_{|h| ≤ L} e^{jhωt} aₕ|² dt = T ∑_{|h| ≤ L} |aₕ|²`. -/
@[tmio T, powerlib_foundation] theorem integral_norm_sq_trig {ω : ℝ} (hω : 0 < ω) (L : ℕ)
    (a : ℤ → ℂ) :
    ∫ t in (0 : ℝ)..2 * Real.pi / ω,
      ‖∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h‖ ^ 2 =
      2 * Real.pi / ω * ∑ h ∈ hR L, ‖a h‖ ^ 2 := by
  set f : ℝ → ℂ := fun t => ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h
  have e : ∀ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ hR L, (starRingEnd ℂ) (a k) *
      (Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) * f t) := by
    intro t
    have hc : (starRingEnd ℂ) (f t) = ∑ k ∈ hR L, (starRingEnd ℂ) (a k) *
        Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) := by
      simp only [f, map_sum, map_mul, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      congr 2
      simp [Complex.conj_ofReal]
    rw [Complex.ofReal_pow, ← Complex.conj_mul', hc, Finset.sum_mul]
    simp_rw [mul_assoc]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr fun t _ => e t]
  rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
    (starRingEnd ℂ) (a k) * (Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) * f t))
      |>.intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [integral_coeff hω a k, ite_eq_left hk]]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.conj_mul']; ring


/-- The harmonic ranges grow with the order. -/
@[tmio T, powerlib_foundation] private theorem hR_mono {L L' : ℕ} (h : L ≤ L') :
    hR L ⊆ hR L' := by
  intro x hx; simp only [hR, Finset.mem_Icc] at hx ⊢; omega

/-- Every finite set of harmonics lies in a harmonic range. -/
@[tmio T, powerlib_foundation] private theorem subset_hR (S : Finset ℤ) :
    S ⊆ hR (S.sup Int.natAbs) := by
  intro x hx
  have := Finset.le_sup (f := Int.natAbs) hx
  simp only [hR, Finset.mem_Icc]; omega

/-- A square sum over any finite set is at most the square sum over a set outside of which the
terms vanish. -/
@[tmio T, powerlib_foundation] private theorem sum_sq_le_of_supp {E : Type*}
    [SeminormedAddCommGroup E] {f : ℤ → E} {U : Finset ℤ} (hf : ∀ h ∉ U, f h = 0)
    (S : Finset ℤ) : ∑ h ∈ S, ‖f h‖ ^ 2 ≤ ∑ h ∈ U, ‖f h‖ ^ 2 := by
  rw [← Finset.sum_filter_of_ne (p := (· ∈ U)) fun h _ hh => by
    by_contra hU; rw [hf h hU, norm_zero] at hh; simp at hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => (Finset.mem_filter.1 hh).2)
    fun _ _ _ => by positivity

/-- A trigonometric polynomial over `|h| ≤ L` as one over `|h| ≤ L'`, `L ≤ L'`, with the
coefficients extended by `0`. -/
@[tmio T, powerlib_foundation] private theorem trig_extend (ω : ℝ) {L L' : ℕ} (hLL : L ≤ L')
    (a : ℤ → ℂ) (t : ℝ) :
    ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h =
      ∑ h ∈ hR L', Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) *
        (if h ∈ hR L then a h else 0) := by
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hR_mono hLL)]

/-- **Bessel's bound for a bounded trigonometric polynomial**: if
`|∑_{|h| ≤ L} e^{jhωt} aₕ| ≤ β` on `[0, 2π/ω]`, then `∑_{|h| ≤ L} |aₕ|² ≤ β²`. -/
@[tmio T, powerlib_foundation] private theorem sum_sq_le_of_bound {ω : ℝ} (hω : 0 < ω) (L : ℕ)
    (a : ℤ → ℂ) {β : ℝ} (hb : ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      ‖∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h‖ ≤ β) :
    ∑ h ∈ hR L, ‖a h‖ ^ 2 ≤ β ^ 2 := by
  have hT : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
    ((by fun_prop : Continuous fun t : ℝ =>
    ‖∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h‖ ^ 2).intervalIntegrable
      _ _) intervalIntegrable_const (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2)
  rw [integral_norm_sq_trig hω, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact le_of_mul_le_mul_left h hT

/-- **The modal map is bounded in `ℓ²`**: if every entry of `Mₕ` has square sum `≤ β²` over `S`,
then `∑_{h∈S} ‖modU (Q Mₕ P) modV‖² ≤ (c n² β)²` with `c = ‖modU‖ ‖Q‖ ‖P‖ ‖modV‖`,
`n = |X|`. -/
@[tmio T, powerlib_foundation] private theorem sum_modal_sq_le (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (S : Finset ℤ) (M : ℤ → Matrix X X ℂ) {β : ℝ}
    (hM : ∀ i j, ∑ h ∈ S, ‖M h i j‖ ^ 2 ≤ β ^ 2) :
    ∑ h ∈ S, ‖(modU * (Q.map (algebraMap ℝ ℂ) * M h * P.map (algebraMap ℝ ℂ)) * modV :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ ^ 2 ≤
      (‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * ‖Q.map (algebraMap ℝ ℂ)‖ *
        ‖P.map (algebraMap ℝ ℂ)‖ * ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ *
          (Fintype.card X : ℝ) ^ 2 * β) ^ 2 := by
  set c := ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * ‖Q.map (algebraMap ℝ ℂ)‖ *
    ‖P.map (algebraMap ℝ ℂ)‖ * ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ with hc
  set n : ℝ := (Fintype.card X : ℝ) with hn
  have hc0 : 0 ≤ c := by positivity
  have hnorm : ∀ A : Matrix X X ℂ, ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
    intro A
    rw [Matrix.linfty_opNorm_def]
    have h : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ ∑ i, ∑ j, ‖A i j‖₊ :=
      Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖₊)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    have h' : ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤
        ((∑ i, ∑ j, ‖A i j‖₊ : NNReal) : ℝ) := by exact_mod_cast h
    exact h'.trans (le_of_eq (by simp))
  have h1 : ∀ h, ‖(modU * (Q.map (algebraMap ℝ ℂ) * M h * P.map (algebraMap ℝ ℂ)) * modV :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ ≤ c * ∑ i, ∑ j, ‖M h i j‖ := by
    intro h
    calc _ ≤ ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * (‖Q.map (algebraMap ℝ ℂ)‖ *
          ‖M h‖ * ‖P.map (algebraMap ℝ ℂ)‖) * ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ := by
          refine (Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact Matrix.linfty_opNorm_mul _ _
      _ = c * ‖M h‖ := by rw [hc]; ring
      _ ≤ c * ∑ i, ∑ j, ‖M h i j‖ := mul_le_mul_of_nonneg_left (hnorm _) hc0
  have hs : ∀ y : X → ℝ, (∑ i, y i) ^ 2 ≤ n * ∑ i, y i ^ 2 := fun y => by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
    simpa [hn, Finset.card_univ] using this
  have h2 : ∀ h, (∑ i, ∑ j, ‖M h i j‖) ^ 2 ≤ n ^ 2 * ∑ i, ∑ j, ‖M h i j‖ ^ 2 := by
    intro h
    calc _ ≤ n * ∑ i, (∑ j, ‖M h i j‖) ^ 2 := hs _
      _ ≤ n * ∑ i, n * ∑ j, ‖M h i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hs _) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc _ ≤ ∑ h ∈ S, (c * n) ^ 2 * ∑ i, ∑ j, ‖M h i j‖ ^ 2 := by
        refine Finset.sum_le_sum fun h _ => ?_
        calc _ ≤ (c * ∑ i, ∑ j, ‖M h i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 h) 2
          _ = c ^ 2 * (∑ i, ∑ j, ‖M h i j‖) ^ 2 := by ring
          _ ≤ c ^ 2 * (n ^ 2 * ∑ i, ∑ j, ‖M h i j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (h2 h) (sq_nonneg _)
          _ = _ := by ring
    _ = (c * n) ^ 2 * ∑ i, ∑ j, ∑ h ∈ S, ‖M h i j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ (c * n) ^ 2 * ∑ _i : X, ∑ _j : X, β ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM i j) (sq_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring

/-- The kernels of `physCoupledN`: grade `n + 1` is the modal remainder harmonic (`0` for
`|h| > L`), and grade `0` does not depend on `L ≥ 1` nor on the remainders. -/
@[tmio T, powerlib_foundation] private theorem kx_phys (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (L : ℕ) (Rh : ℕ → ℤ → Matrix X X ℂ) (n : ℕ) (h : ℤ) :
    kx (physCoupledN P Q As ω A0' A1 L Rh) (n + 1) h =
      modU * (Q.map (algebraMap ℝ ℂ) * (if h ∈ hR L then Rh n h else 0) *
        P.map (algebraMap ℝ ℂ)) * modV ∧
    (1 ≤ L → kx (physCoupledN P Q As ω A0' A1 L Rh) 0 h =
      kx (physCoupledN P Q As ω A0' A1 1 0) 0 h) := by
  refine ⟨?_, fun hL => ?_⟩
  · simp only [kx, physCoupledN, coupledDataN, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    split_ifs <;> simp
  · simp only [kx, physCoupledN, coupledDataN, ite_true]
    by_cases h1 : h ∈ hR 1
    · rw [ite_eq_left (hR_mono hL h1), ite_eq_left h1]
    · rw [ite_eq_right h1]
      split_ifs
      · have e0 : h ≠ 0 := fun e => h1 (by simp [hR, e])
        have e1 : h ≠ 1 := fun e => h1 (by simp [hR, e])
        have e2 : h ≠ -1 := fun e => h1 (by simp [hR, e])
        simp [grade0, e0, e1, e2]
      · rfl

/-- **The modal kernels of bounded, pointwise convergent approximants are bounded and Cauchy
in `ℓ²`, with unbounded harmonic order.** Let `Rᵐₙ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}`
(`Lₘ ≥ 1`, unbounded allowed) approximate the first `N` remainder grades `Rₙ` (`n < N`): bounded
by `B` on `[0, T]`, `T = 2π/ω`, and convergent pointwise there to `Rₙ(t)`. Write
`Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` and `F_L = physCoupledN … L R̂` with the Fourier
coefficients `R̂_{n,h} = fourierHat ω Rₙ h` of the limits. Their kernels `kx` (the modal harmonics
`modU Q R̂_{n,h} P modV` extended by `0`) of the grades `g ≤ N` have square sums `≤ κ²` for every
`m` and every `L ≥ 1`, are Cauchy in `ℓ²` along `m`, and `Gₘ` and `F_L` are `ℓ²`-close for
large `m` and `L` (Parseval's identity `integral_norm_sq_trig` for `Rᵐ − R^{m'}`, dominated
convergence, Bessel's bound for the limits, and the bound of the modal map). -/
@[tmio T, powerlib_foundation] theorem kernels_l2 [DecidableEq X] {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {N : ℕ} (R : ℕ → ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ}
    (hL : ∀ m, 1 ≤ Lm m) {Rm : ℕ → ℕ → ℝ → Matrix X X ℝ} {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m, ∀ n < N, ∀ t, (Rm m n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m n h)
    {B : ℝ} (hb : ∀ m, ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m n t‖ ≤ B)
    (hl : ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun m => Rm m n t) atTop (𝓝 (R n t))) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      (∀ m, ∀ g ≤ N, ∀ S : Finset ℤ,
        ∑ h ∈ S, ‖kx (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)) g h‖ ^ 2 ≤ κ ^ 2) ∧
      (∀ L, 1 ≤ L → ∀ g ≤ N, ∀ S : Finset ℤ, ∑ h ∈ S,
        ‖kx (physCoupledN P Q As ω A0' A1 L fun n => fourierHat ω (R n)) g h‖ ^ 2 ≤ κ ^ 2) ∧
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ m' ≥ M, ∀ g ≤ N, ∀ S : Finset ℤ, ∑ h ∈ S,
        ‖kx (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)) g h -
          kx (physCoupledN P Q As ω A0' A1 (Lm m') (Rhm m')) g h‖ ^ 2 ≤ ε ^ 2) ∧
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ L ≥ M, ∀ g ≤ N, ∀ S : Finset ℤ, ∑ h ∈ S,
        ‖kx (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)) g h -
          kx (physCoupledN P Q As ω A0' A1 L fun n => fourierHat ω (R n)) g h‖ ^ 2 ≤
            ε ^ 2) := by
  have hT : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
  set E : ℕ → ℕ → ℤ → Matrix X X ℂ := fun m n h =>
    if h ∈ hR (Lm m) then Rhm m n h else 0 with hE
  have Eij : ∀ m n h i j, E m n h i j = if h ∈ hR (Lm m) then Rhm m n h i j else 0 := by
    intro m n h i j; simp only [hE]; split_ifs <;> rfl
  have hexp : ∀ m, ∀ n < N, ∀ L', Lm m ≤ L' → ∀ t i j, ((Rm m n t i j : ℝ) : ℂ) =
      ∑ h ∈ hR L', Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * E m n h i j := by
    intro m n hn L' hL' t i j
    have e0 : ((Rm m n t i j : ℝ) : ℂ) =
        ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * Rhm m n h i j := by
      have := congrFun (congrFun (hRhm m n hn t) i) j
      simpa [Matrix.sum_apply, Matrix.smul_apply] using this
    rw [e0, trig_extend ω hL']
    exact Finset.sum_congr rfl fun h _ => by rw [Eij]
  -- the entries of the approximant harmonics: bounded in `ℓ²`
  have bndE : ∀ m, ∀ n < N, ∀ i j (S : Finset ℤ), ∑ h ∈ S, ‖E m n h i j‖ ^ 2 ≤ B ^ 2 := by
    intro m n hn i j S
    refine (sum_sq_le_of_supp (U := hR (Lm m)) (fun h hh => by rw [Eij, ite_eq_right hh])
      S).trans ?_
    refine sum_sq_le_of_bound hω (Lm m) (fun h => E m n h i j) fun t ht => ?_
    rw [← hexp m n hn (Lm m) le_rfl t i j, Complex.norm_real]
    exact (LTI.entry_le_opNorm _ i j).trans (hb m n hn t ht)
  -- Cauchy in `ℓ²` (Parseval and dominated convergence)
  have cauchyE : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ m' ≥ M, ∀ n < N, ∀ i j (S : Finset ℤ),
      ∑ h ∈ S, ‖E m n h i j - E m' n h i j‖ ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    have hev : ∀ n ∈ Finset.range N, ∀ i j, ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        ∀ S : Finset ℤ, ∑ h ∈ S, ‖E p.1 n h i j - E p.2 n h i j‖ ^ 2 ≤ ε ^ 2 := by
      intro n hn i j
      have hn : n < N := Finset.mem_range.1 hn
      set D : ℕ × ℕ → ℝ → ℂ := fun p t => ∑ h ∈ hR (max (Lm p.1) (Lm p.2)),
        Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * (E p.1 n h i j - E p.2 n h i j)
        with hDdef
      have hD : ∀ p t, D p t = ((Rm p.1 n t i j : ℝ) : ℂ) - ((Rm p.2 n t i j : ℝ) : ℂ) := by
        intro p t
        rw [hexp p.1 n hn _ (le_max_left _ _), hexp p.2 n hn _ (le_max_right _ _),
          ← Finset.sum_sub_distrib]
        simp only [hDdef, mul_sub]
      have hI : Tendsto (fun p => ∫ t in (0 : ℝ)..2 * Real.pi / ω, ‖D p t‖ ^ 2)
          (atTop ×ˢ atTop) (𝓝 0) := by
        have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (a := 0) (b := 2 * Real.pi / ω) (μ := MeasureTheory.volume) (l := atTop ×ˢ atTop)
          (F := fun p t => ‖D p t‖ ^ 2)
          (f := fun _ => (0 : ℝ)) (fun _ => (2 * B) ^ 2) ?_ ?_ intervalIntegrable_const ?_
        · simpa using this
        · refine Eventually.of_forall fun p => Continuous.aestronglyMeasurable ?_
          simp only [hDdef]
          fun_prop
        · refine Eventually.of_forall fun p => Eventually.of_forall fun t ht => ?_
          rw [uIoc_of_le hT.le] at ht
          have ht' := Ioc_subset_Icc_self ht
          rw [norm_pow, norm_norm, hD, ← Complex.ofReal_sub, Complex.norm_real]
          have h1 := (LTI.entry_le_opNorm (Rm p.1 n t) i j).trans (hb p.1 n hn t ht')
          have h2 := (LTI.entry_le_opNorm (Rm p.2 n t) i j).trans (hb p.2 n hn t ht')
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
        · refine Eventually.of_forall fun t ht => ?_
          rw [uIoc_of_le hT.le] at ht
          have h1 : Tendsto (fun m => Rm m n t i j) atTop (𝓝 (R n t i j)) :=
            tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hl n hn t (Ioc_subset_Icc_self ht)) i) j
          have h2 : Tendsto (fun p : ℕ × ℕ => D p t) (atTop ×ˢ atTop) (𝓝 0) := by
            have h3 := (Complex.continuous_ofReal.tendsto _).comp h1
            have h4 := (h3.comp tendsto_fst).sub (h3.comp tendsto_snd)
            rw [sub_self] at h4
            exact h4.congr fun p => (hD p t).symm
          simpa using h2.norm.pow 2
      refine (hI.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * Real.pi / ω * ε ^ 2 by
        positivity))).mono fun p hp S => ?_
      simp only [hDdef] at hp
      rw [integral_norm_sq_trig hω] at hp
      refine (sum_sq_le_of_supp (U := hR (max (Lm p.1) (Lm p.2))) (fun h hh => ?_) S).trans
        (lt_of_mul_lt_mul_left hp hT.le).le
      rw [Eij, Eij, ite_eq_right fun c => hh (hR_mono (le_max_left _ _) c),
        ite_eq_right fun c => hh (hR_mono (le_max_right _ _) c), sub_zero]
    have hall : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ n ∈ Finset.range N, ∀ i j,
        ∀ S : Finset ℤ, ∑ h ∈ S, ‖E p.1 n h i j - E p.2 n h i j‖ ^ 2 ≤ ε ^ 2 := by
      rw [Filter.eventually_all_finset]
      intro n hn
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      exact hev n hn i
    rw [prod_atTop_atTop_eq] at hall
    obtain ⟨M, hM⟩ := eventually_atTop_prod_self.1 hall
    exact ⟨M, fun m hm m' hm' n hn i j S => hM m m' hm hm' n (Finset.mem_range.2 hn) i j S⟩
  -- the limits are the Fourier coefficients of the limit remainders
  have limF : ∀ n < N, ∀ h i j, Tendsto (fun m => E m n h i j) atTop
      (𝓝 (fourierHat ω (R n) h i j)) := by
    intro n hn h i j
    have := fourierHat_tendsto hω (R n) (hRhm · n hn) (hb · n hn) (hl n hn) h
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 this i) j
  have bndF : ∀ n < N, ∀ i j (S : Finset ℤ),
      ∑ h ∈ S, ‖fourierHat ω (R n) h i j‖ ^ 2 ≤ B ^ 2 := fun n hn i j S =>
    le_of_tendsto' (tendsto_finsetSum S fun h _ => (limF n hn h i j).norm.pow 2)
      fun m => bndE m n hn i j S
  have cauchyF : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ n < N, ∀ i j (S : Finset ℤ),
      ∑ h ∈ S, ‖E m n h i j - fourierHat ω (R n) h i j‖ ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨M, hM⟩ := cauchyE ε hε
    exact ⟨M, fun m hm n hn i j S => le_of_tendsto (tendsto_finsetSum S fun h _ =>
      (tendsto_const_nhds.sub (limF n hn h i j)).norm.pow 2)
        (eventually_atTop.2 ⟨M, fun m' hm' => hM m hm m' hm' n hn i j S⟩)⟩
  -- the tails of the Fourier coefficients (Bessel)
  have tail : ∀ ε > 0, ∃ L₀, ∀ L ≥ L₀, ∀ n < N, ∀ i j (S : Finset ℤ),
      ∑ h ∈ S with h ∉ hR L, ‖fourierHat ω (R n) h i j‖ ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    have hev : ∀ n ∈ Finset.range N, ∀ i j, ∀ᶠ L in atTop, ∀ S : Finset ℤ,
        ∑ h ∈ S with h ∉ hR L, ‖fourierHat ω (R n) h i j‖ ^ 2 ≤ ε ^ 2 := by
      intro n hn i j
      have hn := Finset.mem_range.1 hn
      have hs : Summable fun h => ‖fourierHat ω (R n) h i j‖ ^ 2 :=
        summable_of_sum_le (fun h => by simp only [Pi.zero_apply]; positivity) (bndF n hn i j)
      obtain ⟨s, hs⟩ := hs.vanishing (Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))
      refine eventually_atTop.2 ⟨s.sup Int.natAbs, fun L hL S => (Set.mem_Iio.1 (hs _ ?_)).le⟩
      rw [Finset.disjoint_left]
      intro h hh hhs
      exact (Finset.mem_filter.1 hh).2 (hR_mono hL (subset_hR s hhs))
    have hall : ∀ᶠ L in atTop, ∀ n ∈ Finset.range N, ∀ i j, ∀ S : Finset ℤ,
        ∑ h ∈ S with h ∉ hR L, ‖fourierHat ω (R n) h i j‖ ^ 2 ≤ ε ^ 2 := by
      rw [Filter.eventually_all_finset]
      intro n hn
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      exact hev n hn i
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hall
    exact ⟨L₀, fun L hL n hn i j S => hL₀ L hL n (Finset.mem_range.2 hn) i j S⟩
  -- the modal kernels
  set c := ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * ‖Q.map (algebraMap ℝ ℂ)‖ *
    ‖P.map (algebraMap ℝ ℂ)‖ * ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ *
      (Fintype.card X : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsub : ∀ A A' : Matrix X X ℂ,
      (modU * (Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) -
      modU * (Q.map (algebraMap ℝ ℂ) * A' * P.map (algebraMap ℝ ℂ)) * modV =
      modU * (Q.map (algebraMap ℝ ℂ) * (A - A') * P.map (algebraMap ℝ ℂ)) * modV := by
    intro A A'; simp only [Matrix.mul_sub, Matrix.sub_mul]
  set G1 := physCoupledN P Q As ω A0' A1 1 0 with hG1
  set K0 := ∑ h ∈ hR 1, ‖kx G1 0 h‖ ^ 2 with hK0
  have hG0 : ∀ S : Finset ℤ, ∑ h ∈ S, ‖kx G1 0 h‖ ^ 2 ≤ K0 := sum_sq_le_of_supp fun h hh => by
    simp only [kx, hG1, physCoupledN, coupledDataN, hh, ite_false]
  have k0 := fun (L : ℕ) (Rh : ℕ → ℤ → Matrix X X ℂ) (hL1 : 1 ≤ L) (h : ℤ) =>
    (kx_phys P Q As ω A0' A1 L Rh 0 h).2 hL1
  have k1 := fun (L : ℕ) (Rh : ℕ → ℤ → Matrix X X ℂ) (n : ℕ) (h : ℤ) =>
    (kx_phys P Q As ω A0' A1 L Rh n h).1
  have hK00 : 0 ≤ K0 := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Real.sqrt K0 + |c * B|, by positivity, ?_, ?_, ?_, ?_⟩
  · intro m g hg S
    rcases g with _ | n
    · rw [Finset.sum_congr rfl fun h _ => by rw [k0 _ _ (hL m) h]]
      refine (hG0 S).trans ?_
      nlinarith [Real.sq_sqrt hK00, Real.sqrt_nonneg K0, abs_nonneg (c * B)]
    · rw [Finset.sum_congr rfl fun h _ => by rw [k1]]
      refine (sum_modal_sq_le P Q S _ fun i j => bndE m n (by omega) i j S).trans ?_
      rw [← sq_abs (c * B)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2
  · intro L hL1 g hg S
    rcases g with _ | n
    · rw [Finset.sum_congr rfl fun h _ => by rw [k0 _ _ hL1 h]]
      refine (hG0 S).trans ?_
      nlinarith [Real.sq_sqrt hK00, Real.sqrt_nonneg K0, abs_nonneg (c * B)]
    · rw [Finset.sum_congr rfl fun h _ => by rw [k1]]
      refine (sum_modal_sq_le P Q S _ fun i j => (Finset.sum_le_sum fun h _ => ?_).trans
        (bndF n (by omega) i j S)).trans ?_
      · split_ifs
        · exact le_rfl
        · simp
      · rw [← sq_abs (c * B)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2
  · intro ε hε
    obtain ⟨M, hM⟩ := cauchyE (ε / (c + 1)) (by positivity)
    refine ⟨M, fun m hm m' hm' g hg S => ?_⟩
    rcases g with _ | n
    · rw [Finset.sum_eq_zero fun h _ => by rw [k0 _ _ (hL m) h, k0 _ _ (hL m') h, sub_self,
        norm_zero, zero_pow two_ne_zero]]
      positivity
    · rw [Finset.sum_congr rfl fun h _ => by rw [k1, k1, hsub]]
      refine (sum_modal_sq_le P Q S _ fun i j => hM m hm m' hm' n (by omega) i j S).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · intro ε hε
    set ε₁ := ε / (2 * (c + 1)) with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    obtain ⟨M₁, hM₁⟩ := cauchyF ε₁ hε₁0
    obtain ⟨L₀, hL₀⟩ := tail ε₁ hε₁0
    refine ⟨max (max M₁ L₀) 1, fun m hm L hLM g hg S => ?_⟩
    have hL1 : 1 ≤ L := le_of_max_le_right hLM
    rcases g with _ | n
    · rw [Finset.sum_eq_zero fun h _ => by rw [k0 _ _ (hL m) h, k0 _ _ hL1 h, sub_self,
        norm_zero, zero_pow two_ne_zero]]
      positivity
    · rw [Finset.sum_congr rfl fun h _ => by rw [k1, k1, hsub]]
      have hn : n < N := by omega
      refine (sum_modal_sq_le P Q S _ (β := 2 * ε₁) fun i j => ?_).trans ?_
      · have split : ∀ h, ((if h ∈ hR (Lm m) then Rhm m n h else 0) -
            (if h ∈ hR L then fourierHat ω (R n) h else 0)) i j =
            (E m n h i j - fourierHat ω (R n) h i j) +
              (if h ∈ hR L then 0 else fourierHat ω (R n) h i j) := by
          intro h; rw [Matrix.sub_apply, Eij]; split_ifs <;> simp
        calc _ ≤ ∑ h ∈ S, (2 * ‖E m n h i j - fourierHat ω (R n) h i j‖ ^ 2 +
              2 * ‖(if h ∈ hR L then 0 else fourierHat ω (R n) h i j)‖ ^ 2) := by
              refine Finset.sum_le_sum fun h _ => ?_
              rw [split]
              have := norm_add_le (E m n h i j - fourierHat ω (R n) h i j)
                (if h ∈ hR L then 0 else fourierHat ω (R n) h i j)
              nlinarith [norm_nonneg (E m n h i j - fourierHat ω (R n) h i j),
                norm_nonneg (if h ∈ hR L then 0 else fourierHat ω (R n) h i j),
                norm_nonneg ((E m n h i j - fourierHat ω (R n) h i j) +
                  (if h ∈ hR L then 0 else fourierHat ω (R n) h i j)),
                sq_nonneg (‖E m n h i j - fourierHat ω (R n) h i j‖ -
                  ‖(if h ∈ hR L then 0 else fourierHat ω (R n) h i j)‖)]
          _ = 2 * ∑ h ∈ S, ‖E m n h i j - fourierHat ω (R n) h i j‖ ^ 2 +
              2 * ∑ h ∈ S with h ∉ hR L, ‖fourierHat ω (R n) h i j‖ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter]
              congr 2
              exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
          _ ≤ 2 * ε₁ ^ 2 + 2 * ε₁ ^ 2 := by
              gcongr
              · exact hM₁ m (le_of_max_le_left (le_of_max_le_left hm)) n hn i j S
              · exact hL₀ L (le_of_max_le_right (le_of_max_le_left hLM)) n hn i j S
          _ = (2 * ε₁) ^ 2 := by ring
      · refine pow_le_pow_left₀ (by positivity) ?_ 2
        have e : c * (2 * ε₁) = c * ε / (c + 1) := by rw [hε₁]; field_simp
        rw [e, div_le_iff₀ (by positivity)]
        nlinarith

/-! ## The recursion over all harmonics -/

/-- **Graded harmonic data over all harmonics**: as `GradedHarmonic.GData`, with kernels
`K g h` for every harmonic `h ∈ ℤ` and no harmonic order. -/
structure IData (Y : Type*) where
  /-- Half the pump frequency. -/
  ν : ℝ
  /-- The stable block. -/
  As : Matrix Y Y ℝ
  /-- The coefficient of `ε^{g+1} e^{j2hνt}` in modal coordinates, for every `h ∈ ℤ`. -/
  K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ

namespace IData

variable (G : IData Y)

/-- The truncation to the harmonics `|h| ≤ L`: the graded data `⟨ν, A_s, L, K⟩`. -/
def trunc (L : ℕ) : GData Y := ⟨G.ν, G.As, L, G.K⟩

/-- The harmonic data of the unmodulated part (`ν`, `A_s`). -/
def base : HData Y := ⟨G.ν, G.As, 0, 0, 0⟩

/-- The action of grade `g` over all harmonics: `∑'_h K_{g,h} c(m − 2h)`. -/
def lin (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑' h, G.K g h *ᵥ c (m - 2 * h)

/-- The forcing of order `n`: `∑_{g ≤ n} (lin_g c_{n−g})(m)`. -/
def drive (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑ g ∈ range (n + 1), G.lin g (c (n - g)) m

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

/-- **The graded harmonic coefficients over all harmonics**: `c₀ = c0`,
`c_{n+1}(m) = solve m (rhs_n(m))`. -/
def cG : ℕ → ℤ → Fin 2 ⊕ Y → ℂ
  | 0 => c0
  | n + 1 => fun m => G.base.solve m
      (G.rhsD (fun i => if _hi : i ≤ n then cG i else 0) n m)
termination_by n => n
decreasing_by omega

/-- The shift coefficients `a_j` over all harmonics. -/
def aG (j : ℕ) : ℂ := G.aD G.cG j

/-- The pump coefficients `b_j` over all harmonics. -/
def bG (j : ℕ) : ℂ := G.bD G.cG j

end IData

omit [DecidableEq Y] in
/-- The right-hand side of order `n + 1` depends only on the coefficients of order `≤ n`. -/
@[tmio T, powerlib_foundation] private theorem IData.rhsD_congr (G : IData Y)
    {c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {n : ℕ} (h : ∀ i ≤ n, c i = c' i) :
    G.rhsD c n = G.rhsD c' n := by
  have hd : ∀ k ≤ n, G.drive c k = G.drive c' k := fun k hk => by
    funext m; exact Finset.sum_congr rfl fun g _ => by rw [h (k - g) (by omega)]
  funext m
  rw [IData.rhsD, IData.rhsD, hd n le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rcases j with _ | j
  · simp [IData.aD, IData.bD]
  · simp only [IData.aD, IData.bD, hd j (by omega), h (n + 1 - (j + 1)) (by omega)]

/-- The recursion over all harmonics: `c₀ = c0`, `c_{n+1}(m) = solve m (rhs_n(m))`. -/
@[tmio T, powerlib_foundation] theorem IData.cG_zero_succ (G : IData Y) (n : ℕ) (m : ℤ) :
    G.cG 0 = c0 ∧ G.cG (n + 1) m = G.base.solve m (G.rhsD G.cG n m) := by
  refine ⟨by rw [IData.cG], ?_⟩
  rw [IData.cG]
  beta_reduce
  rw [G.rhsD_congr (c' := G.cG) fun i hi => by simp [hi]]

/-- **Tannery's theorem for one grade**: if the kernel of grade `g` is in `ℓ²`, the coefficients
`c_L` satisfy `(1 + |m|)‖c_L(m)‖ ≤ W` and converge pointwise to `c`, then the action of grade `g`
of the truncation `|h| ≤ L` on `c_L` tends to `∑'_h K_{g,h} c(m − 2h)`. -/
@[tmio T, powerlib_foundation] private theorem IData.lin_tendsto (G : IData Y) {g : ℕ}
    {κ W : ℝ} (hK : ∀ T : Finset ℤ, ∑ h ∈ T, ‖G.K g h‖ ^ 2 ≤ κ ^ 2)
    {c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {c' : ℤ → Fin 2 ⊕ Y → ℂ}
    (hW : ∀ L (m : ℤ), (1 + |(m : ℝ)|) * ‖c L m‖ ≤ W)
    (hc : ∀ m, Tendsto (fun L => c L m) atTop (𝓝 (c' m))) (m : ℤ) :
    Tendsto (fun L => (G.trunc L).linG g (c L) m) atTop (𝓝 (G.lin g c' m)) := by
  have hW0 : 0 ≤ W := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hW 0 0)
  obtain ⟨ζ, hζ0, hζ⟩ := exists_weight_bound
  set w : ℤ → ℝ := fun h => 1 / (1 + |((m - 2 * h : ℤ) : ℝ)|) with hw
  have hw0 : ∀ h, 0 ≤ w h := fun h => by positivity
  have hsK : Summable fun h => ‖G.K g h‖ ^ 2 :=
    summable_of_sum_le (fun h => by simp only [Pi.zero_apply]; positivity) hK
  have hsw : Summable fun h => w h ^ 2 := by
    refine summable_of_sum_le (c := ζ ^ 2) (fun h => by simp only [Pi.zero_apply]; positivity)
      fun T => ?_
    have hinj : Set.InjOn (fun h : ℤ => m - 2 * h) T := fun a _ b _ hab => by
      simp only at hab; omega
    calc ∑ h ∈ T, w h ^ 2 = ∑ k ∈ T.image (fun h => m - 2 * h), (1 / (1 + |(k : ℝ)|)) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ζ ^ 2 := hζ _
  have hbound : Summable fun h => ‖G.K g h‖ * (W * w h) := by
    refine Summable.of_nonneg_of_le (fun h => by have := hw0 h; positivity) (fun h => ?_)
      ((hsK.add (hsw.mul_left (W ^ 2))).div_const 2)
    nlinarith [sq_nonneg (‖G.K g h‖ - W * w h)]
  have e : ∀ L, (G.trunc L).linG g (c L) m =
      ∑' h, if h ∈ hR L then G.K g h *ᵥ c L (m - 2 * h) else 0 := by
    intro L
    rw [tsum_eq_sum (s := hR L) fun h hh => ite_eq_right hh]
    simp only [GData.linG, IData.trunc]
    exact Finset.sum_congr rfl fun h hh => (ite_eq_left hh).symm
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence hbound (fun h => ?_)
    (Eventually.of_forall fun L h => ?_)
  · refine Tendsto.congr' (eventually_atTop.2 ⟨h.natAbs, fun L hL => (ite_eq_left ?_).symm⟩) ?_
    · simp only [hR, Finset.mem_Icc]; omega
    · exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp (hc (m - 2 * h))
  · split_ifs
    · refine (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := hW L (m - 2 * h)
      simp only [hw]
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [norm_zero]; have := hw0 h; positivity

/-- **The truncations converge to the recursion over all harmonics.** Let `G` be graded data over
all harmonics with `ν ≠ 0` and kernels of the grades `g ≤ n` in `ℓ²`
(`∑_{h∈T} ‖K_{g,h}‖² ≤ κ²` for every finite `T`). Then along the truncations `G.trunc L`
(`|h| ≤ L`, `L → ∞`) every harmonic `cᵢ(m)`, `i ≤ n`, tends to `G.cG i m`, and every `a_j`, `b_j`,
`j ≤ n + 1`, tends to `G.aG j`, `G.bG j` (Tannery's theorem, with the uniform bounds of
`CoupledUnboundedCoeffs.cG_uniform`). -/
@[tmio T, powerlib_foundation] theorem IData.trunc_tendsto (G : IData Y) (hν : G.ν ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ)
    (hK : ∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖G.K g h‖ ^ 2 ≤ κ ^ 2) :
    (∀ i ≤ n, ∀ m, Tendsto (fun L => (G.trunc L).cG i m) atTop (𝓝 (G.cG i m))) ∧
    ∀ j ≤ n + 1, Tendsto (fun L => (G.trunc L).aG j) atTop (𝓝 (G.aG j)) ∧
      Tendsto (fun L => (G.trunc L).bG j) atTop (𝓝 (G.bG j)) := by
  obtain ⟨W, E, hW0, -, hb⟩ := cG_uniform hν G.As hκ n
  have hKL : ∀ L, ∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx (G.trunc L) g h‖ ^ 2 ≤ κ ^ 2 := by
    intro L g hg T
    calc ∑ h ∈ T, ‖kx (G.trunc L) g h‖ ^ 2 ≤ ∑ h ∈ T, ‖G.K g h‖ ^ 2 :=
          Finset.sum_le_sum fun h _ => by
            rw [kx]
            by_cases hh : h ∈ hR (G.trunc L).L
            · rw [ite_eq_left hh]; rfl
            · rw [ite_eq_right hh, norm_zero, zero_pow two_ne_zero]; positivity
      _ ≤ κ ^ 2 := hK g hg T
  have hW : ∀ L, ∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖(G.trunc L).cG i m‖ ≤ W :=
    fun L i hi m => (hb (G.trunc L) (G.trunc L) rfl rfl rfl rfl (hKL L) (hKL L) (0 : ℝ) le_rfl
      (fun g _ T => by simp) i hi m).1
  have hdrive : ∀ k ≤ n, (∀ i ≤ k, ∀ m,
      Tendsto (fun L => (G.trunc L).cG i m) atTop (𝓝 (G.cG i m))) → ∀ m,
      Tendsto (fun L => (G.trunc L).drive (G.trunc L).cG k m) atTop (𝓝 (G.drive G.cG k m)) := by
    intro k hk hc m
    simp only [GData.drive, IData.drive]
    refine tendsto_finsetSum _ fun g hg => ?_
    have hg' := Finset.mem_range.1 hg
    exact G.lin_tendsto (hK g (by omega)) (fun L m => hW L (k - g) (by omega) m)
      (hc (k - g) (by omega)) m
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → Fin 2 ⊕ Y → ℂ) :=
    continuous_pi fun i => continuous_star.comp (continuous_apply _)
  have hbase : ∀ L, (G.trunc L).base = G.base := fun L => rfl
  have hc : ∀ i ≤ n, ∀ m, Tendsto (fun L => (G.trunc L).cG i m) atTop (𝓝 (G.cG i m)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi m
      rcases i with _ | k
      · simp only [GData.cG_zero, (G.cG_zero_succ 0 0).1]
        exact tendsto_const_nhds
      · have ih' : ∀ i ≤ k, ∀ m, Tendsto (fun L => (G.trunc L).cG i m) atTop
            (𝓝 (G.cG i m)) := fun i hi' => ih i (by omega) (by omega)
        simp only [GData.cG_succ, (G.cG_zero_succ k m).2, hbase]
        refine ((continuous_solve G.base m).tendsto _).comp ?_
        simp only [GData.rhsG, GData.rhsD, IData.rhsD, Finset.sum_range_succ' _ (k + 1),
          GData.aD, GData.bD, IData.aD, IData.bD, zero_smul, add_zero]
        refine (hdrive k (by omega) ih' m).sub (tendsto_finsetSum _ fun j hj => ?_)
        have hj' := Finset.mem_range.1 hj
        have hd := fun r => hdrive j (by omega) (fun i hi => ih' i (by omega)) r
        exact ((tendsto_pi_nhds.1 (hd 1) _).smul (ih' _ (by omega) m)).add
          ((tendsto_pi_nhds.1 (hd (-1)) _).smul ((hcj.tendsto _).comp (ih' _ (by omega) (-m))))
  refine ⟨hc, fun j hj => ?_⟩
  rcases j with _ | k
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD, IData.aG, IData.bG, IData.aD, IData.bD]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD, IData.aG, IData.bG, IData.aD, IData.bD]
    have hd := hdrive k (by omega) fun i hi => hc i (by omega)
    exact ⟨tendsto_pi_nhds.1 (hd 1) _, tendsto_pi_nhds.1 (hd (-1)) _⟩

/-- **The coupled block core over all harmonics**: `CoupledAllOrders.physCoupledN` without
truncation. Grade `0` is the modulated core, grade `n + 1` the modal remainder harmonics
`modU Q R̂_{n,h} P modV` for every `h ∈ ℤ`; its truncation to `|h| ≤ L` is `physCoupledN … L R̂`. -/
def physCoupledI (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (ω : ℝ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) : IData Y :=
  ⟨ω / 2, As, fun g h => if g = 0 then grade0 (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
    P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) h else
      modU * (Q.map (algebraMap ℝ ℂ) * Rh (g - 1) h * P.map (algebraMap ℝ ℂ)) * modV⟩

/-- **Unbounded harmonic order: every coefficient converges, with explicit limits.** Let
`Rᵐₙ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}` (`Lₘ ≥ 1`, unbounded allowed) approximate the first
`N` remainder grades `Rₙ` (`n < N`): bounded on `[0, T]`, `T = 2π/ω`, and convergent pointwise
there to `Rₙ(t)`. Then for every `j ≤ N + 1`, `a_j(Gₘ)` and `b_j(Gₘ)` of
`Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` (any higher grades) converge to `a_j`, `b_j` of the
recursion over all harmonics `physCoupledI … R̂` (`IData.aG`, `IData.bG`: the finite harmonic sums
replaced by `∑'_{h∈ℤ}`) with the Fourier coefficients `R̂_{n,h} = fourierHat ω Rₙ h` of the
limits; so do `a_j`, `b_j` of the Fourier truncations `physCoupledN … L R̂` as `L → ∞`. The
limits depend only on the limit remainders, not on the approximants (`kernels_l2`,
`CoupledUnboundedCoeffs.coeffs_uniform`, `IData.trunc_tendsto`). In particular `Im a_j(Gₘ)` and
`b_j(Gₘ)` converge for every `j`. -/
@[tmio T, powerlib_foundation] theorem coupled_unbounded_tendsto [DecidableEq X] {ω : ℝ}
    (hω : 0 < ω) (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {N : ℕ} (R : ℕ → ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ}
    (hL : ∀ m, 1 ≤ Lm m) {Rm : ℕ → ℕ → ℝ → Matrix X X ℝ} {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m, ∀ n < N, ∀ t, (Rm m n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m n h)
    {B : ℝ} (hb : ∀ m, ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m n t‖ ≤ B)
    (hl : ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun m => Rm m n t) atTop (𝓝 (R n t))) :
    ∀ j ≤ N + 1,
      Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).aG j) atTop
        (𝓝 ((physCoupledI P Q As ω A0' A1 fun n => fourierHat ω (R n)).aG j)) ∧
      Tendsto (fun L => (physCoupledN P Q As ω A0' A1 L fun n => fourierHat ω (R n)).aG j)
        atTop (𝓝 ((physCoupledI P Q As ω A0' A1 fun n => fourierHat ω (R n)).aG j)) ∧
      Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).bG j) atTop
        (𝓝 ((physCoupledI P Q As ω A0' A1 fun n => fourierHat ω (R n)).bG j)) ∧
      Tendsto (fun L => (physCoupledN P Q As ω A0' A1 L fun n => fourierHat ω (R n)).bG j)
        atTop (𝓝 ((physCoupledI P Q As ω A0' A1 fun n => fourierHat ω (R n)).bG j)) := by
  intro j hj
  obtain ⟨κ, hκ, hKG, hKF, -, hD⟩ := kernels_l2 hω P Q As A0' A1 R hL hRhm hb hl
  obtain ⟨C, hC0, hC⟩ := coeffs_uniform (ν := ω / 2) (by positivity) As hκ N
  set G := fun m => physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m) with hG
  set F := fun L => physCoupledN P Q As ω A0' A1 L fun n => fourierHat ω (R n) with hF
  have key : ∀ f : GData Y → ℂ, (∀ m L δ, 1 ≤ L → 0 ≤ δ → (∀ g ≤ N, ∀ S : Finset ℤ,
      ∑ h ∈ S, ‖kx (G m) g h - kx (F L) g h‖ ^ 2 ≤ δ ^ 2) → ‖f (G m) - f (F L)‖ ≤ C * δ) →
      ∃ a, Tendsto (fun m => f (G m)) atTop (𝓝 a) ∧ Tendsto (fun L => f (F L)) atTop (𝓝 a) := by
    intro f hf
    have small : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ L ≥ M, ‖f (G m) - f (F L)‖ ≤ C * (ε / (2 * (C + 1))) := by
      intro ε hε
      obtain ⟨M, hM⟩ := hD (ε / (2 * (C + 1))) (by positivity)
      exact ⟨max M 1, fun m hm L hLM => hf m L _ (le_of_max_le_right hLM) (by positivity)
        (hM m (le_of_max_le_left hm) L (le_of_max_le_left hLM))⟩
    have hlt : ∀ ε > 0, 2 * (C * (ε / (2 * (C + 1)))) < ε := by
      intro ε hε
      have e : 2 * (C * (ε / (2 * (C + 1)))) = C * ε / (C + 1) := by field_simp
      rw [e, div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun L => f (F L)) atTop (𝓝 a) := by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      obtain ⟨M, hM⟩ := small ε hε
      refine ⟨M, fun L hL L' hL' => ?_⟩
      rw [dist_eq_norm]
      calc ‖f (F L) - f (F L')‖ ≤ ‖f (G M) - f (F L)‖ + ‖f (G M) - f (F L')‖ := by
            rw [← norm_neg (f (G M) - f (F L))]
            exact (norm_add_le _ _).trans_eq' (by congr 1; ring)
        _ ≤ C * (ε / (2 * (C + 1))) + C * (ε / (2 * (C + 1))) :=
            add_le_add (hM M le_rfl L hL) (hM M le_rfl L' hL')
        _ < ε := by linarith [hlt ε hε]
    refine ⟨a, Metric.tendsto_atTop.2 fun ε hε => ?_, ha⟩
    obtain ⟨M, hM⟩ := small ε hε
    refine ⟨M, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f (G m) - a‖ ≤ C * (ε / (2 * (C + 1))) :=
      le_of_tendsto ((tendsto_const_nhds.sub ha).norm)
        (eventually_atTop.2 ⟨M, fun L hL => hM m hm L hL⟩)
    have := hlt ε hε
    have : 0 ≤ C * (ε / (2 * (C + 1))) := by positivity
    linarith
  have hGF : ∀ m L δ, 1 ≤ L → 0 ≤ δ → (∀ g ≤ N, ∀ S : Finset ℤ,
      ∑ h ∈ S, ‖kx (G m) g h - kx (F L) g h‖ ^ 2 ≤ δ ^ 2) → _ := fun m L δ hL1 hδ hDδ =>
    hC (G m) (F L) rfl rfl rfl rfl (hKG m) (hKF L hL1) δ hδ hDδ j hj
  obtain ⟨a, ha1, ha2⟩ := key (fun H => H.aG j) fun m L δ hL1 hδ hDδ =>
    (hGF m L δ hL1 hδ hDδ).2.2.1
  obtain ⟨b, hb1, hb2⟩ := key (fun H => H.bG j) fun m L δ hL1 hδ hDδ =>
    (hGF m L δ hL1 hδ hDδ).2.2.2.2.2
  -- the limits: the recursion over all harmonics
  set GI := physCoupledI P Q As ω A0' A1 fun n => fourierHat ω (R n) with hGI
  have htr : ∀ L, GI.trunc L = F L := fun L => rfl
  have hKI : ∀ g ≤ N, ∀ T : Finset ℤ, ∑ h ∈ T, ‖GI.K g h‖ ^ 2 ≤ κ ^ 2 := by
    intro g hg T
    have hT : T ⊆ hR (max 1 (T.sup Int.natAbs)) :=
      (subset_hR T).trans (hR_mono (le_max_right _ _))
    calc ∑ h ∈ T, ‖GI.K g h‖ ^ 2 = ∑ h ∈ T, ‖kx (F (max 1 (T.sup Int.natAbs))) g h‖ ^ 2 :=
          Finset.sum_congr rfl fun h hh => by
            show _ = ‖(if h ∈ hR (max 1 (T.sup Int.natAbs)) then GI.K g h else 0)‖ ^ 2
            rw [ite_eq_left (hT hh)]
      _ ≤ κ ^ 2 := hKF _ (le_max_left _ _) g hg T
  obtain ⟨-, hI⟩ := GI.trunc_tendsto (by simp only [hGI, physCoupledI]; positivity) hκ N hKI
  have ea : a = GI.aG j := tendsto_nhds_unique ha2 (by simpa only [htr] using (hI j hj).1)
  have eb : b = GI.bG j := tendsto_nhds_unique hb2 (by simpa only [htr] using (hI j hj).2)
  rw [← ea, ← eb]
  exact ⟨ha1, ha2, hb1, hb2⟩

end powerlib.ParametricResonance.CoupledUnboundedLimits
