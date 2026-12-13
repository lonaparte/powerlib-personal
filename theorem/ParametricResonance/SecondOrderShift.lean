import theorem.Dynamics.Calculus
import theorem.ParametricResonance.TwoToOneAveraging

/-! # The second-order shift `s₂`: near-identity transformation of the modal pump system

The five-types document measures the second-order correction of the tongue tip by
`χ = ε₁² Re s₂/σ`, with `s₂` computed by `frame.py` `analyse_pair` in modal coordinates. This
module defines `s₂` for any modal data and proves what it is: the diagonal of the period mean of
the second-order coefficient of the system obtained from `ẋ = (Λ + ε(Ã e^{jωt} + B̃ e^{−jωt})/2) x`
by the near-identity transformation `x = (I + εW(t)) y` that removes every non-resonant
first-order coupling. The transformation is exact (no truncation), periodic, and maps Floquet
solutions to Floquet solutions with the same multiplier.

Model boundary.
* Modal form: `Λ = diag λ` on any finite `ι`, arbitrary complex `Ã`, `B̃`, `ω ≠ 0`, a resonance set
  `res ⊆ ι × ι` of `e^{jωt}` couplings (the `e^{−jωt}` resonances are its transpose); non-resonance
  `jω − λ_i + λ_j ≠ 0` off `res` and `−jω − λ_i + λ_j ≠ 0` off its transpose. For a variational
  matrix `A₀ + ε Re{A₁ e^{jωt}}` with `L A₀ R = Λ`, `L R = I` this is `modal_modReal`. A detuning
  `εA₀'` and the `ε²` remainder `R_ε(t)` of `BlockAveraging.physJ` are not part of the system.
  They add `εA'`, `A' = L A₀' R`, to the first-order coefficient and, on the diagonal of the
  second-order coefficient, `δ(m) = Σ_{λ_k ≠ λ_m} A'_mk A'_km/(λ_m − λ_k)` and the mean of the
  projected `ε²` term (`SecondOrderAveraging.pump_Nhat_diag`).
* Proved: the homological equations, the exact transformed system (`nearId_identity`), its
  second-order coefficient `N₂(t) = N̄₂ + e^{2jωt}N₊ + e^{−2jωt}N₋` (`second_fourier`) with
  `N̄₂_mm = s₂(m)` (`meanSecond_diag`), invertibility of `I + εW` for small `ε` and the transfer of
  Floquet solutions (`floquet_transfer`).
* The step to the Floquet multipliers is in `SecondOrderAveraging`: the second periodic
  transformation `I + ε²V(t)` removing the harmonics `±2ω` of `N₂` and the non-secular entries of
  `N̄₂`, the constant couplings `εM̂ + ε²N̂` in the frame `e^{tΛ}` with `N̂_mm = s₂(m)` for this
  system and the exact-resonance set (`pump_Nhat_diag_mathieu`), the monodromy to `O(ε³)`
  (`monodromy_second`), and Floquet stability and instability at a cluster (`modal_stable2`,
  `modal_unstable2`); at a tongue tip in `SecondOrderTip` (`tip_stable2`, `tip_unstable2`,
  `tip_threshold`, uniformly in `σ₂`: `tip_threshold_unif`). A simple non-resonant mode keeps a
  multiplier within `O(ε³)` of `e^{T(λ_m + ε²s₂(m))}` for this system (`SecondOrderSimple`,
  `simple_mode_mathieu`); the forced-orbit data `A'`, `N` come from `SecondOrderOrbit`.
* Numerical evidence of the source, not provable here: the values `χ = 0.272` (dVOC D),
  `ε = 4.02°` against Floquet `4.06°`, and the `χ` column of `tab:principal`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`), §2 conclusion 4, §5 step 2; `gfm5_scripts/frame.py` `analyse_pair` (the
loop "second-order shift (A1 part)").

Results.
* `s2` — the second-order shift of `frame.py` for a resonance set `res`.
* `genP`, `genM`, `resP`, `resM`, `harmonic`, `nearId`, `meanSecond` — the generator, the resonant
  parts, the harmonic matrices and the mean second-order coefficient.
* `gen`, `resPart`, `homological` — the generator and kept part of one harmonic of any complex
  frequency and its homological equation (used by `SecondOrderAveraging` for every harmonic);
  `genP_eq`, `genM_eq`, `resP_eq`, `resM_eq` — `genP`, `genM`, `resP`, `resM` are its instances.
* `homological_plus`, `homological_minus` — the homological equations of the generator.
* `nearId_identity` — the exact transformed system.
* `second_fourier`, `meanSecond_diag` — `N₂` has the harmonics `0`, `±2ω` and `N̄₂_mm = s₂(m)`.
* `isUnit_nearId`, `floquet_transfer` — the transformation is invertible for small `ε` and maps
  Floquet solutions to Floquet solutions with the same multiplier.
* `modal_modReal` — `L Re{A₁ e^{jωt}} R = (Ã e^{jωt} + B̃ e^{−jωt})/2`.

Corrections.
* None in the formula: `frame.py`'s `s₂` is `N̄₂_mm` (`meanSecond_diag`). Precision added:
  (i) `frame.py` lists the excluded triples `(m, k, ±1)` separately; its sets for the sum and the
  difference resonance are of the form used here (`(m, k, −1)` excluded exactly when
  `(k, m, +1)` is). (ii) The derivation needs every exact resonance `λ_i − λ_j = ±jω` in `res`;
  near resonances of other pairs are kept and make `W` and `s₂` large. (iii) `s₂` is the `A₁`
  part, as the script's comment says: for the variational matrix of a forced orbit the
  second-order coefficient also contains the mean of the projected `ε²` remainder (`physJ`) and
  the shift `δ(m)` of the detuning, which `χ` omits (`SecondOrderAveraging.pump_Nhat_diag`; they
  vanish for a Mathieu-type variational matrix, `pump_Nhat_diag_mathieu`).

Family and connection conclusions.
None: generic statements about a modulated linear system in modal coordinates; no model family.
-/

noncomputable section
namespace powerlib.ParametricResonance.SecondOrderShift

open Matrix Complex ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The second-order shift** of `frame.py` `analyse_pair` for the mode `m`:
`s₂ = Σ_k [Ã_mk B̃_km/(4(λ_m − λ_k − jω)) + B̃_mk Ã_km/(4(λ_m − λ_k + jω))]`, the first term
dropped when `(m, k) ∈ res` (the `+` resonance `(m, k, +1)`), the second when `(k, m) ∈ res` (the
`−` resonance `(m, k, −1)`). Here `Ã = L A₁ R`, `B̃ = L Ā₁ R` and `res` is the set of pairs
`(i, j)` whose `e^{jωt}` coupling is resonant. -/
def s2 (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ) (ω : ℝ) (res : Finset (ι × ι)) (m : ι) : ℂ :=
  ∑ k, ((if (m, k) ∈ res then 0 else At m k * Bt k m / (4 * (lam m - lam k - ω * I))) +
    (if (k, m) ∈ res then 0 else Bt m k * At k m / (4 * (lam m - lam k + ω * I))))

/-- The `e^{jωt}` part of the near-identity generator:
`W₊_ij = Ã_ij/(2(jω − λ_i + λ_j))` off `res`, `0` on `res`. -/
def genP (lam : ι → ℂ) (At : Matrix ι ι ℂ) (ω : ℝ) (res : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (i, j) ∈ res then 0 else At i j / (2 * (ω * I - lam i + lam j))

/-- The `e^{−jωt}` part of the near-identity generator:
`W₋_ij = B̃_ij/(2(−jω − λ_i + λ_j))` unless `(j, i) ∈ res`, `0` otherwise. -/
def genM (lam : ι → ℂ) (Bt : Matrix ι ι ℂ) (ω : ℝ) (res : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (j, i) ∈ res then 0 else Bt i j / (2 * (-(ω * I) - lam i + lam j))

/-- The resonant `e^{jωt}` part `R₊`: `Ã_ij/2` on `res`, `0` off it. -/
def resP (At : Matrix ι ι ℂ) (res : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (i, j) ∈ res then At i j / 2 else 0

/-- The resonant `e^{−jωt}` part `R₋`: `B̃_ij/2` for `(j, i) ∈ res`, `0` otherwise. -/
def resM (Bt : Matrix ι ι ℂ) (res : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (j, i) ∈ res then Bt i j / 2 else 0

/-- The matrix `e^{jωt} P + e^{−jωt} Q`. -/
def harmonic (P Q : Matrix ι ι ℂ) (ω t : ℝ) : Matrix ι ι ℂ :=
  cexp ((ω * t : ℝ) * I) • P + cexp (-((ω * t : ℝ) * I)) • Q

/-- **The generator of one harmonic** of complex frequency `ν`: `G_ij = A_ij/(ν − λ_i + λ_j)` off
the kept set `S`, `0` on `S`. `genP` and `genM` are its instances `ν = ±jω` (`genP_eq`,
`genM_eq`); `SecondOrderAveraging` uses it for every harmonic of both transformations. -/
def gen (lam : ι → ℂ) (A : Matrix ι ι ℂ) (ν : ℂ) (S : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (i, j) ∈ S then 0 else A i j / (ν - lam i + lam j)

/-- The kept part of one harmonic: `A_ij` on `S`, `0` off it (`resP`, `resM` are instances). -/
def resPart (A : Matrix ι ι ℂ) (S : Finset (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (i, j) ∈ S then A i j else 0

/-- **Homological equation of one harmonic.** If `ν − λ_i + λ_j ≠ 0` off `S`, then
`Λ G − G Λ + A − ν G` is the kept part of `A`: the generator removes every coupling of frequency
`ν` outside `S` from `(d/dt − Λ)`-conjugation. -/
@[tmio T, powerlib_foundation] theorem homological {lam : ι → ℂ} {A : Matrix ι ι ℂ} {ν : ℂ}
    {S : Finset (ι × ι)} (h : ∀ i j, (i, j) ∉ S → ν - lam i + lam j ≠ 0) :
    diagonal lam * gen lam A ν S - gen lam A ν S * diagonal lam + A - ν • gen lam A ν S =
      resPart A S := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, gen, resPart, of_apply]
  by_cases hS : (i, j) ∈ S
  · simp [hS]
  · simp only [hS, ite_false]
    have := h i j hS
    field_simp
    ring

omit [Fintype ι] in
/-- `genP` is `gen` at `ν = jω` with the amplitude `Ã/2`. -/
@[tmio T, powerlib_foundation] theorem genP_eq (lam : ι → ℂ) (At : Matrix ι ι ℂ) (ω : ℝ)
    (res : Finset (ι × ι)) : genP lam At ω res = gen lam ((1 / 2 : ℂ) • At) ((ω : ℂ) * I) res := by
  ext i j
  simp only [genP, gen, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rw [mul_comm (2 : ℂ), ← div_div]; ring

omit [Fintype ι] in
/-- `resP` is `resPart` of `Ã/2`. -/
@[tmio T, powerlib_foundation] theorem resP_eq (At : Matrix ι ι ℂ) (res : Finset (ι × ι)) :
    resP At res = resPart ((1 / 2 : ℂ) • At) res := by
  ext i j
  simp only [resP, resPart, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

omit [Fintype ι] [DecidableEq ι] in
@[tmio T, powerlib_foundation] private theorem mem_swap {res : Finset (ι × ι)} {i j : ι} :
    (i, j) ∈ res.map (Equiv.prodComm ι ι).toEmbedding ↔ (j, i) ∈ res := by
  rw [Finset.mem_map_equiv]; rfl

omit [Fintype ι] in
/-- `genM` is `gen` at `ν = −jω` with the amplitude `B̃/2` and the transposed set. -/
@[tmio T, powerlib_foundation] theorem genM_eq (lam : ι → ℂ) (Bt : Matrix ι ι ℂ) (ω : ℝ)
    (res : Finset (ι × ι)) : genM lam Bt ω res =
      gen lam ((1 / 2 : ℂ) • Bt) (-((ω : ℂ) * I)) (res.map (Equiv.prodComm ι ι).toEmbedding) := by
  ext i j
  simp only [genM, gen, of_apply, Matrix.smul_apply, smul_eq_mul, mem_swap]
  split_ifs
  · rfl
  · rw [mul_comm (2 : ℂ), ← div_div]; ring

omit [Fintype ι] in
/-- `resM` is `resPart` of `B̃/2` on the transposed set. -/
@[tmio T, powerlib_foundation] theorem resM_eq (Bt : Matrix ι ι ℂ) (res : Finset (ι × ι)) :
    resM Bt res = resPart ((1 / 2 : ℂ) • Bt) (res.map (Equiv.prodComm ι ι).toEmbedding) := by
  ext i j
  simp only [resM, resPart, of_apply, Matrix.smul_apply, smul_eq_mul, mem_swap]
  split_ifs <;> ring

/-- **Homological equation, `e^{jωt}` part.** If `jω − λ_i + λ_j ≠ 0` off `res`, then
`Λ W₊ − W₊ Λ + Ã/2 − jω W₊ = R₊`: the generator removes every non-resonant `e^{jωt}` coupling
(`homological` at `ν = jω`). -/
@[tmio T, powerlib_foundation] theorem homological_plus {lam : ι → ℂ} {At : Matrix ι ι ℂ} {ω : ℝ}
    {res : Finset (ι × ι)} (hp : ∀ i j, (i, j) ∉ res → (ω : ℂ) * I - lam i + lam j ≠ 0) :
    diagonal lam * genP lam At ω res - genP lam At ω res * diagonal lam + (1 / 2 : ℂ) • At -
      ((ω : ℂ) * I) • genP lam At ω res = resP At res := by
  rw [genP_eq, resP_eq]
  exact homological hp

/-- **Homological equation, `e^{−jωt}` part.** If `−jω − λ_i + λ_j ≠ 0` whenever
`(j, i) ∉ res`, then `Λ W₋ − W₋ Λ + B̃/2 + jω W₋ = R₋` (`homological` at `ν = −jω`). -/
@[tmio T, powerlib_foundation] theorem homological_minus {lam : ι → ℂ} {Bt : Matrix ι ι ℂ}
    {ω : ℝ} {res : Finset (ι × ι)}
    (hm : ∀ i j, (j, i) ∉ res → -((ω : ℂ) * I) - lam i + lam j ≠ 0) :
    diagonal lam * genM lam Bt ω res - genM lam Bt ω res * diagonal lam + (1 / 2 : ℂ) • Bt +
      ((ω : ℂ) * I) • genM lam Bt ω res = resM Bt res := by
  rw [genM_eq, resM_eq, ← sub_neg_eq_add, ← neg_smul]
  exact homological fun i j h => hm i j (mt mem_swap.2 h)

/-- **The near-identity transformation, exact.** With `M(t) = (Ã e^{jωt} + B̃ e^{−jωt})/2`,
the generator `W(t)`, its derivative `Ẇ(t) = jω e^{jωt} W₊ − jω e^{−jωt} W₋` and the resonant part
`M_res(t) = e^{jωt} R₊ + e^{−jωt} R₋`, for every `ε` and `t`:
`(Λ + εM)(I + εW) − εẆ = (I + εW)(Λ + εM_res) + ε²(M W − W M_res)`. So `x = (I + εW) y` turns
`ẋ = (Λ + εM) x` into `ẏ = (Λ + εM_res + ε²(I + εW)⁻¹(M W − W M_res)) y`. -/
@[tmio T, powerlib_foundation] theorem nearId_identity {lam : ι → ℂ} {At Bt : Matrix ι ι ℂ}
    {ω : ℝ} {res : Finset (ι × ι)}
    (hp : ∀ i j, (i, j) ∉ res → (ω : ℂ) * I - lam i + lam j ≠ 0)
    (hm : ∀ i j, (j, i) ∉ res → -((ω : ℂ) * I) - lam i + lam j ≠ 0) (ε : ℂ) (t : ℝ) :
    (diagonal lam + ε • harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t) *
        (1 + ε • harmonic (genP lam At ω res) (genM lam Bt ω res) ω t) -
      ε • harmonic (((ω : ℂ) * I) • genP lam At ω res) (-(((ω : ℂ) * I) • genM lam Bt ω res)) ω t
      = (1 + ε • harmonic (genP lam At ω res) (genM lam Bt ω res) ω t) *
          (diagonal lam + ε • harmonic (resP At res) (resM Bt res) ω t) +
        ε ^ 2 • (harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t *
            harmonic (genP lam At ω res) (genM lam Bt ω res) ω t -
          harmonic (genP lam At ω res) (genM lam Bt ω res) ω t *
            harmonic (resP At res) (resM Bt res) ω t) := by
  set W := harmonic (genP lam At ω res) (genM lam Bt ω res) ω t
  set M := harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t
  have key : diagonal lam * W - W * diagonal lam + M -
      harmonic (((ω : ℂ) * I) • genP lam At ω res) (-(((ω : ℂ) * I) • genM lam Bt ω res)) ω t =
      harmonic (resP At res) (resM Bt res) ω t := by
    rw [← homological_plus hp, ← homological_minus hm]
    simp only [W, M, harmonic, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_sub, smul_neg]
    abel
  rw [← key]
  simp only [mul_add, add_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul, mul_one, pow_two]
  abel

/-- The mean `N̄₂ = (Ã W₋ + B̃ W₊)/2 − (W₊ R₋ + W₋ R₊)` of the second-order coefficient
`N₂ = M W − W M_res` of the transformed system (`second_fourier`). -/
def meanSecond (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ) (ω : ℝ) (res : Finset (ι × ι)) :
    Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • At * genM lam Bt ω res + (1 / 2 : ℂ) • Bt * genP lam At ω res -
    (genP lam At ω res * resM Bt res + genM lam Bt ω res * resP At res)

/-- **`s₂` is the diagonal of the mean second-order coefficient.** `N̄₂_mm = s₂(m)` for every
`m`: the terms `W₊ R₋` and `W₋ R₊` vanish on the diagonal (a pair is either resonant or
transformed away), and `(Ã W₋ + B̃ W₊)_mm/2` is the sum of `frame.py`. -/
@[tmio T, powerlib_foundation] theorem meanSecond_diag (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    (ω : ℝ) (res : Finset (ι × ι)) (m : ι) :
    meanSecond lam At Bt ω res m m = s2 lam At Bt ω res m := by
  simp only [meanSecond, s2, Matrix.sub_apply, Matrix.add_apply, mul_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [genP, genM, resP, resM, of_apply]
  have e1 : (2 : ℂ) * (-((ω : ℂ) * I) - lam k + lam m) = 2 * (lam m - lam k - ω * I) := by ring
  have e2 : (2 : ℂ) * ((ω : ℂ) * I - lam k + lam m) = 2 * (lam m - lam k + ω * I) := by ring
  rw [e1, e2]
  by_cases h1 : (m, k) ∈ res <;> by_cases h2 : (k, m) ∈ res <;>
    simp only [h1, h2, ite_true, ite_false, div_eq_mul_inv, mul_inv, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add] <;> ring

/-- **The second-order coefficient has only the harmonics `0`, `±2ω`.**
`M W − W M_res = N̄₂ + e^{2jωt}(Ã W₊/2 − W₊ R₊) + e^{−2jωt}(B̃ W₋/2 − W₋ R₋)`; its period mean is
`N̄₂` (`meanSecond`). -/
@[tmio T, powerlib_foundation] theorem second_fourier (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    (ω : ℝ) (res : Finset (ι × ι)) (t : ℝ) :
    harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t *
          harmonic (genP lam At ω res) (genM lam Bt ω res) ω t -
        harmonic (genP lam At ω res) (genM lam Bt ω res) ω t *
          harmonic (resP At res) (resM Bt res) ω t =
      meanSecond lam At Bt ω res + harmonic ((1 / 2 : ℂ) • At * genP lam At ω res -
          genP lam At ω res * resP At res)
        ((1 / 2 : ℂ) • Bt * genM lam Bt ω res - genM lam Bt ω res * resM Bt res) (2 * ω) t := by
  have hef : cexp ((ω * t : ℝ) * I) * cexp (-((ω * t : ℝ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hee : cexp ((2 * ω * t : ℝ) * I) = cexp ((ω * t : ℝ) * I) * cexp ((ω * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hff : cexp (-((2 * ω * t : ℝ) * I)) =
      cexp (-((ω * t : ℝ) * I)) * cexp (-((ω * t : ℝ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [harmonic, meanSecond, hee, hff, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) hef • ((1 / 2 : ℂ) • (At * genM lam Bt ω res) +
    (1 / 2 : ℂ) • (Bt * genP lam At ω res) -
      (genP lam At ω res * resM Bt res + genM lam Bt ω res * resP At res))

/-- The near-identity generator `W(t) = e^{jωt} W₊ + e^{−jωt} W₋`. -/
def nearId (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ) (ω : ℝ) (res : Finset (ι × ι)) (t : ℝ) :
    Matrix ι ι ℂ :=
  harmonic (genP lam At ω res) (genM lam Bt ω res) ω t

open scoped Matrix.Norms.Operator in
/-- `I + ε(e^{jωt} P + e^{−jωt} Q)` is invertible for every `t` once `|ε|` is small. -/
@[tmio T, powerlib_foundation] theorem isUnit_nearId (P Q : Matrix ι ι ℂ) (ω : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℂ, ‖ε‖ < ε₀ → ∀ t, IsUnit (1 + ε • harmonic P Q ω t) := by
  refine ⟨1 / (‖P‖ + ‖Q‖ + 1), by positivity, fun ε hε t => ?_⟩
  have hb : ‖harmonic P Q ω t‖ ≤ ‖P‖ + ‖Q‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, ← neg_mul, ← ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hn : ‖-(ε • harmonic P Q ω t)‖ < 1 := by
    rw [norm_neg, norm_smul]
    rw [lt_div_iff₀ (by positivity)] at hε
    calc ‖ε‖ * ‖harmonic P Q ω t‖ ≤ ‖ε‖ * (‖P‖ + ‖Q‖) := by gcongr
      _ < 1 := by nlinarith [norm_nonneg ε, norm_nonneg P, norm_nonneg Q]
  simpa [sub_neg_eq_add] using (Units.oneSub _ hn).isUnit

/-- **Floquet transfer.** If `I + εW(t)` is invertible for all `t` (`isUnit_nearId`), every
solution `y` of the transformed system `ẏ = (Λ + εM_res + ε²(I + εW)⁻¹(M W − W M_res)) y` gives the
solution `x = (I + εW) y` of `ẋ = (Λ + εM) x`, and a Floquet solution `y(t + T) = μ y(t)`
(`T = 2π/ω`) gives a Floquet solution `x(t + T) = μ x(t)` with the same multiplier: the
`T`-periodic transformation conjugates the two monodromies. -/
@[tmio T, powerlib_foundation] theorem floquet_transfer {lam : ι → ℂ} {At Bt : Matrix ι ι ℂ}
    {ω : ℝ} (hω : ω ≠ 0) {res : Finset (ι × ι)}
    (hp : ∀ i j, (i, j) ∉ res → (ω : ℂ) * I - lam i + lam j ≠ 0)
    (hm : ∀ i j, (j, i) ∉ res → -((ω : ℂ) * I) - lam i + lam j ≠ 0) {ε : ℂ}
    (hW : ∀ t, IsUnit (1 + ε • nearId lam At Bt ω res t).det) {Y : ℝ → ι → ℂ}
    (hY : ∀ t, HasDerivAt Y ((diagonal lam + ε • harmonic (resP At res) (resM Bt res) ω t +
      ε ^ 2 • ((1 + ε • nearId lam At Bt ω res t)⁻¹ *
        (harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t * nearId lam At Bt ω res t -
          nearId lam At Bt ω res t * harmonic (resP At res) (resM Bt res) ω t))) *ᵥ Y t) t) :
    (∀ t, HasDerivAt (fun s => (1 + ε • nearId lam At Bt ω res s) *ᵥ Y s)
      ((diagonal lam + ε • harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t) *ᵥ
        ((1 + ε • nearId lam At Bt ω res t) *ᵥ Y t)) t) ∧
    ∀ μ : ℂ, (∀ t, Y (t + 2 * Real.pi / ω) = μ • Y t) →
      ∀ t, (1 + ε • nearId lam At Bt ω res (t + 2 * Real.pi / ω)) *ᵥ Y (t + 2 * Real.pi / ω) =
        μ • ((1 + ε • nearId lam At Bt ω res t) *ᵥ Y t) := by
  refine ⟨fun t => ?_, fun μ hμ t => ?_⟩
  · set G : Matrix ι ι ℂ := diagonal lam + ε • harmonic (resP At res) (resM Bt res) ω t +
      ε ^ 2 • ((1 + ε • nearId lam At Bt ω res t)⁻¹ *
        (harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t * nearId lam At Bt ω res t -
          nearId lam At Bt ω res t * harmonic (resP At res) (resM Bt res) ω t)) with hG
    have hfun : (fun s => (1 + ε • nearId lam At Bt ω res s) *ᵥ Y s) = fun s =>
        Y s + ε • (cexp ((ω * s : ℝ) * I) • (genP lam At ω res *ᵥ Y s) +
          cexp (-((ω * s : ℝ) * I)) • (genM lam Bt ω res *ᵥ Y s)) := by
      funext s
      simp only [nearId, harmonic, add_mulVec, one_mulVec, smul_mulVec]
    have he : HasDerivAt (fun s : ℝ => cexp ((ω * s : ℝ) * I))
        (cexp ((ω * t : ℝ) * I) * ((ω : ℂ) * I)) t := by
      have h := (((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I).cexp
      convert h using 1
      all_goals simp
    have hf : HasDerivAt (fun s : ℝ => cexp (-((ω * s : ℝ) * I)))
        (cexp (-((ω * t : ℝ) * I)) * (-((ω : ℂ) * I))) t := by
      have h := (((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I).neg.cexp
      convert h using 1
      all_goals simp
    have hYt : HasDerivAt Y (G *ᵥ Y t) t := hY t
    have hD := hYt.add (((he.smul (Dynamics.hasDerivAt_mulVec (genP lam At ω res) hYt)).add
      (hf.smul (Dynamics.hasDerivAt_mulVec (genM lam Bt ω res) hYt))).const_smul ε)
    rw [hfun]
    convert hD using 1
    have hid := nearId_identity (At := At) (Bt := Bt) hp hm ε t
    have hmat : (diagonal lam + ε • harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t) *
        (1 + ε • nearId lam At Bt ω res t) =
        ε • harmonic (((ω : ℂ) * I) • genP lam At ω res)
          (-(((ω : ℂ) * I) • genM lam Bt ω res)) ω t +
          (1 + ε • nearId lam At Bt ω res t) * G := by
      rw [hG, mul_add (1 + ε • nearId lam At Bt ω res t), mul_smul_comm,
        mul_nonsing_inv_cancel_left _ _ (hW t), ← sub_eq_iff_eq_add']
      exact hid
    rw [mulVec_mulVec, hmat]
    simp only [nearId, harmonic, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec,
      ← mulVec_mulVec]
    module
  · have hT : ∀ s : ℝ, cexp ((ω * (s + 2 * Real.pi / ω) : ℝ) * I) = cexp ((ω * s : ℝ) * I) ∧
        cexp (-((ω * (s + 2 * Real.pi / ω) : ℝ) * I)) = cexp (-((ω * s : ℝ) * I)) := by
      intro s
      have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
      have hs : ((ω * (s + 2 * Real.pi / ω) : ℝ) : ℂ) * I = (ω * s : ℝ) * I + 2 * Real.pi * I := by
        push_cast; field_simp
      rw [hs, neg_add, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
        Complex.exp_neg (2 * Real.pi * I), Complex.exp_two_pi_mul_I, inv_one, mul_one, mul_one]
      exact ⟨rfl, rfl⟩
    rw [hμ t, mulVec_smul]
    simp only [nearId, harmonic, (hT t).1, (hT t).2]

omit [DecidableEq ι] in
/-- **Modal coordinates of the real modulation.** For any `L`, `R`,
`L Re{A₁ e^{jωt}} R = (Ã e^{jωt} + B̃ e^{−jωt})/2` with `Ã = L A₁ R`, `B̃ = L Ā₁ R`
(`TwoToOne.modReal`, the modulation of `BlockAveraging.physJ`): the coefficients of `frame.py`. -/
@[tmio T, powerlib_foundation] theorem modal_modReal (L R : Matrix ι ι ℂ) (A₁ : Matrix ι ι ℂ)
    (ω t : ℝ) :
    L * (TwoToOne.modReal A₁ ω t).map (algebraMap ℝ ℂ) * R =
      harmonic ((1 / 2 : ℂ) • (L * A₁ * R)) ((1 / 2 : ℂ) • (L * A₁.map conj * R)) ω t := by
  have hM : (TwoToOne.modReal A₁ ω t).map (algebraMap ℝ ℂ) =
      (1 / 2 : ℂ) • (cexp ((ω * t : ℝ) * I) • A₁ + cexp (-((ω * t : ℝ) * I)) • A₁.map conj) := by
    ext i j
    have he : cexp ((ω * t : ℝ) * I) = Real.cos (ω * t) + Real.sin (ω * t) * I := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hf : cexp (-((ω * t : ℝ) * I)) = Real.cos (ω * t) - Real.sin (ω * t) * I := by
      rw [← neg_mul, ← ofReal_neg, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
        Real.sin_neg, ofReal_neg]
      ring
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, he, hf,
      TwoToOne.modReal, NormalForm.pumpRe, Complex.coe_algebraMap]
    apply Complex.ext <;> simp <;> ring
  rw [hM]
  simp only [harmonic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    smul_add, smul_smul]
  module

end powerlib.ParametricResonance.SecondOrderShift
