import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRegion

/-! # The loaded one-axis machine: the sign of `harmG harmData 2` on `Q = 0` without `x`

On the threshold with `Q = thresholdQuad = 0`, `sign (harmG harmData 2) = sign G̃` at the root
`x = ω₀K₁δ/(2H)` of `Q = a x² + b′ t x + c′ t² + q` (`Loaded.harmG_two_remainder`, `a = quadXX`,
`b′ = quadXT`). A root is fixed by its branch `ε = ±1`: `2 a x + b′ t = ε √discQ`, i.e.
`x = (−b′ t + ε √discQ)/(2a)` (`HarmTwoSign.machineQuad_branch`). With
`A = 4608 mSum` and `B = q₁ t ε √discQ` (`q₁ = remQ1`), `2 a L = A + B` for the remainder
`L = q₁ t x + q₀`, and `A² − B² = 4 a · 5308416 s⁵ ν⁴ (41 s² + 324 ν²)³ · P*`. Hence the sign of
`G̃` at the branch `ε` is a Boolean combination of the signs of `mSum`, `B` and `P*`, all
polynomials (with `√discQ`) in `(e, s, ν, t)` and `ε` only (`HarmTwoSign.gTil_sign_branch`):
* `G̃ > 0` ⟺ `(mSum > 0 ∧ B > 0) ∨ (mSum > 0 ∧ P* > 0) ∨ (B > 0 ∧ P* < 0)`;
* `G̃ < 0` ⟺ `(mSum < 0 ∧ B < 0) ∨ (mSum < 0 ∧ P* > 0) ∨ (B < 0 ∧ P* < 0)`;
* `G̃ = 0` ⟺ `P* = 0 ∧ sign mSum = −sign B`;
and for `discQ > 0` the two roots (`HarmTwoSign.gTil_roots_iff`): both positive ⟺
`P* > 0 ∧ mSum > 0`, both negative ⟺ `P* > 0 ∧ mSum < 0`, and
`sign (G̃(x₊) G̃(x₋)) = sign P*`. The same statements hold for `harmG harmData 2` of every machine
at its Hopf point on the threshold with `Q = 0`, either sign of `D₀`
(`Loaded.harmG_two_sign_branch`, through `Loaded.harmG_two_sign_gTil`), and every reduced root
with `e < 0 < e + s`, `t ≠ 0` is such a machine with `D₀ > 0` (`Loaded.ofReduced_harmG_sign`).

Scope.
* The loaded one-axis machine at its Hopf point on the threshold with `D̂ > 0`, `Q = 0`, under
  the hypotheses of `orbit_at_threshold_third`; the description is exact for every sign of `D₀`.
  The regions of `(σ, ν, τ, t)` where `harmG harmData 2 > 0`: for `D₀ < 0` everywhere
  (`OneAxisFieldLoadedHarmonicTwoStable`), for `D₀ > 0` exactly for `σ ≥ cStar ν`
  (`OneAxisFieldLoadedHarmonicTwoSharp`).

Source: `HarmTwoSign.gTil_sign_rule`, `Loaded.harmG_two_remainder`, `Loaded.ofReduced_spec`
(`OneAxisFieldLoadedHarmonicTwoMixed`); `HarmTwoSign.mProd_eq`, `HarmTwoSign.mSum_eq`,
`HarmTwoSign.discQ_eq` (`OneAxisFieldLoadedHarmonicTwoRoots`); `Loaded.machineQuad_sign`
(`OneAxisFieldLoaded`); P. Kundur, *Power System Stability and Control* (1994) §12.3 (the
one-axis coefficients `K₁ … K₄`).

Results.
* `HarmTwoSign.sum_sign_iff` — the sign of `A + B` from the signs of `A`, `B`, `A² − B²`.
* `HarmTwoSign.machineQuad_branch` — the roots of `Q` by branch.
* `HarmTwoSign.gTil_sign_branch` — the three iffs at the branch `ε`.
* `HarmTwoSign.gTil_roots_iff` — the two roots for `discQ > 0`.
* `Loaded.harmG_two_sign_gTil`, `Loaded.harmG_two_sign_branch` — the machine statements.
* `Loaded.ofReduced_harmG_sign` — every reduced root with `D₀ > 0` is a machine.

Corrections.
None: an extension (an `x`-free description of the sign of `Δ₃` on the threshold, which
`OneAxisFieldLoadedHarmonicTwoMixed` stated at a root `x`).

Family and connection conclusions.
None: a stability verdict of the loaded one-axis machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Filter Topology Set
open powerlib.ParametricResonance
open CoupledThirdOrder (harmG)
open HarmTwoChain HarmTwoLocus
open Loaded (machineQuad quadXX quadXT quadTT quadOne)

namespace HarmTwoSign

/-- **The sign of a sum from the signs of the terms and of `A² − B²`.** If
`A² − B² = k P` with `k > 0`, then `A + B > 0` ⟺ `(A > 0 ∧ B > 0) ∨ (A > 0 ∧ P > 0) ∨
(B > 0 ∧ P < 0)`, `A + B < 0` ⟺ the mirror condition, and `A + B = 0` ⟺
`P = 0 ∧ sign A = −sign B`. -/
@[tmio M, powerlib_domain] theorem sum_sign_iff (A B P k : ℝ) (hk : 0 < k)
    (h : A ^ 2 - B ^ 2 = k * P) :
    (0 < A + B ↔ (0 < A ∧ 0 < B) ∨ (0 < A ∧ 0 < P) ∨ (0 < B ∧ P < 0)) ∧
    (A + B < 0 ↔ (A < 0 ∧ B < 0) ∨ (A < 0 ∧ 0 < P) ∨ (B < 0 ∧ P < 0)) ∧
    (A + B = 0 ↔ P = 0 ∧ SignType.sign A = -SignType.sign B) := by
  have p₁ : 0 < P ↔ B ^ 2 < A ^ 2 := by
    constructor
    · intro hp; nlinarith [mul_pos hk hp]
    · intro hp; by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hc]
  have p₂ : P < 0 ↔ A ^ 2 < B ^ 2 := by
    constructor
    · intro hp; nlinarith [mul_neg_of_pos_of_neg hk hp]
    · intro hp; by_contra hc; push Not at hc; nlinarith [mul_nonneg hk.le hc]
  have p₃ : P = 0 ↔ A ^ 2 = B ^ 2 := by
    constructor
    · intro hp; rw [hp, mul_zero] at h; linarith
    · intro hp
      have : k * P = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hk.ne'
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, ⟨fun hs => ?_, fun hs => ?_⟩, ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rcases lt_or_ge 0 A with hA | hA
    · rcases lt_or_ge 0 B with hB | hB
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr (Or.inl ⟨hA, p₁.2 (by nlinarith [mul_pos hs (show 0 < A - B by linarith)])⟩)
    · have hB : 0 < B := by linarith
      exact Or.inr (Or.inr ⟨hB, p₂.2 (by nlinarith [mul_pos (show 0 < B - A by linarith) hs])⟩)
  · rcases hs with ⟨hA, hB⟩ | ⟨hA, hp⟩ | ⟨hB, hp⟩
    · linarith
    · have q := p₁.1 hp
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (show 0 ≤ -B - A by linarith) (show 0 ≤ -B + A by linarith)]
    · have q := p₂.1 hp
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (show 0 ≤ -A - B by linarith) (show 0 ≤ -A + B by linarith)]
  · rcases lt_or_ge A 0 with hA | hA
    · rcases lt_or_ge B 0 with hB | hB
      · exact Or.inl ⟨hA, hB⟩
      · have e₁ : 0 < -(A + B) := by linarith
        have e₂ : 0 < B - A := by linarith
        exact Or.inr (Or.inl ⟨hA, p₁.2 (by nlinarith [mul_pos e₁ e₂])⟩)
    · have hB : B < 0 := by linarith
      have e₁ : 0 < -(A + B) := by linarith
      have e₂ : 0 < A - B := by linarith
      exact Or.inr (Or.inr ⟨hB, p₂.2 (by nlinarith [mul_pos e₁ e₂])⟩)
  · rcases hs with ⟨hA, hB⟩ | ⟨hA, hp⟩ | ⟨hB, hp⟩
    · linarith
    · have q := p₁.1 hp
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (show 0 ≤ A + B by linarith) (show 0 ≤ B - A by linarith)]
    · have q := p₂.1 hp
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (show 0 ≤ A + B by linarith) (show 0 ≤ A - B by linarith)]
  · have hB : B = -A := by linarith
    refine ⟨p₃.2 (by rw [hB]; ring), ?_⟩
    rw [hB, Left.sign_neg, neg_neg]
  · obtain ⟨hp, hsg⟩ := hs
    have h2 := p₃.1 hp
    have hf : (A - B) * (A + B) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 hf with h0 | h0
    · have hAB : A = B := by linarith
      rw [hAB] at hsg
      have hB0 : SignType.sign B = 0 := by
        revert hsg
        generalize SignType.sign B = σ
        intro hsg
        rcases σ with _ | _ | _
        · rfl
        · exact absurd hsg (by decide)
        · exact absurd hsg (by decide)
      rw [sign_eq_zero_iff] at hB0
      rw [hAB, hB0]; ring
    · exact h0

/-- **The roots of `Q` by branch.** For `s > 0`, `ν ≠ 0`: `Q(x) = 0` ⟺ `discQ ≥ 0` and
`2 a x + b′ t = √discQ` or `2 a x + b′ t = −√discQ` (`a = quadXX`, `b′ = quadXT` at
`e = −s − u`, `discQ` at `T = t²`). -/
@[tmio M, powerlib_domain] theorem machineQuad_branch (s u ν x t : ℝ) (hs : 0 < s) (hν : ν ≠ 0) :
    machineQuad (-s - u) s ν x t = 0 ↔ 0 ≤ discQ s u ν (t ^ 2) ∧
      (2 * quadXX s ν * x + quadXT (-s - u) s ν * t = Real.sqrt (discQ s u ν (t ^ 2)) ∨
        2 * quadXX s ν * x + quadXT (-s - u) s ν * t = -Real.sqrt (discQ s u ν (t ^ 2))) := by
  obtain ⟨ha, -, -, hid, -, -, -⟩ := Loaded.machineQuad_sign (e := -s - u) hs hν x t
  have hD := discQ_eq s u ν t
  have key : 4 * quadXX s ν * machineQuad (-s - u) s ν x t =
      (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ^ 2 - discQ s u ν (t ^ 2) := by
    rw [hid, hD]; ring
  have h4 : (4 * quadXX s ν) ≠ 0 := by positivity
  constructor
  · intro hQ
    rw [hQ, mul_zero] at key
    have hd : 0 ≤ discQ s u ν (t ^ 2) := by nlinarith [sq_nonneg (2 * quadXX s ν * x +
      quadXT (-s - u) s ν * t)]
    refine ⟨hd, ?_⟩
    have : (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ^ 2 =
        Real.sqrt (discQ s u ν (t ^ 2)) ^ 2 := by rw [Real.sq_sqrt hd]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  · rintro ⟨hd, hw⟩
    have hw2 : (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ^ 2 = discQ s u ν (t ^ 2) := by
      rcases hw with hw | hw <;> rw [hw] <;> simp [Real.sq_sqrt hd]
    rw [hw2, sub_self] at key
    exact (mul_eq_zero.1 key).resolve_left h4

/-- `A² − B² = 4 a K P*` at a branch: with `A = 4608 mSum`, `B = q₁ t ε √discQ`, `ε² = 1`,
`K = 5308416 s⁵ ν⁴ (41 s² + 324 ν²)³`. -/
@[tmio M, powerlib_domain] theorem branch_square (s u ν t ε : ℝ) (hε : ε ^ 2 = 1)
    (hd : 0 ≤ discQ s u ν (t ^ 2)) :
    (4608 * mSum s u ν (t ^ 2)) ^ 2 -
        (remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2))) ^ 2 =
      4 * quadXX s ν * (5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3) *
        pStar s u ν (t ^ 2) := by
  have e1 : (remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2))) ^ 2 =
      remQ1 (-s - u) s ν t ^ 2 * t ^ 2 * discQ s u ν (t ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd, hε]; ring
  rw [e1, mul_assoc (4 * quadXX s ν), mProd_eq, mSum_eq, discQ_eq]
  ring

/-- **The sign of `G̃` at the branch `ε` of `Q = 0`, without `x`.** For `s, ν > 0`, `ε = ±1`,
`discQ ≥ 0` and `2 a x + b′ t = ε √discQ` (so `Q(x) = 0`), with
`B = q₁ t ε √discQ` (`q₁ = remQ1 (−s − u) s ν t`):
`G̃ > 0` ⟺ `(mSum > 0 ∧ B > 0) ∨ (mSum > 0 ∧ P* > 0) ∨ (B > 0 ∧ P* < 0)`; `G̃ < 0` ⟺
`(mSum < 0 ∧ B < 0) ∨ (mSum < 0 ∧ P* > 0) ∨ (B < 0 ∧ P* < 0)`; `G̃ = 0` ⟺
`P* = 0 ∧ sign mSum = −sign B` (`mSum`, `P*`, `discQ` at `T = t²`). -/
@[tmio M, powerlib_domain] theorem gTil_sign_branch (s u ν t x ε : ℝ) (hs : 0 < s) (hν : 0 < ν)
    (hε : ε = 1 ∨ ε = -1) (hd : 0 ≤ discQ s u ν (t ^ 2))
    (hx : 2 * quadXX s ν * x + quadXT (-s - u) s ν * t = ε * Real.sqrt (discQ s u ν (t ^ 2))) :
    machineQuad (-s - u) s ν x t = 0 ∧
    (0 < gTil (-s - u) s ν t x ↔
      (0 < mSum s u ν (t ^ 2) ∧
          0 < remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2))) ∨
        (0 < mSum s u ν (t ^ 2) ∧ 0 < pStar s u ν (t ^ 2)) ∨
        (0 < remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)) ∧
          pStar s u ν (t ^ 2) < 0)) ∧
    (gTil (-s - u) s ν t x < 0 ↔
      (mSum s u ν (t ^ 2) < 0 ∧
          remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)) < 0) ∨
        (mSum s u ν (t ^ 2) < 0 ∧ 0 < pStar s u ν (t ^ 2)) ∨
        (remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)) < 0 ∧
          pStar s u ν (t ^ 2) < 0)) ∧
    (gTil (-s - u) s ν t x = 0 ↔ pStar s u ν (t ^ 2) = 0 ∧
      SignType.sign (mSum s u ν (t ^ 2)) =
        -SignType.sign (remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)))) := by
  have hQ : machineQuad (-s - u) s ν x t = 0 := by
    refine (machineQuad_branch s u ν x t hs hν.ne').2 ⟨hd, ?_⟩
    rcases hε with rfl | rfl
    · left; rw [hx, one_mul]
    · right; rw [hx]; ring
  obtain ⟨hsg, h2a, -, -, -, -⟩ := gTil_sign_rule s u ν t x hs hν hQ
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq := branch_square s u ν t ε hε2 hd
  have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
  have hK : 0 < 4 * quadXX s ν * (5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3) := by
    positivity
  obtain ⟨i₁, i₂, i₃⟩ := sum_sign_iff _ _ _ _ hK hsq
  -- `2 a L = A + B`
  have hL : 2 * quadXX s ν * (remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t) =
      4608 * mSum s u ν (t ^ 2) +
        remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)) := by
    rw [h2a, hx]; ring
  have h2 : 0 < 2 * quadXX s ν := by positivity
  have sgn : SignType.sign (gTil (-s - u) s ν t x) = SignType.sign
      (4608 * mSum s u ν (t ^ 2) +
        remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2))) := by
    rw [hsg, ← hL, sign_mul, sign_pos h2, one_mul]
  have hA : ∀ m : ℝ, (0 < 4608 * m ↔ 0 < m) ∧ (4608 * m < 0 ↔ m < 0) ∧
      SignType.sign (4608 * m) = SignType.sign m := by
    intro m
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith,
      fun h => by linarith⟩, by rw [sign_mul, sign_pos (by norm_num : (0 : ℝ) < 4608), one_mul]⟩
  obtain ⟨hA1, hA2, hA3⟩ := hA (mSum s u ν (t ^ 2))
  refine ⟨hQ, ?_, ?_, ?_⟩
  · rw [← sign_eq_one_iff, sgn, sign_eq_one_iff, i₁, hA1]
  · rw [← sign_eq_neg_one_iff, sgn, sign_eq_neg_one_iff, i₂, hA2]
  · rw [← sign_eq_zero_iff, sgn, sign_eq_zero_iff, i₃, hA3]

/-- **The two roots of `Q` for `discQ > 0`.** For `s, ν > 0` and `discQ > 0`: `G̃ > 0` at every
root of `Q` ⟺ `P* > 0 ∧ mSum > 0`; `G̃ < 0` at every root ⟺ `P* > 0 ∧ mSum < 0`; and at the
roots `x± = (−b′ t ± √discQ)/(2a)`, `sign (G̃(x₊) G̃(x₋)) = sign P*`. -/
@[tmio M, powerlib_domain] theorem gTil_roots_iff (s u ν t : ℝ) (hs : 0 < s) (hν : 0 < ν)
    (hD : 0 < discQ s u ν (t ^ 2)) :
    ((∀ x, machineQuad (-s - u) s ν x t = 0 → 0 < gTil (-s - u) s ν t x) ↔
      0 < pStar s u ν (t ^ 2) ∧ 0 < mSum s u ν (t ^ 2)) ∧
    ((∀ x, machineQuad (-s - u) s ν x t = 0 → gTil (-s - u) s ν t x < 0) ↔
      0 < pStar s u ν (t ^ 2) ∧ mSum s u ν (t ^ 2) < 0) ∧
    SignType.sign (gTil (-s - u) s ν t
        ((-(quadXT (-s - u) s ν * t) + Real.sqrt (discQ s u ν (t ^ 2))) / (2 * quadXX s ν)) *
      gTil (-s - u) s ν t
        ((-(quadXT (-s - u) s ν * t) - Real.sqrt (discQ s u ν (t ^ 2))) / (2 * quadXX s ν))) =
      SignType.sign (pStar s u ν (t ^ 2)) := by
  have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
  have ha' : quadXX s ν ≠ 0 := ha.ne'
  set r := Real.sqrt (discQ s u ν (t ^ 2)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  set xp := (-(quadXT (-s - u) s ν * t) + r) / (2 * quadXX s ν) with hxp
  set xm := (-(quadXT (-s - u) s ν * t) - r) / (2 * quadXX s ν) with hxm
  have h2 : (2 * quadXX s ν) ≠ 0 := by positivity
  have hwp : 2 * quadXX s ν * xp + quadXT (-s - u) s ν * t = 1 * r := by
    have e : 2 * quadXX s ν * xp = -(quadXT (-s - u) s ν * t) + r := by rw [hxp]; field_simp
    linear_combination e
  have hwm : 2 * quadXX s ν * xm + quadXT (-s - u) s ν * t = -1 * r := by
    have e : 2 * quadXX s ν * xm = -(quadXT (-s - u) s ν * t) - r := by rw [hxm]; field_simp
    linear_combination e
  obtain ⟨hQp, p₁, p₂, p₃⟩ := gTil_sign_branch s u ν t xp 1 hs hν (Or.inl rfl) hD.le hwp
  obtain ⟨hQm, m₁, m₂, m₃⟩ := gTil_sign_branch s u ν t xm (-1) hs hν (Or.inr rfl) hD.le hwm
  -- the two values have the signs of `A ± B₀`, `B₀ = q₁ t √discQ`
  obtain ⟨-, h2p, -, -, -, -⟩ := gTil_sign_rule s u ν t xp hs hν hQp
  obtain ⟨hsp, -, -, -, -, -⟩ := gTil_sign_rule s u ν t xp hs hν hQp
  obtain ⟨hsm, h2m, -, -, -, -⟩ := gTil_sign_rule s u ν t xm hs hν hQm
  -- every root is `xp` or `xm`
  have hroot : ∀ x, machineQuad (-s - u) s ν x t = 0 → x = xp ∨ x = xm := by
    intro x hQ
    obtain ⟨-, hw⟩ := (machineQuad_branch s u ν x t hs hν.ne').1 hQ
    rcases hw with hw | hw
    · left; rw [hxp, eq_div_iff h2]; linear_combination hw - hr
    · right; rw [hxm, eq_div_iff h2]; linear_combination hw + hr
  have hε2 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsq := branch_square s u ν t 1 hε2 hD.le
  have hK : 0 < 4 * quadXX s ν * (5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3) := by
    positivity
  set A := 4608 * mSum s u ν (t ^ 2) with hA
  set B := remQ1 (-s - u) s ν t * t * 1 * r with hB
  have hLp : 2 * quadXX s ν * (remQ1 (-s - u) s ν t * t * xp + remQ0 (-s - u) s ν t) = A + B := by
    rw [h2p, hwp]; ring
  have hLm : 2 * quadXX s ν * (remQ1 (-s - u) s ν t * t * xm + remQ0 (-s - u) s ν t) = A - B := by
    rw [h2m, hwm]; ring
  have h2' : 0 < 2 * quadXX s ν := by positivity
  have sp : SignType.sign (gTil (-s - u) s ν t xp) = SignType.sign (A + B) := by
    rw [hsp, ← hLp, sign_mul, sign_pos h2', one_mul]
  have sm : SignType.sign (gTil (-s - u) s ν t xm) = SignType.sign (A - B) := by
    rw [hsm, ← hLm, sign_mul, sign_pos h2', one_mul]
  have hprod : (A + B) * (A - B) =
      4 * quadXX s ν * (5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3) *
        pStar s u ν (t ^ 2) := by rw [← hsq]; ring
  have hsA : SignType.sign A = SignType.sign (mSum s u ν (t ^ 2)) := by
    rw [hA, sign_mul, sign_pos (by norm_num : (0 : ℝ) < 4608), one_mul]
  refine ⟨⟨fun h => ?_, fun ⟨hP, hM⟩ x hQ => ?_⟩, ⟨fun h => ?_, fun ⟨hP, hM⟩ x hQ => ?_⟩, ?_⟩
  · have a1 := h xp hQp; have a2 := h xm hQm
    rw [← sign_eq_one_iff, sp, sign_eq_one_iff] at a1
    rw [← sign_eq_one_iff, sm, sign_eq_one_iff] at a2
    have hP : 0 < pStar s u ν (t ^ 2) := by
      have : 0 < (A + B) * (A - B) := mul_pos a1 a2
      rw [hprod] at this; exact pos_of_mul_pos_right this hK.le
    exact ⟨hP, by linarith⟩
  · have hAp : 0 < A := by linarith
    have hAB : B ^ 2 < A ^ 2 := by nlinarith [mul_pos hK hP, hprod]
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq hAB hAp.le)
    rcases hroot x hQ with rfl | rfl
    · rw [← sign_eq_one_iff, sp, sign_eq_one_iff]; linarith
    · rw [← sign_eq_one_iff, sm, sign_eq_one_iff]; linarith
  · have a1 := h xp hQp; have a2 := h xm hQm
    rw [← sign_eq_neg_one_iff, sp, sign_eq_neg_one_iff] at a1
    rw [← sign_eq_neg_one_iff, sm, sign_eq_neg_one_iff] at a2
    have hP : 0 < pStar s u ν (t ^ 2) := by
      have : 0 < (A + B) * (A - B) := mul_pos_of_neg_of_neg a1 a2
      rw [hprod] at this; exact pos_of_mul_pos_right this hK.le
    exact ⟨hP, by linarith⟩
  · have hAn : A < 0 := by linarith
    have hAB : B ^ 2 < (-A) ^ 2 := by nlinarith [mul_pos hK hP, hprod]
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq hAB (by linarith))
    rcases hroot x hQ with rfl | rfl
    · rw [← sign_eq_neg_one_iff, sp, sign_eq_neg_one_iff]; linarith
    · rw [← sign_eq_neg_one_iff, sm, sign_eq_neg_one_iff]; linarith
  · rw [sign_mul, sp, sm, ← sign_mul, hprod, sign_mul, sign_pos hK, one_mul]

end HarmTwoSign

namespace Loaded

variable (m : Loaded)

set_option maxHeartbeats 1000000 in
/-- **`sign (harmG harmData 2) = sign G̃` on `Q = 0`.** At the Hopf point, on the threshold `hthr'`
with `D̂ > 0` and `Q = thresholdQuad = 0` (either sign of `D₀`), with `e = −1/τ`, `s = σ`,
`t = cot δ₀`, `x = ω₀K₁δ/(2H)`. -/
@[tmio M, powerlib_domain] theorem harmG_two_sign_gTil (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    SignType.sign (harmG m.harmData 2) = SignType.sign (gTil (-1 / m.tau) m.sigma m.ν
      (Real.cos m.δ0 / Real.sin m.δ0) (m.ω₀ * (m.K1δ / (2 * m.H)))) := by
  obtain ⟨F, hF, hG⟩ := m.harmG_two_remainder hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  have hQ' := hQ
  simp only [thresholdQuad] at hQ'
  have hdiv := division (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H)))
  rw [hQ', mul_zero, zero_add] at hdiv
  have hC : 0 < divC m.sigma m.ν := by simp only [divC]; positivity
  have h3 : 0 < quadXX m.sigma m.ν ^ 3 := by simp only [quadXX]; positivity
  have e1 : SignType.sign (gTil (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
      (m.ω₀ * (m.K1δ / (2 * m.H)))) = SignType.sign
      (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) := by
    have : quadXX m.sigma m.ν ^ 3 * gTil (-1 / m.tau) m.sigma m.ν
        (Real.cos m.δ0 / Real.sin m.δ0) (m.ω₀ * (m.K1δ / (2 * m.H))) =
        divC m.sigma m.ν * (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) := by rw [hdiv]
    have e2 := congrArg SignType.sign this
    rwa [sign_mul, sign_mul, sign_pos h3, sign_pos hC, one_mul, one_mul] at e2
  rw [hG, sign_mul, sign_pos hF, one_mul, e1]

set_option maxHeartbeats 1000000 in
/-- **The sign of `harmG harmData 2` on `Q = 0` by branch, without `x`.** Under the hypotheses of
`harmG_two_sign_gTil`, with `s = σ`, `u = 1/τ − σ` (`e = −1/τ = −s − u`), `t = cot δ₀`, `ε = ±1`
the branch of the root `x = ω₀K₁δ/(2H)` (`2 a x + b′ t = ε √discQ`) and
`B = q₁ t ε √discQ`: `harmG harmData 2 > 0` ⟺ `(mSum > 0 ∧ B > 0) ∨ (mSum > 0 ∧ P* > 0) ∨
(B > 0 ∧ P* < 0)`, `< 0` ⟺ the mirror condition, `= 0` ⟺ `P* = 0 ∧ sign mSum = −sign B`. -/
@[tmio M, powerlib_domain] theorem harmG_two_sign_branch (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hx : 2 * quadXX m.sigma m.ν * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        quadXT (-1 / m.tau) m.sigma m.ν * (Real.cos m.δ0 / Real.sin m.δ0) =
      ε * Real.sqrt (HarmTwoSign.discQ m.sigma (1 / m.tau - m.sigma) m.ν
        ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2))) :
    (0 < harmG m.harmData 2 ↔
      (0 < HarmTwoSign.mSum m.sigma (1 / m.tau - m.sigma) m.ν
          ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) ∧
          0 < remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
            (Real.cos m.δ0 / Real.sin m.δ0) * ε * Real.sqrt (HarmTwoSign.discQ m.sigma
              (1 / m.tau - m.sigma) m.ν ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2))) ∨
        (0 < HarmTwoSign.mSum m.sigma (1 / m.tau - m.sigma) m.ν
          ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) ∧
          0 < HarmTwoSign.pStar m.sigma (1 / m.tau - m.sigma) m.ν
            ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) ∨
        (0 < remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
            (Real.cos m.δ0 / Real.sin m.δ0) * ε * Real.sqrt (HarmTwoSign.discQ m.sigma
              (1 / m.tau - m.sigma) m.ν ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) ∧
          HarmTwoSign.pStar m.sigma (1 / m.tau - m.sigma) m.ν
            ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) < 0)) ∧
    (harmG m.harmData 2 < 0 ↔
      (HarmTwoSign.mSum m.sigma (1 / m.tau - m.sigma) m.ν
          ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) < 0 ∧
          remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
            (Real.cos m.δ0 / Real.sin m.δ0) * ε * Real.sqrt (HarmTwoSign.discQ m.sigma
              (1 / m.tau - m.sigma) m.ν ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) < 0) ∨
        (HarmTwoSign.mSum m.sigma (1 / m.tau - m.sigma) m.ν
          ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) < 0 ∧
          0 < HarmTwoSign.pStar m.sigma (1 / m.tau - m.sigma) m.ν
            ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) ∨
        (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
            (Real.cos m.δ0 / Real.sin m.δ0) * ε * Real.sqrt (HarmTwoSign.discQ m.sigma
              (1 / m.tau - m.sigma) m.ν ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) < 0 ∧
          HarmTwoSign.pStar m.sigma (1 / m.tau - m.sigma) m.ν
            ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) < 0)) ∧
    (harmG m.harmData 2 = 0 ↔
      HarmTwoSign.pStar m.sigma (1 / m.tau - m.sigma) m.ν
        ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) = 0 ∧
        SignType.sign (HarmTwoSign.mSum m.sigma (1 / m.tau - m.sigma) m.ν
            ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)) =
          -SignType.sign (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
            (Real.cos m.δ0 / Real.sin m.δ0) * ε * Real.sqrt (HarmTwoSign.discQ m.sigma
              (1 / m.tau - m.sigma) m.ν ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2)))) := by
  have hsg := m.harmG_two_sign_gTil hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  have he : -m.sigma - (1 / m.tau - m.sigma) = -1 / m.tau := by ring
  have hdQ : 0 ≤ HarmTwoSign.discQ m.sigma (1 / m.tau - m.sigma) m.ν
      ((Real.cos m.δ0 / Real.sin m.δ0) ^ 2) := by
    have hQ' := hQ
    simp only [thresholdQuad] at hQ'
    rw [← he] at hQ'
    exact ((HarmTwoSign.machineQuad_branch _ _ _ _ _ hσ hν.ne').1 hQ').1
  obtain ⟨-, i₁, i₂, i₃⟩ := HarmTwoSign.gTil_sign_branch m.sigma (1 / m.tau - m.sigma) m.ν
    (Real.cos m.δ0 / Real.sin m.δ0) (m.ω₀ * (m.K1δ / (2 * m.H))) ε hσ hν hε hdQ
    (by rw [he]; exact hx)
  rw [he] at i₁ i₂ i₃
  refine ⟨?_, ?_, ?_⟩
  · rw [← sign_eq_one_iff, hsg, sign_eq_one_iff, i₁]
  · rw [← sign_eq_neg_one_iff, hsg, sign_eq_neg_one_iff, i₂]
  · rw [← sign_eq_zero_iff, hsg, sign_eq_zero_iff, i₃]

set_option maxHeartbeats 1000000 in
/-- **Every reduced root with `D₀ > 0` is a machine.** For `e < 0 < e + s`, `ν > 0`, `t ≠ 0` and
`machineQuad e s ν x t = 0`, the machine `ofReduced e s ν t x` satisfies the hypotheses of
`orbit_at_threshold_third` (Hopf point, threshold with `D̂ > 0`, `Q = 0`) with `D₀ > 0`,
`σ = s`, `ν = ν`, `−1/τ = e`, `cot δ₀ = t`, `ω₀K₁δ/(2H) = x`, and
`sign (harmG harmData 2) = sign G̃(e, s, ν, t, x)`. -/
@[tmio M, powerlib_domain] theorem ofReduced_harmG_sign (e s ν t x : ℝ) (he : e < 0)
    (hν : 0 < ν) (hes : 0 < e + s) (ht : t ≠ 0) (hQ : machineQuad e s ν x t = 0) :
    ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧
      m.sigma = s ∧ m.ν = ν ∧ -1 / m.tau = e ∧ Real.cos m.δ0 / Real.sin m.δ0 = t ∧
      m.ω₀ * (m.K1δ / (2 * m.H)) = x ∧
      SignType.sign (harmG m.harmData 2) = SignType.sign (gTil e s ν t x) := by
  have hs : 0 < s := by linarith
  obtain ⟨hH, hT, ha, hq, hd, hω, hν', hD0, hβ, hγ, hσ, hDh, hthr, hτ, hσs, hνν, hcot, hx,
    hQm⟩ := ofReduced_spec e s ν t x he hs hν hes.ne' ht (ofReduced e s ν t x) rfl
  have hD0' : 0 < (ofReduced e s ν t x).D0 := by
    rw [hD0]; exact mul_pos (mul_pos two_pos hH) (by linarith)
  have hQ' : (ofReduced e s ν t x).thresholdQuad = 0 := by rw [hQm, hQ]
  refine ⟨ofReduced e s ν t x, ⟨hH, hT, ha, hq, hd, hω, hν', hD0', hβ, hγ, hσ, hDh, hthr, hQ'⟩,
    hσs, hνν, hτ, hcot, hx, ?_⟩
  rw [(ofReduced e s ν t x).harmG_two_sign_gTil hH hT ha hq hd hω hν' hD0'.ne' hβ hγ hσ hDh hthr
    hQ', hτ, hσs, hνν, hcot, hx]

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
