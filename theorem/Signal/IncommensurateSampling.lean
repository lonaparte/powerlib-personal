import theorem.Signal.Prony
import theorem.LTI.HarmonicTransfer
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Incommensurate sampling of a Floquet mode

Sampling a Floquet mode `x(t) = e^{γt} p(t)` (`p` `T`-periodic) with a step `h` commensurate with
the period, `N h = m T`, gives a finite exponential sum with modes `w`, `wᴺ = μᵐ`
(`ParametricResonance.Ringdown.samples_floquet_alias`, `alias_prediction`). This module proves
the converse dichotomy for incommensurate steps: if `h/T` is irrational and `p` has infinitely
many nonzero Fourier coefficients, the samples `x(kh)`, `k ∈ ℕ`, are not a finite exponential
sum `Σ_{i<n} c_i z_iᵏ` of any order (`samples_not_expSum`), so Prony's model fails.

Proof. A finite exponential sum satisfies the linear prediction of its Prony polynomial `A`
(`Signal.Prony.linearPrediction`); dividing by `e^{γkh}` the samples of `p` satisfy
`Σ_j A_j p((k + j)h) = 0` for all `k ∈ ℕ`. The real and imaginary parts of
`F(t) = Σ_j A_j p(t + jh)` are continuous, `T`-periodic and vanish on the forward orbit
`{kh}`; by Dirichlet's approximation theorem some multiple `kh` lies within any `δ > 0` of a
multiple of `T` (and not on it), so the natural multiples of `kh` are `δ`-dense modulo `T` and
`F ≡ 0` (`eq_zero_of_nat_samples`). Taking Fourier coefficients (`coeff_shift`),
`A(ζ_m) c_m(p) = 0` with `ζ_m = e^{2πimh/T}`; the `ζ_m` are distinct (`shiftPhase_injective`)
and `A ≠ 0` has finitely many roots, so only finitely many `c_m(p)` can be nonzero.

Scope.
* `T > 0`, `h/T` irrational, `p : ℝ → ℝ` continuous and `T`-periodic, `γ` real, exponential
  sums with complex amplitudes and modes of any finite order; samples at `k ∈ ℕ` (one-sided
  records).
* A trigonometric polynomial `p` (finitely many harmonics) is excluded, rightly: its samples
  are a finite exponential sum at every step `h`.
* Generic mathematics; no model family.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.3 (Prony analysis of
ringdowns); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (modal
analysis of records); G. Floquet (1883); P. Dirichlet's approximation theorem
(Mathlib `Real.exists_int_int_abs_mul_sub_le`); uniqueness of Fourier coefficients.

Results.
* `eq_zero_of_nat_samples` — a continuous periodic function vanishing on an irrational forward
  orbit vanishes.
* `shiftPhase_injective` — `m ↦ e^{2πimh/T}` is injective for irrational `h/T`.
* `samples_not_expSum` — the incommensurate samples of a Floquet mode with infinitely many
  harmonics are not a finite exponential sum.

Corrections.
* `ParametricResonance.Ringdown` (wave 12) left the incommensurate case as a claim; it holds
  exactly under the infinitely-many-harmonics condition proved here, and fails for periodic
  factors that are trigonometric polynomials.
-/

noncomputable section
namespace powerlib.Signal.IncommensurateSampling

open Complex Finset Polynomial Function
open powerlib.SpecialFunctions.PeriodicWaves powerlib.Signal.Prony

variable {T h : ℝ}

/-- **Forward orbits of an irrational rotation see every value.** A continuous `T`-periodic real
function that vanishes at every sample `k h`, `k ∈ ℕ`, with `h/T` irrational, vanishes
identically. Dirichlet's approximation theorem gives `k ≥ 1` with `0 < |k h − j T| < δ`; the
natural multiples of `k h` then step around the circle with steps shorter than `δ`. -/
@[tmio T, powerlib_foundation] theorem eq_zero_of_nat_samples (hT : 0 < T)
    (hirr : Irrational (h / T)) {F : ℝ → ℝ} (hF : Continuous F) (hper : Periodic F T)
    (h0 : ∀ k : ℕ, F (k * h) = 0) (t : ℝ) : F t = 0 := by
  set t' := t - ⌊t / T⌋ * T with ht'
  have hFt : F t = F t' := (hper.sub_int_mul_eq ⌊t / T⌋).symm
  have ht0 : 0 ≤ t' := by
    have := Int.floor_le (t / T)
    have : (⌊t / T⌋ : ℝ) * T ≤ t / T * T := mul_le_mul_of_nonneg_right this hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have htT : t' < T := by
    have := Int.lt_floor_add_one (t / T)
    have : t / T * T < ((⌊t / T⌋ : ℝ) + 1) * T := mul_lt_mul_of_pos_right this hT
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  rw [hFt]
  by_contra hne
  have hε : 0 < |F t'| := abs_pos.2 hne
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hF t' |F t'| hε
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (h / T) (Nat.succ_pos n)
  set r := k * h - j * T with hr
  have hrT : r = (k * (h / T) - j) * T := by rw [hr]; field_simp
  have hr0 : r ≠ 0 := by
    rw [hrT]
    refine mul_ne_zero (sub_ne_zero.2 ((hirr.intCast_mul hk0.ne').ne_int j)) hT.ne'
  have hrδ : |r| < δ := by
    rw [hrT, abs_mul, abs_of_pos hT]
    have h1 : 1 / ((n.succ : ℕ) + 1 : ℝ) * T < δ := by
      rw [div_lt_iff₀ hδ] at hn
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    calc |(k : ℝ) * (h / T) - j| * T ≤ 1 / ((n.succ : ℕ) + 1 : ℝ) * T :=
          mul_le_mul_of_nonneg_right hjk hT.le
      _ < δ := h1
  have hk : (0 : ℝ) ≤ k := by exact_mod_cast hk0.le
  -- the natural multiples `m k` of the sample index
  have hsample : ∀ m : ℕ, F (m * r) = 0 := fun m => by
    have hmk := h0 (m * k.toNat)
    have hkk : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0.le
    have e : ((m * k.toNat : ℕ) : ℝ) * h = m * r + ((m * j : ℤ) : ℝ) * T := by
      push_cast; rw [hkk, hr]; ring
    rwa [e, hper.int_mul (m * j)] at hmk
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · -- negative step: approach `t' − T` from above
    set m := ⌊(t' - T) / r⌋₊ with hm
    have hq : 0 ≤ (t' - T) / r := div_nonneg_of_nonpos (by linarith) hneg.le
    have h1 : (m : ℝ) ≤ (t' - T) / r := Nat.floor_le hq
    have h2 : (t' - T) / r < m + 1 := Nat.lt_floor_add_one _
    have h1' : t' - T ≤ m * r := by
      have := mul_le_mul_of_nonpos_right h1 hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at this
    have h2' : (m + 1) * r < t' - T := by
      have := mul_lt_mul_of_neg_right h2 hneg
      rwa [div_mul_cancel₀ _ hneg.ne] at this
    have hd : dist (m * r + T) t' < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith [abs_of_neg hneg]
    have := hcont _ hd
    rw [hper, hsample, Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  · set m := ⌊t' / r⌋₊ with hm
    have h1 : (m : ℝ) ≤ t' / r := Nat.floor_le (div_nonneg ht0 hpos.le)
    have h2 : t' / r < m + 1 := Nat.lt_floor_add_one _
    have h1' : m * r ≤ t' := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have h2' : t' < (m + 1) * r := by
      have := mul_lt_mul_of_pos_right h2 hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have hd : dist (m * r) t' < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith [abs_of_pos hpos]
    have := hcont _ hd
    rw [hsample, Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this

/-- The phase factor `ζ_m = e^{2πimh/T}` of the shift by `h` at harmonic `m` is injective in `m`
when `h/T` is irrational. -/
@[tmio T, powerlib_foundation] theorem shiftPhase_injective (hT : 0 < T)
    (hirr : Irrational (h / T)) : Injective fun m : ℤ => cexp (-(kernelExp T m * h)) := by
  intro m m' hmm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hmm
  have him := congrArg Complex.im hn
  simp [kernelExp] at him
  have hpi := Real.pi_pos
  have hreal : ((m - m' : ℤ) : ℝ) * (h / T) = n := by
    push_cast
    field_simp at him ⊢
    nlinarith [him]
  by_contra hne
  exact (hirr.intCast_mul (sub_ne_zero.2 hne)).ne_int n hreal

/-- **Incommensurate samples of a Floquet mode are not a finite exponential sum.** Let
`x(t) = e^{γt} p(t)` with `p` continuous, real and `T`-periodic with infinitely many nonzero
Fourier coefficients, and let the sampling step `h` be incommensurate with the period
(`h/T` irrational). Then no finite exponential sum `Σ_{i<n} c_i z_iᵏ` reproduces the samples
`x(kh)`, `k ∈ ℕ`: Prony's model fails for every order `n`. -/
@[tmio T, powerlib_foundation] theorem samples_not_expSum (hT : 0 < T)
    (hirr : Irrational (h / T)) {γ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (hper : Periodic p T)
    (hinf : {m : ℤ | coeff hT p m ≠ 0}.Infinite) {n : ℕ} (c z : Fin n → ℂ) :
    ¬ ∀ k : ℕ, ((Real.exp (γ * (k * h)) * p (k * h) : ℝ) : ℂ) = expSum c z k := by
  intro hs
  set w : Fin n → ℂ := fun i => z i * cexp (-(γ * h)) with hw
  have hq : ∀ k : ℕ, (p (k * h) : ℂ) = expSum c w k := fun k => by
    have e := hs k
    push_cast at e
    calc (p (k * h) : ℂ) = cexp (-(γ * (k * h))) *
          (cexp (γ * (k * h)) * p (k * h)) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = cexp (-(γ * (k * h))) * expSum c z k := by rw [e]
      _ = expSum c w k := by
          simp only [expSum, hw, mul_sum, mul_pow, ← Complex.exp_nat_mul]
          refine sum_congr rfl fun i _ => ?_
          ring_nf
  set A := pronyPoly w with hA
  have hnat : ∀ k j : ℕ, (k : ℝ) * h + j * h = ((k + j : ℕ) : ℝ) * h := fun k j => by
    push_cast; ring
  have hrec : ∀ k : ℕ, ∑ j ∈ range (n + 1), A.coeff j * (p (k * h + j * h) : ℂ) = 0 :=
    fun k => by
      rw [← linearPrediction c w k]
      refine sum_congr rfl fun j _ => ?_
      rw [hnat, hq]
  -- real and imaginary parts of the predicted combination vanish identically
  have hpart : ∀ g : ℂ → ℝ, (∀ a b : ℂ, g (a + b) = g a + g b) → g 0 = 0 →
      (∀ a : ℂ, ∀ r : ℝ, g (a * r) = g a * r) →
      ∀ t, ∑ j ∈ range (n + 1), g (A.coeff j) * p (t + j * h) = 0 := fun g gadd g0 gmul => by
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℂ), g (∑ j ∈ s, f j) = ∑ j ∈ s, g (f j) :=
      fun s f => by
        induction s using Finset.induction_on with
        | empty => simp [g0]
        | insert a s ha ih => rw [sum_insert ha, sum_insert ha, gadd, ih]
    refine eq_zero_of_nat_samples hT hirr (by fun_prop) (fun t => ?_) (fun k => ?_)
    · refine sum_congr rfl fun j _ => ?_
      rw [show t + T + j * h = t + j * h + T by ring, hper]
    · have := congrArg g (hrec k)
      rw [hsum, g0] at this
      simpa only [gmul] using this
  have hre := hpart Complex.re Complex.add_re Complex.zero_re fun a r => by simp
  have him := hpart Complex.im Complex.add_im Complex.zero_im fun a r => by simp
  -- Fourier coefficients
  have hcoeff : ∀ (g : ℂ → ℝ), (∀ t, ∑ j ∈ range (n + 1), g (A.coeff j) * p (t + j * h) = 0) →
      ∀ m : ℤ, ∑ j ∈ range (n + 1), (g (A.coeff j) : ℂ) *
        (cexp (-(kernelExp T m * h)) ^ j * coeff hT p m) = 0 := fun g hg m => by
    have h0 : coeff hT (fun t => ∑ j ∈ range (n + 1), g (A.coeff j) * p (t + j * h)) m = 0 := by
      simp only [hg]
      rw [coeff_eq_integral]; simp
    have hs := LTI.HarmonicTransfer.coeff_sum hT (range (n + 1)) (fun j => g (A.coeff j))
      (f := fun (j : ℕ) t => p (t + j * h)) (fun j => by fun_prop) m
    rw [hs] at h0
    rw [← h0]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_shift hT hper, ← Complex.exp_nat_mul]
    congr 3
    push_cast
    ring
  have heval : ∀ m : ℤ, A.eval (cexp (-(kernelExp T m * h))) * coeff hT p m = 0 := fun m => by
    have h1 := hcoeff _ hre m
    have h2 := hcoeff _ him m
    rw [eval_eq_sum_range, hA, natDegree_pronyPoly, sum_mul]
    have : ∀ j ∈ range (n + 1), (pronyPoly w).coeff j * cexp (-(kernelExp T m * h)) ^ j *
        coeff hT p m = ((pronyPoly w).coeff j).re * (cexp (-(kernelExp T m * h)) ^ j *
          coeff hT p m) + ((pronyPoly w).coeff j).im * (cexp (-(kernelExp T m * h)) ^ j *
          coeff hT p m) * I := fun j _ => by
      conv_lhs => rw [← Complex.re_add_im ((pronyPoly w).coeff j)]
      ring
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, h1, h2]
    simp
  have hA0 : A ≠ 0 := (pronyPoly_monic w).ne_zero
  have hsub : {m : ℤ | coeff hT p m ≠ 0} ⊆
      (fun m : ℤ => cexp (-(kernelExp T m * h))) ⁻¹' (A.roots.toFinset : Set ℂ) :=
    fun m hm => by
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      exact (mem_roots hA0).2 ((mul_eq_zero.1 (heval m)).resolve_right hm)
  exact hinf (((A.roots.toFinset.finite_toSet).preimage
    (shiftPhase_injective hT hirr).injOn).subset hsub)

end IncommensurateSampling
end powerlib.Signal
