import theorem.ParametricResonance.ForcedOrbitAllOrders
import theorem.ParametricResonance.AllOrdersIdentification

/-! # The critical exponent of a power-series monodromy depends continuously on its coefficients

`SeriesAllOrders.seriesKappa F T E k` is the `k`-th Taylor coefficient `κₖ` of the critical
exponent of the frame monodromy of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`, and
`SeriesAllOrders.physSeries P Q A_s ω A₀' A₁ R` the frame coefficients of the variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)`. This file proves the two properties a truncation
argument needs.

* Finitely many grades (`seriesCoeff_congr`, `effCoeff_congr`, `seriesKappa_congr`,
  `physSeries_kappa_congr`): `Zₙ` depends only on `F₀ … F_{n−1}`, the effective coefficient
  `Fₘ = effCoeff φ m` only on `φ₀ … φ_{m+1}`, hence `κₖ` only on `F₀ … Fₖ`, and in physical
  coordinates only on the remainder grades `R₀ … R_{k−1}`: an infinite remainder series
  `∑ₙ εⁿ Rₙ` and its truncation `∑_{n<k} εⁿ Rₙ` have the same `κ₀ … κₖ`.
* Continuity (`tendsto_seriesCoeff`, `tendsto_effCoeff`, `tendsto_kappaCoeff`,
  `tendsto_seriesKappa`, `tendsto_physSeries_kappa`): if `Fᵐⱼ(t) → Fⱼ(t)` for every `t ∈ [0, T]`
  with a bound uniform in `m` and `t` (dominated convergence; uniform convergence is not
  needed) and `Fᵐ₀ = F₀`, then `κₖ(Fᵐ) → κₖ(F)`, together with the trace and determinant
  coefficients `τₖ`, `δₖ` of the effective matrix; in physical coordinates it suffices that
  `Rᵐₙ → Rₙ` boundedly and pointwise on `[0, T]` for `n < k`. Trigonometric approximations of
  continuous remainders (Fejér means, Fourier partial sums of absolutely summable series)
  are of this kind.

Scope.
* Generic: matrices on finite index types with the operator `L∞` norm; continuous coefficients;
  sequential convergence along any countably generated filter; `T ≥ 0`, physical coordinates
  with `T = 2π/ω`, `ω > 0`. No hypothesis on the boundary or on `ρ(e^{TA_s})`: these are
  properties of the coefficient maps, not verdicts.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/CoupledAllOrders.lean` (Scope: remainders
with infinitely many harmonics or grades need "a truncation of the Fourier and of the `ε`
series"); `SeriesAllOrders.seriesCoeff_succ`, `SeriesAllOrders.seriesCoeff_regular`,
`CriticalBranch.ricCoeff_eq`, `AllOrdersIdentification.kappaCoeff_congr`,
`AllOrdersIdentification.detCoeff_congr`, `RemainderSecond.norm_frameConj_le`, Mathlib
`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`.

Results.
* `seriesCoeff_congr`, `tendsto_seriesCoeff` — the transition coefficients `Zₙ`.
* `tendsto_effCoeff`, `effCoeff_congr`, `tendsto_kappaCoeff` — the reduction to the critical block.
* `seriesKappa_congr`, `tendsto_seriesKappa` — the critical exponent of a power series.
* `physSeries_kappa_congr`, `tendsto_physSeries_kappa` — in physical coordinates.

Corrections.
None: new results.

Family and connection conclusions.
None: static evidence on linear periodic systems (Taylor coefficients of Floquet exponents).
-/

noncomputable section
namespace powerlib.ParametricResonance.SeriesContinuity

open Matrix Filter Topology Set Finset
open scoped Matrix.Norms.Operator Interval
open CriticalBranch SeriesAllOrders
open AllOrdersIdentification (kappaCoeff_congr detCoeff_congr)
open BlockAveraging (Fzc Psi PsiInv clampT)
open RemainderSecond (frameConj)

/-! ## The transition coefficients -/

section Series

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `Zₙ` depends only on `F₀ … F_{n−1}`. -/
@[tmio T, powerlib_foundation] theorem seriesCoeff_congr {F F' : ℕ → ℝ → Matrix X X ℝ} {n : ℕ}
    (h : ∀ j < n, F j = F' j) : seriesCoeff F n = seriesCoeff F' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · funext t
      rw [seriesCoeff_zero, seriesCoeff_zero]
    · funext t
      rw [seriesCoeff_succ, seriesCoeff_succ]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      rw [h k (by omega), ih (n - k) (by omega) fun j hj => h j (by omega)]

/-- **The transition coefficients depend continuously on the series.** If the continuous
coefficients `Fᵐⱼ` (`j < K`) are bounded by `B` on `[0, T]` uniformly in `m` and converge
pointwise on `[0, T]` to `Fⱼ`, then `Zₙ(Fᵐ)(t) → Zₙ(F)(t)` for `n ≤ K`, `t ∈ [0, T]`
(dominated convergence in `Zₙ₊₁(t) = ∑_{k ≤ n} ∫₀ᵗ F_k Z_{n−k}`). -/
@[tmio T, powerlib_foundation] theorem tendsto_seriesCoeff {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Fm : ι → ℕ → ℝ → Matrix X X ℝ} {F : ℕ → ℝ → Matrix X X ℝ}
    (hFm : ∀ i j, Continuous (Fm i j)) {T B : ℝ} {K : ℕ}
    (hb : ∀ i, ∀ j < K, ∀ t ∈ Icc 0 T, ‖Fm i j t‖ ≤ B)
    (hl : ∀ j < K, ∀ t ∈ Icc 0 T, Tendsto (fun i => Fm i j t) l (𝓝 (F j t))) :
    ∀ n ≤ K, ∀ t ∈ Icc 0 T,
      Tendsto (fun i => seriesCoeff (Fm i) n t) l (𝓝 (seriesCoeff F n t)) := by
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hsub : ∀ t ∈ Icc 0 T, ∀ s ∈ Ι (0 : ℝ) t, s ∈ Icc 0 T := fun t ht s hs => by
    rw [Set.uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have key : ∀ n ≤ K, (∃ M, 0 ≤ M ∧ ∀ i, ∀ t ∈ Icc 0 T, ‖seriesCoeff (Fm i) n t‖ ≤ M) ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun i => seriesCoeff (Fm i) n t) l (𝓝 (seriesCoeff F n t)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | n
      · refine ⟨⟨‖(1 : Matrix X X ℝ)‖, norm_nonneg _, fun i t _ => by rw [seriesCoeff_zero]⟩,
          fun t _ => ?_⟩
        simp only [seriesCoeff_zero]
        exact tendsto_const_nhds
      · have ih' := fun k : Fin (n + 1) => ih (n - k) (by omega) (by omega)
        choose hM hlim using ih'
        choose M hM0 hM using hM
        have hint : ∀ i, ∀ k : Fin (n + 1), ∀ t ∈ Icc 0 T, ∀ s ∈ Ι (0 : ℝ) t,
            ‖Fm i k s * seriesCoeff (Fm i) (n - k) s‖ ≤ B' * M k := fun i k t ht s hs => by
          have hs' := hsub t ht s hs
          refine (norm_mul_le _ _).trans (mul_le_mul ((hb i k (by omega) s hs').trans
            (le_max_left _ _)) (hM k i s hs') (norm_nonneg _) hB0)
        refine ⟨⟨∑ k : Fin (n + 1), B' * M k * max T 0,
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hB0 (hM0 k)) (le_max_right _ _),
          fun i t ht => ?_⟩, fun t ht => ?_⟩
        · rw [seriesCoeff_succ]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          calc ‖∫ s in (0 : ℝ)..t, Fm i k s * seriesCoeff (Fm i) (n - k) s‖
              ≤ B' * M k * |t - 0| :=
                intervalIntegral.norm_integral_le_of_norm_le_const (hint i k t ht)
            _ ≤ B' * M k * max T 0 := by
                rw [sub_zero, abs_of_nonneg ht.1]
                exact mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _))
                  (mul_nonneg hB0 (hM0 k))
        · have e : ∀ G : ℕ → ℝ → Matrix X X ℝ, seriesCoeff G (n + 1) t =
              ∑ k : Fin (n + 1), ∫ s in (0 : ℝ)..t, G k s * seriesCoeff G (n - k) s :=
            fun G => seriesCoeff_succ G n t
          simp only [e]
          refine tendsto_finsetSum _ fun k _ => ?_
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (fun _ => B' * M k) (Eventually.of_forall fun i => ?_)
            (Eventually.of_forall fun i => MeasureTheory.ae_of_all _ fun s hs => hint i k t ht s hs)
            intervalIntegrable_const (MeasureTheory.ae_of_all _ fun s hs => ?_)
          · exact (intervalIntegrable_iff.1 (((hFm i k).mul
              (seriesCoeff_regular (hFm i) (n - k)).1).intervalIntegrable 0 t)).aestronglyMeasurable
          · have hs' := hsub t ht s hs
            exact (hl k (by omega) s hs').mul (hlim k s hs')
  exact fun n hn => (key n hn).2

end Series

/-! ## The reduction to the critical block -/

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- Products of convergent rectangular matrices converge. -/
@[tmio T, powerlib_foundation] private theorem tendsto_mmul {ι : Type*} {l : Filter ι}
    {m p : Type*} {A : ι → Matrix m Y ℝ} {B : ι → Matrix Y p ℝ} {A₀ : Matrix m Y ℝ}
    {B₀ : Matrix Y p ℝ} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun i => A i * B i) l (𝓝 (A₀ * B₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

/-- **The reduction to the critical block is continuous.** If `φᵐₙ → φₙ` for `n ≤ K` and
`φᵐ₀ = φ₀`, the Riccati coefficients `ricCoeff` and the critical coefficients `critCoeff` of
`φᵐ` converge to those of `φ` up to order `K` (`CriticalBranch.ricCoeff_eq`). -/
@[tmio T, powerlib_foundation] theorem tendsto_effCoeff {ι : Type*} {l : Filter ι}
    {φm : ι → ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {K : ℕ} (h0 : ∀ i, φm i 0 = φ 0) (hl : ∀ n ≤ K, Tendsto (fun i => φm i n) l (𝓝 (φ n))) :
    ∀ n ≤ K, Tendsto (fun i => critCoeff (φm i) n) l (𝓝 (critCoeff φ n)) ∧
      Tendsto (fun i => ricCoeff (φm i) n) l (𝓝 (ricCoeff φ n)) := by
  have hb : ∀ n ≤ K, Tendsto (fun i => (φm i n).toBlocks₁₁) l (𝓝 (φ n).toBlocks₁₁) ∧
      Tendsto (fun i => (φm i n).toBlocks₁₂) l (𝓝 (φ n).toBlocks₁₂) ∧
      Tendsto (fun i => (φm i n).toBlocks₂₁) l (𝓝 (φ n).toBlocks₂₁) ∧
      Tendsto (fun i => (φm i n).toBlocks₂₂) l (𝓝 (φ n).toBlocks₂₂) := fun n hn =>
    ⟨((continuous_id.matrix_submatrix Sum.inl Sum.inl).tendsto _).comp (hl n hn),
      ((continuous_id.matrix_submatrix Sum.inl Sum.inr).tendsto _).comp (hl n hn),
      ((continuous_id.matrix_submatrix Sum.inr Sum.inl).tendsto _).comp (hl n hn),
      ((continuous_id.matrix_submatrix Sum.inr Sum.inr).tendsto _).comp (hl n hn)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hc : Tendsto (fun i => critCoeff (φm i) n) l (𝓝 (critCoeff φ n)) := by
      have e : ∀ ψ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ, critCoeff ψ n =
          (ψ n).toBlocks₁₁ - ∑ c : Fin n, (ψ (n - c)).toBlocks₁₂ * ricCoeff ψ c := fun ψ => rfl
      simp only [e]
      refine (hb n hn).1.sub (tendsto_finsetSum _ fun c _ => ?_)
      have hc' := c.isLt
      exact tendsto_mmul (hb (n - c) (by omega)).2.1 (ih c hc' (by omega)).2
    refine ⟨hc, ?_⟩
    have hc2 : ∀ m ≤ n, Tendsto (fun i => critCoeff (φm i) m) l (𝓝 (critCoeff φ m)) :=
      fun m hm => by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact hc
        · exact (ih m hlt (by omega)).1
    have e : ∀ i, ricCoeff (φm i) n = (1 + (φ 0).toBlocks₂₂)⁻¹ * ((φm i n).toBlocks₂₁ -
        ∑ b : Fin n, ((φm i (n - b)).toBlocks₂₂ * ricCoeff (φm i) b -
          ricCoeff (φm i) b * critCoeff (φm i) (n - b))) := fun i => by
      rw [ricCoeff_eq, h0 i]
    simp only [e]
    rw [ricCoeff_eq]
    refine tendsto_mmul tendsto_const_nhds ((hb n hn).2.2.1.sub
      (tendsto_finsetSum _ fun b _ => ?_))
    have hb' := b.isLt
    exact (tendsto_mmul (hb (n - b) (by omega)).2.2.2 (ih b hb' (by omega)).2).sub
      (tendsto_mmul (ih b hb' (by omega)).2 (hc2 (n - b) (by omega)))

/-- The effective coefficient `Fₘ = effCoeff φ m` depends only on `φ₀ … φ_{m+1}`. -/
@[tmio T, powerlib_foundation] theorem effCoeff_congr
    {φ φ' : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {m : ℕ} (h : ∀ n ≤ m + 1, φ n = φ' n) :
    effCoeff φ m = effCoeff φ' m := by
  have ht := (tendsto_effCoeff (l := (atTop : Filter ℕ)) (φm := fun _ => φ') (φ := φ)
    (K := m + 1) (fun _ => (h 0 (by omega)).symm)
    (fun n hn => by rw [h n hn]; exact tendsto_const_nhds) (m + 1) le_rfl).1
  rw [effCoeff, effCoeff, tendsto_nhds_unique ht tendsto_const_nhds]

/-- **The critical-exponent coefficients are continuous in the trace and determinant
coefficients.** If `τᵐ₀ = τ₀`, `τᵐⱼ → τⱼ` and `δᵐⱼ → δⱼ` for `j ≤ K`, then
`kappaCoeff τᵐ δᵐ k → kappaCoeff τ δ k` for `k ≤ K` (no hypothesis `τ₀ ≠ 0`: the division is by
the fixed `τ₀`). -/
@[tmio T, powerlib_foundation] theorem tendsto_kappaCoeff {ι : Type*} {l : Filter ι}
    {τm δm : ι → ℕ → ℝ} {τ δ : ℕ → ℝ} {K : ℕ} (h0 : ∀ i, τm i 0 = τ 0)
    (hτ : ∀ j ≤ K, Tendsto (fun i => τm i j) l (𝓝 (τ j)))
    (hδ : ∀ j ≤ K, Tendsto (fun i => δm i j) l (𝓝 (δ j))) :
    ∀ k ≤ K, Tendsto (fun i => kappaCoeff (τm i) (δm i) k) l (𝓝 (kappaCoeff τ δ k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · simp only [kappaCoeff]
      exact tendsto_const_nhds
    · have e : ∀ i, kappaCoeff (τm i) (δm i) (k + 1) = (δm i (k + 1) +
          ∑ a : Fin k, (kappaCoeff (τm i) (δm i) (a + 1) * kappaCoeff (τm i) (δm i) (k - a) -
            τm i (k - a) * kappaCoeff (τm i) (δm i) (a + 1))) / τ 0 := fun i => by
        rw [kappaCoeff, h0 i]
      simp only [e]
      rw [kappaCoeff]
      refine ((hδ (k + 1) hk).add (tendsto_finsetSum _ fun a _ => ?_)).div_const _
      have ha := a.isLt
      exact ((ih (a + 1) (by omega) (by omega)).mul (ih (k - a) (by omega) (by omega))).sub
        ((hτ (k - a) (by omega)).mul (ih (a + 1) (by omega) (by omega)))

end Frame

/-! ## The critical exponent -/

section Kappa

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **`κₖ` depends only on `F₀ … Fₖ`** (`seriesCoeff_congr`, `effCoeff_congr`,
`AllOrdersIdentification.kappaCoeff_congr`). -/
@[tmio T, powerlib_foundation] theorem seriesKappa_congr
    {F F' : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {k : ℕ} (h : ∀ j ≤ k, F j = F' j)
    (T : ℝ) (E : Matrix Y Y ℝ) : seriesKappa F T E k = seriesKappa F' T E k := by
  have hφ : ∀ n ≤ k + 1, seriesFrameCoeff F T E n = seriesFrameCoeff F' T E n := fun n hn => by
    simp only [seriesFrameCoeff]
    rw [seriesCoeff_congr fun j hj => h j (by omega)]
  have he : ∀ j ≤ k, effCoeff (seriesFrameCoeff F T E) j = effCoeff (seriesFrameCoeff F' T E) j :=
    fun j hj => effCoeff_congr fun n hn => hφ n (by omega)
  exact kappaCoeff_congr k (fun j hj => by simp only [he j hj])
    (fun j hj => detCoeff_congr fun i hi => he i (by omega))

/-- **The critical exponent depends continuously on the coefficients.** Let `Fᵐⱼ`, `Fⱼ` be
continuous, `Fᵐ₀ = F₀`, `‖Fᵐⱼ(t)‖ ≤ B` for `j ≤ K`, `t ∈ [0, T]` (uniformly in `m`), and
`Fᵐⱼ(t) → Fⱼ(t)` for `j ≤ K`, `t ∈ [0, T]`. Then for `k ≤ K` the trace and determinant
coefficients `τₖ = tr Fₖ`, `δₖ = detCoeff F k` of the effective matrix converge, and so does
`κₖ(Fᵐ) → κₖ(F)` (`tendsto_seriesCoeff`, `tendsto_effCoeff`, `tendsto_kappaCoeff`). -/
@[tmio T, powerlib_foundation] theorem tendsto_seriesKappa {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Fm : ι → ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hFm : ∀ i j, Continuous (Fm i j))
    {T B : ℝ} (hT : 0 ≤ T) (E : Matrix Y Y ℝ) {K : ℕ} (h0 : ∀ i, Fm i 0 = F 0)
    (hb : ∀ i, ∀ j ≤ K, ∀ t ∈ Icc 0 T, ‖Fm i j t‖ ≤ B)
    (hl : ∀ j ≤ K, ∀ t ∈ Icc 0 T, Tendsto (fun i => Fm i j t) l (𝓝 (F j t))) :
    ∀ k ≤ K, Tendsto (fun i => seriesKappa (Fm i) T E k) l (𝓝 (seriesKappa F T E k)) ∧
      Tendsto (fun i => (effCoeff (seriesFrameCoeff (Fm i) T E) k).trace) l
        (𝓝 (effCoeff (seriesFrameCoeff F T E) k).trace) ∧
      Tendsto (fun i => detCoeff (effCoeff (seriesFrameCoeff (Fm i) T E)) k) l
        (𝓝 (detCoeff (effCoeff (seriesFrameCoeff F T E)) k)) := by
  have hZ := tendsto_seriesCoeff hFm (K := K + 1) (fun i j hj => hb i j (by omega))
    (fun j hj => hl j (by omega))
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hφ : ∀ n ≤ K + 1, Tendsto (fun i => seriesFrameCoeff (Fm i) T E n) l
      (𝓝 (seriesFrameCoeff F T E n)) := fun n hn => tendsto_const_nhds.mul (hZ n hn T hTm)
  have hφ0 : ∀ i, seriesFrameCoeff (Fm i) T E 0 = seriesFrameCoeff F T E 0 := fun i => by
    simp only [seriesFrameCoeff, seriesCoeff_zero]
  have hφ1 : ∀ i, seriesFrameCoeff (Fm i) T E 1 = seriesFrameCoeff F T E 1 := fun i => by
    simp only [seriesFrameCoeff]
    rw [seriesCoeff_congr (F' := F) fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h0 i]
  have hc := tendsto_effCoeff hφ0 hφ
  have he : ∀ j ≤ K, Tendsto (fun i => effCoeff (seriesFrameCoeff (Fm i) T E) j) l
      (𝓝 (effCoeff (seriesFrameCoeff F T E) j)) := fun j hj => (hc (j + 1) (by omega)).1.neg
  have en : ∀ {f : ι → Matrix (Fin 2) (Fin 2) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ},
      Tendsto f l (𝓝 M) → ∀ x y : Fin 2, Tendsto (fun i => f i x y) l (𝓝 (M x y)) :=
    fun h x y => ((continuous_id.matrix_elem x y).tendsto _).comp h
  have hτ : ∀ j ≤ K, Tendsto (fun i => (effCoeff (seriesFrameCoeff (Fm i) T E) j).trace) l
      (𝓝 (effCoeff (seriesFrameCoeff F T E) j).trace) := fun j hj =>
    ((continuous_id.matrix_trace).tendsto _).comp (he j hj)
  have hδ : ∀ j ≤ K, Tendsto (fun i => detCoeff (effCoeff (seriesFrameCoeff (Fm i) T E)) j) l
      (𝓝 (detCoeff (effCoeff (seriesFrameCoeff F T E)) j)) := fun j hj => by
    simp only [detCoeff]
    refine tendsto_finsetSum _ fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    have h1 := he a (by omega)
    have h2 := he (j - a) (by omega)
    exact ((en h1 0 0).mul (en h2 1 1)).sub ((en h1 0 1).mul (en h2 1 0))
  refine fun k hk => ⟨?_, hτ k hk, hδ k hk⟩
  unfold seriesKappa
  refine tendsto_kappaCoeff
    (τm := fun i k => (effCoeff (seriesFrameCoeff (Fm i) T E) k).trace)
    (δm := fun i => detCoeff (effCoeff (seriesFrameCoeff (Fm i) T E))) (fun i => ?_)
    hτ hδ k hk
  have e := effCoeff_congr (m := 0) (φ := seriesFrameCoeff (Fm i) T E)
    (φ' := seriesFrameCoeff F T E) fun n hn => by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact hφ0 i
      · exact hφ1 i
  simp only [e]

end Kappa

/-! ## Physical coordinates -/

section Physical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
/-- **`κₖ` in physical coordinates depends only on the remainder grades `R₀ … R_{k−1}`**: the
variational matrices `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` and
`… + ε² ∑ₙ εⁿ R'ₙ(t)` with `Rⱼ = R'ⱼ` for `j < k` have the same `κ₀ … κₖ`; in particular an
infinite remainder series and its truncation `∑_{n<k} εⁿ Rₙ` (`seriesKappa_congr`). -/
@[tmio T, powerlib_foundation] theorem physSeries_kappa_congr (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R R' : ℕ → ℝ → Matrix X X ℝ} {k : ℕ} (h : ∀ j < k, R j = R' j)
    (T : ℝ) (E : Matrix Y Y ℝ) :
    seriesKappa (physSeries P Q As ω A0' A1 R) T E k =
      seriesKappa (physSeries P Q As ω A0' A1 R') T E k :=
  seriesKappa_congr (fun j hj => by
    rcases j with _ | j
    · rfl
    · simp only [physSeries, h j (by omega)]) T E

/-- **The critical exponent in physical coordinates depends continuously on the remainders.**
Let `Rᵐₙ` be continuous with `‖Rᵐₙ(t)‖ ≤ B` and `Rᵐₙ(t) → Rₙ(t)` for `n < K`,
`t ∈ [0, T]`, `T = 2π/ω`, `ω > 0` (bounded pointwise convergence; e.g. uniform convergence of
trigonometric approximations). Then for `k ≤ K` the coefficients
`κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ Rᵐ) T E k` converge to those of `R`, and so do
the trace and determinant coefficients `τₖ`, `δₖ` of the effective matrix
(`tendsto_seriesKappa`; `F₀ = Fzc …` does not depend on the remainders). -/
@[tmio T, powerlib_foundation] theorem tendsto_physSeries_kappa {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Rm : ι → ℕ → ℝ → Matrix X X ℝ} {R : ℕ → ℝ → Matrix X X ℝ}
    (hRm : ∀ i n, Continuous (Rm i n)) {B : ℝ} {K : ℕ}
    (hb : ∀ i, ∀ n < K, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm i n t‖ ≤ B)
    (hl : ∀ n < K, ∀ t ∈ Icc 0 (2 * Real.pi / ω), Tendsto (fun i => Rm i n t) l (𝓝 (R n t)))
    (E : Matrix Y Y ℝ) :
    ∀ k ≤ K, Tendsto (fun i => seriesKappa (physSeries P Q As ω A0' A1 (Rm i))
      (2 * Real.pi / ω) E k) l (𝓝 (seriesKappa (physSeries P Q As ω A0' A1 R)
        (2 * Real.pi / ω) E k)) ∧
      Tendsto (fun i => (effCoeff (seriesFrameCoeff (physSeries P Q As ω A0' A1 (Rm i))
        (2 * Real.pi / ω) E) k).trace) l (𝓝 (effCoeff (seriesFrameCoeff
          (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) E) k).trace) ∧
      Tendsto (fun i => detCoeff (effCoeff (seriesFrameCoeff (physSeries P Q As ω A0' A1 (Rm i))
        (2 * Real.pi / ω) E)) k) l (𝓝 (detCoeff (effCoeff (seriesFrameCoeff
          (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) E)) k)) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, -, hMF⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  have hQRP : ∀ i n, Continuous (fun t => Q * Rm i n t * P) := fun i n =>
    (continuous_const.matrix_mul (hRm i n)).matrix_mul continuous_const
  refine tendsto_seriesKappa (B := max MF (CP * (‖Q‖ * max B 0 * ‖P‖) * CP)) (fun i j => ?_)
    hT.le E (fun i => rfl) (fun i j hj t ht => ?_) (fun j hj t ht => ?_)
  · rcases j with _ | j
    · exact BlockAveraging.continuous_Fzc 0 0 ω T As _ _
    · exact RemainderSecond.continuous_frameConj ω T As (hQRP i j)
  · rcases j with _ | j
    · exact (hMF t).trans (le_max_left _ _)
    · have hb' : ∀ s ∈ Icc 0 T, ‖Q * Rm i j s * P‖ ≤ ‖Q‖ * max B 0 * ‖P‖ := fun s hs =>
        calc ‖Q * Rm i j s * P‖ ≤ ‖Q‖ * ‖Rm i j s‖ * ‖P‖ :=
              (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ ‖Q‖ * max B 0 * ‖P‖ := by
              gcongr
              exact (hb i j (by omega) s hs).trans (le_max_left _ _)
      exact (RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP hb' t).trans
        (le_max_right _ _)
  · rcases j with _ | j
    · exact tendsto_const_nhds
    · have hc := BlockAveraging.clampT_mem hT.le t
      show Tendsto (fun i => PsiInv ω As (clampT T t) * (Q * Rm i j (clampT T t) * P) *
        Psi ω As (clampT T t)) l (𝓝 (PsiInv ω As (clampT T t) * (Q * R j (clampT T t) * P) *
          Psi ω As (clampT T t)))
      exact (tendsto_const_nhds.mul (tendsto_mmul (tendsto_mmul tendsto_const_nhds
        (hl j (by omega) _ hc)) tendsto_const_nhds)).mul tendsto_const_nhds

end Physical

end powerlib.ParametricResonance.SeriesContinuity
