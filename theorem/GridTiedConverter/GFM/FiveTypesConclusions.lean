import theorem.GridTiedConverter.GFM.FiveTypesLinks
import theorem.GridTiedConverter.GFM.PSCPump
import theorem.Criteria.Hurwitz2

/-! # The five GFM + GFL systems: the conclusions, the corrections and the practical procedure

The structural content of §2 (conclusions 1–6), §3, §4 and §5 of the five-types document, read
against the library. The two model-level facts of conclusion 1 are proved here on the coupled
models of `GFM.FiveTypes`: the droop's synchronous subsystem against a stiff grid has its
oscillatory roots at real part exactly `−ω_c/2` (`Droop.Params.sync_root_re`); the angle loop
of the stiff-DC dVOC is first order with a single real root (`DVOC.Params.stiffDC_angle`), but
its angle–amplitude pair `(δ, E)` against a stiff grid has the characteristic polynomial
`s² + 2η(1/X + α)s + (η/X)²(1 + 2αX + (V sin δ₀)²)` and is oscillatory exactly when
`(V sin δ₀)² > (αX)²` (`DVOC.Params.stiffDC_amplitude`, `DVOC.Params.stiffDC_oscillatory`). The
generic statements are in `ParametricResonance.PumpMetrics`, `ParametricResonance.TongueQuadratic`
(tongue tip), `ParametricResonance.SecondOrderShift` (`s₂`) and
`ParametricResonance.DissipativeModulation`; the docstring below lists, claim by claim, what is
proved, what is corrected and what stays numerical.

Model boundary.
* Droop: the `(δ_g, p_f)` rows of `FiveTypes.Droop.Params.field` with `q_f`, the grid input `w`
  (stiff grid) and the GFL state frozen (`rows_eq_droopField`), any differentiable port power
  `P = Droop.Params.portPower`; it is the PSC loop of `PSCCore` with `k = m_p`, `ω_f = ω_c`.
  In the coupled model (`q_f`, GFL and network moving) `−ω_c/2` is not exact: the source's own
  `−5.97 s⁻¹` against `ω_c/2 = 6.0 s⁻¹` is numerical evidence of that.
* Stiff-DC dVOC, angle loop: the dVOC core (`DVOC.Params.toCore`, `E = 1`, GFL current frozen in
  the grid frame, `rows_eq_core`) with `v₁ ≡ 1` and `x_I` frozen; only the angle row.
* Stiff-DC dVOC, `(δ, E)` pair: the `δ` and `E` rows of `FiveTypes.DVOC.Params.rows` with
  `v₁ ≡ 1`, `x_I` frozen, a lossless network `Z₁ + Z_g = jX` (`X ≠ 0`) and a real Thevenin source
  `v_g + Z_g I₂ = V` (stiff grid, GFL current frozen in the grid frame), at the equilibria with
  `E₀ = 1` (`V cos δ₀ = 1`, zero reactive power at unit amplitude). Equilibria with `E₀ ≠ 1`, a
  resistive network and the motion of the GFL and of `v₁` are not covered.
* Numerical evidence of the source (calibration, `tab:setup`, `tab:principal`, `tab:combo`,
  `tab:types`, the `C`-band table of conclusion 4, the percentages of conclusions 3 and 6, the
  467-design scan, the `(v₁, v₁)`-zeroing experiment, the threshold values in degrees): computed
  by `gfm5_scripts` (JAX, Floquet), not provable here.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3, §2
(conclusions 1–6), §3 (各类 GFM 的细节), §4 (对前文结论的修正) items 1–3, §5 (实用流程) steps 1–4;
`gfm5_scripts/metrics.py`, `frame.py`, `models.py`.

Results.
* `Droop.Params.sync_root_re` — Jacobian `[[0, −m_p], [ω_c K, −ω_c]]` of the frozen droop rows
  and `Re s = −ω_c/2` for every non-real characteristic root (`PSCCore.root_re`).
* `DVOC.Params.stiffDC_angle` — the stiff-DC angle loop has the scalar linearization `−ηK` and
  the single real root `−ηK`.
* `DVOC.Params.stiffDC_amplitude` — the stiff-DC `(δ, E)` pair at `E₀ = 1`: rows, Jacobian
  `[[−η/X, ηS/X], [−ηS/X, −η/X − 2ηα]]` (`S = V sin δ₀`), characteristic polynomial, and all
  roots real iff `S² ≤ (αX)²`.
* `DVOC.Params.stiffDC_oscillatory` — an equilibrium (`η = α = 1`, `X = 1`, `V = 5/3`,
  `cos δ₀ = 3/5`, `P₀ = 4/3`) with the characteristic root `−2 + j√7/3`.
* Claim by claim (P proved, C corrected, N numerical):
  - §1.3 `η = cos(arg K/2)`, principal `η ≡ 1`: P (`Combination.efficiency`,
    `Combination.efficiency_mem`, `PumpMetrics.efficiency_sumK_self`,
    `PumpMetrics.efficiency_mem_Ioo_iff`). `ε₁ = 2√(2σ_lσ_m/(|K| + Re K))`: P
    (`Combination.tipEps`, `Combination.charFun_tip`). `χ = ε₁² Re s₂/σ`: P as the tip of the
    second-order slow flow (`TongueQuadratic` `growth_eq`, `secondOrder_tip`) and at Floquet
    level for a modal periodic system (`SecondOrderTip`: `SecondOrderAveraging.Data.tip_threshold`,
    `tip_stable2`, `tip_unstable2`; uniformly over a compact `σ₂`-range, threshold `c + O(ε)`:
    `tip_threshold_unif`, `tip_threshold_compact`), with the coefficient corrected (C below);
    `s₂` P as the diagonal of the mean second-order coefficient (`SecondOrderShift.s2`,
    `meanSecond_diag`, `nearId_identity`, `floquet_transfer`,
    `SecondOrderAveraging.pump_Nhat_diag`) and as the exponent `λ_m + ε²s₂(m) + O(ε³)` of a simple
    mode of a Mathieu-type system (`SecondOrderSimple`: `simple_mode_mathieu`), the values N. `C`: P
    (`PumpMetrics.cancelIndex`). Participation and GFM row share: definitions P
    (`PumpMetrics.partShare`, `AnglePump.rowShare`), values N. `κ`,
    `κ_bal`, `ε_F/ε₁`, exchange and non-resonant ratios: N.
  - Conclusion 1: droop P (`sync_root_re`, with C: exact for the frozen subsystem only); stiff-DC
    dVOC P for the angle loop (`stiffDC_angle`) and C for the `(δ, E)` pair (`stiffDC_amplitude`,
    `stiffDC_oscillatory`, below); ownership classes and participation values N; "combination
    resonances between two machines only in systems with GFM-own lightly damped modes" N (a
    reading of the seven modes, not a theorem).
  - Conclusion 2 (units): P for the invariance of `g`, `K±` and the thresholds under any real
    similarity (`Element.pump_similar`, `Combination.sumK_similar`, `Combination.diffK_similar`),
    of every `Γ_ik` and `C` under a real diagonal similarity (`PumpMetrics.contribution_diagonal`,
    `PumpMetrics.cancelIndex_diagonal`), of the participation shares
    (`PumpMetrics.partShare_scale`); `κ = 4.9–41`, `κ_bal = 1.15–1.83` and "thresholds not
    amplified by non-normality" N.
  - Conclusion 3: P for the split `g = GFM part + GFL part` and shares adding to one
    (`FiveTypes.gfm_gfl_rowPart`, `AnglePump.rowShare_add_compl`) and for "rows carrying the whole
    modulation have share 1" (`PumpMetrics.rowShare_eq_one`); 86%–103%, ≤ 4%, 25% N.
  - Conclusion 4: P for `C ≥ 1` (`PumpMetrics.one_le_cancelIndex`), its equality case
    (`PumpMetrics.cancelIndex_eq_one_iff`) and the corrected threshold (`TongueQuadratic`
    `tipRatio_eq`, `secondOrder_tip`, `tipRatio_lt_one_iff`, `tendsto_tipRatio`; at Floquet level
    `SecondOrderAveraging.Data.tip_threshold`, `tip_threshold_unif`), with C below;
    the bands `C ≲ 2`, `C ≳ 5` and `4.02°` vs `4.06°` N (empirical, as the source says).
  - Conclusion 5: P (`DissipativeModulation.dissipative_counterexample`: Hamiltonian `A₀`, equal
    Krein signs, one modulated diagonal damping element, `η(K±) ∈ (0, 1)`; also
    `NetworkOscillator.counterexample`, `NetworkOscillator.damping_counterexample`); the matching
    and dVOC `η` values and the 0°–170° spread N.
  - Conclusion 6: P for the Mathieu type (`PumpMetrics.mathieu_type`,
    `PumpMetrics.cancelIndex_single`), for the dissipative cross terms
    (`DissipativeModulation.sumK_kreinLeft_add`, `DissipativeModulation.diffK_kreinLeft_add`,
    `DissipativeModulation.sumK_diffK_damped`, `DissipativeModulation.efficiency_damped`), for
    dissipation inside `A₀ = (J − R)H` as a limit (`K± →` Krein value as `R → 0`, `D̂ → 0`:
    `DissipativeModulation.tendsto_sumK_diffK_dissipative`, exact bordered identity
    `DissipativeModulation.left_eq_bordered`), and for
    the modulated elements of the dVOC core: only `(δ, δ)`, `(v_dc, δ)`, `(v_dc, v_dc)`
    (`DVOCCore.jacAt_const`, `DVOCCore.modulation_eq`); the shares 99%, 75%, `3.5|g|` and the
    `(v₁, v₁)`-zeroing experiment N.
  - §3: droop `σ = ω_c/2` P (`sync_root_re`); PSC without active damping `σ_m = ω_f/2` P
    (`PSCCore.root_re`); dVOC D modulated entries P (`DVOCCore.jacAt_const`); near-degenerate
    clusters P as `ModeCluster` (`ModeCluster.cluster_unstable_iff`); all numbers of `tab:types` N.
  - §4 item 1: the criteria are P (Krein form `Krein.sumK_kreinLeft`, `Krein.diffK_kreinLeft`;
    first-order threshold `Combination.tipEps_principal`; second-order tip `secondOrder_tip`);
    which mode of which model meets them is N; end to end for each coupled model, the principal
    and the combination resonance of the forced orbit are decided by these slow flows
    (`FiveTypes.angle_principal`, `FiveTypes.angle_combination` and the per-model `principal`,
    `combination`). Item 2: P as the exact deviation formula
    (`DissipativeModulation.sumK_kreinLeft_add`), with C below. Item 3: as conclusion 2.
  - §5 step 1: `PumpMetrics.partShare` (`partShare_mem`, `partShare_add_compl`), classes N. Step 2:
    `2σ/|g|` is `Combination.tipEps_principal` and `slowFlow_threshold_iff`
    (`Element.canonical_threshold_iff`), the correction `secondOrder_tip` (Floquet level:
    `SecondOrderAveraging.Data.tip_threshold`), `C` and `χ` values N.
    Step 3: `ε = 2√(σ_lσ_m)/(√|K| η)` is `Combination.tipEps_eq` with `Combination.charFun_tip`;
    "do not presume the difference unreachable" is `dissipative_counterexample`. Step 4: diagonal
    balancing as conclusion 2; the cluster check is `ModeCluster`.

Corrections.
* Conclusion 1, droop: `σ = ω_c/2` is exact for the synchronous subsystem against a stiff grid
  with `q_f` and the GFL frozen (`sync_root_re`); in the coupled model it is approximate (the
  source's `−5.97` against `6.0`).
* Conclusion 1, stiff-DC dVOC: the order argument proves only that the angle loop alone has no
  oscillatory mode (`stiffDC_angle`). "The stiff-DC dVOC has no oscillatory mode" is false: the
  angle–amplitude pair `(δ, E)` against a stiff grid is oscillatory iff `(V sin δ₀)² > (αX)²`
  (`stiffDC_amplitude`), with damping ratio `ζ² = (1 + αX)²/(1 + 2αX + (V sin δ₀)²)`, small for a
  weak amplitude law (`α` small) and a heavy load angle; counterexample `η = α = 1`, `X = 1`,
  `V = 5/3`, `cos δ₀ = 3/5`: roots `−2 ± j√7/3` (`stiffDC_oscillatory`). "No weakest mode
  belongs to the dVOC" still rests on the 467-design scan (N).
* Conclusion 4: the second-order formula `x = (√(1 + 4χ) − 1)/(2χ)` is the unique positive root
  only for `χ ≥ 0`; for `−1/4 < χ < 0` it is the smaller of two (the threshold), for `χ < −1/4` the
  truncated model has no threshold (`TongueQuadratic` Corrections). `C` needs `g ≠ 0`. The
  precise `χ` is `ε₁² c/σ` with `c = σ₂ + Re κ₂`, `κ₂ = tipCoeff S₁ S₂` of the cluster slow flow
  `εS₁ + ε²S₂`, `S₂ = N̂₁₁` (`SecondOrderAveraging.Data.tip_threshold`; at the principal tip
  `Re κ₂ = Re N̂_mm + Re(ḡ N̂_{m m̄})/|g|`, `tipCoeff_std`), and for the variational matrix of a
  forced orbit `N̂_mm = s₂(m) + δ(m) + (L N̄₂ R)_mm` (`SecondOrderAveraging.pump_Nhat_diag`,
  `SecondOrderOrbit.orbit_simple`), where `δ(m) = Σ_{λ_k ≠ λ_m} A'_mk A'_km/(λ_m − λ_k)`,
  `A' = L A₀' R`, and `N̄₂` is the period mean of
  `N₂ = D(∂ₓF)(q₀)[(x₂, 0)] + ½D²(∂ₓF)(q₀)[(y_p, d), (y_p, d)]`, the `ε²` term of the variational
  matrix (`SecondOrderOrbit.orbitN2`, `orbit_jacobian_second`), with the second-order orbit `x₂`
  the periodic solution of `x₂' = A₀x₂ + ½D²F(q₀)[(y_p, d), (y_p, d)] + A₀'y_p`
  (`SecondOrderOrbit.orbit_x2`, `orbit_second`). `frame.py`'s `s₂` is the `A₁` part only and
  omits `δ(m)`, `(L N̄₂ R)_mm` and, at the principal tip, `Re(ḡ N̂_{m m̄})/|g|`; all vanish for a
  Mathieu-type variational matrix (`pump_Nhat_diag_mathieu`; `SecondOrderAveraging`
  Corrections). The threshold so corrected holds uniformly over a compact range of `σ₂`, up to an
  `O(ε)` band around `σ₂ = c` (`tip_threshold_unif`).
* Conclusion 6 and §4 item 2: a modulated damping alone keeps `K` real (`η ∈ {0, 1}`, possibly
  with a difference tongue); `η ∉ {0, 1}` needs damping and stiffness of the same mode pair both
  modulated (`DissipativeModulation.efficiency_damped`). The exact deviation formula is for a
  Hamiltonian `A₀`; with dissipation inside `A₀ = (J − R)H` the Krein values are only the limit
  `R → 0`, `D̂ → 0` (`DissipativeModulation.tendsto_sumK_diffK_dissipative`), so a dissipative
  `A₀` can make `K` non-real by itself.
* Conclusion 6 item 1: "real positive `K`, `C = 1`" is proved for the principal resonance of one
  modulated stiffness element (`mathieu_type`).

Family and connection conclusions.
None: static evidence (Jacobians and characteristic roots of frozen subsystems of the coupled
models) and an index of the generic results; no stability statement about a model family.
-/

noncomputable section
namespace powerlib.GFM.FiveTypes
open powerlib.Dynamics (State mk3)
open Complex

/-! ### Droop: the synchronous mode has `σ = ω_c/2` exactly -/

namespace Droop.Params

variable (p : Droop.Params)

/-- The frozen droop rows are the PSC loop of `PSCCore` (`k = m_p`, `ω_f = ω_c`) at `θ = 0`. -/
@[tmio M, powerlib_domain] private theorem toDroopVSM_eq (c : Coupling) (qf : ℝ)
    (w : Fin 2 → ℝ) (xl : Fin 4 → ℝ) :
    p.toDroopVSM c qf w xl =
      (⟨p.mp, p.ωc, p.Ps, p.portPower c qf w xl⟩ : PSCCore).droopVSM 0 := by
  simp only [toDroopVSM, PSCCore.droopVSM, one_div, sub_zero]

/-- **Conclusion 1, droop.** The synchronous subsystem of the droop against a stiff grid (the
`(δ_g, p_f)` rows with `q_f`, the grid input and the GFL state frozen,
`rows_eq_droopField`) has the Jacobian `[[0, −m_p], [ω_c K, −ω_c]]` (`K = P'(δ_g)`), and every
oscillatory characteristic root has real part exactly `−ω_c/2` (`PSCCore.root_re`): the
synchronous mode can be lightly damped only if `ω_c` is small. -/
@[tmio M, powerlib_domain] theorem sync_root_re (c : Coupling) (qf : ℝ) (w : Fin 2 → ℝ)
    (xl : Fin 4 → ℝ) {K : ℝ} {x : State 2} (hP : HasDerivAt (p.portPower c qf w xl) K (x 0)) :
    HasFDerivAt (p.toDroopVSM c qf w xl).droopField
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![0, -p.mp; p.ωc * K, -p.ωc]) x ∧
      ∀ s : ℂ, (Linear.characteristicMatrix !![0, -p.mp; p.ωc * K, -p.ωc] s).det = 0 →
        s.im ≠ 0 → s.re = -(p.ωc / 2) := by
  set d : PSCCore := ⟨p.mp, p.ωc, p.Ps, p.portPower c qf w xl⟩
  refine ⟨?_, fun s hs him => d.root_re (by rw [← d.charPoly]; exact hs) him⟩
  rw [toDroopVSM_eq]
  exact d.hasFDerivAt_field (θ := 0) (by rw [sub_zero]; exact hP)

end Droop.Params

/-! ### Stiff-DC dVOC: the angle loop is first order -/

namespace DVOC.Params

variable (p : DVOC.Params)

/-- **Conclusion 1, stiff-DC dVOC.** With the DC voltage held at `v₁ = 1` (stiff DC), `x_I`
frozen and `E = 1` (`rows_eq_core`), the angle loop `δ̇ = η(P₀ + k_{i1}x_I − p(δ − θ))` is a
scalar equation: its linearization is `−ηK` (`K = p'(δ − θ)`), and its only characteristic
root is the real number `−ηK`. It has no oscillatory mode of its own. -/
@[tmio M, powerlib_domain] theorem stiffDC_angle (c : Coupling) (V : ℝ) (Ic : ℂ) (θ xI : ℝ)
    {K δ : ℝ} (hP : HasDerivAt (portPower c V Ic) K (δ - θ)) :
    HasDerivAt (fun δ => (p.toCore c V Ic).field θ (mk3 δ 1 xI) 0) (-(p.η * K)) δ ∧
      ∀ s : ℂ, (Linear.characteristicMatrix !![-(p.η * K)] s).det = 0 →
        s = ((-(p.η * K) : ℝ) : ℂ) := by
  refine ⟨?_, fun s hs => ?_⟩
  · have h := ((hasDerivAt_const δ (p.P0 + p.ki1 * xI)).sub
      (hP.comp δ ((hasDerivAt_id δ).sub_const θ))).const_mul p.η
    convert h using 1
    · funext y
      simp [DVOCCore.field, toCore]
    · simp
  · simp [Linear.characteristicMatrix] at hs
    push_cast
    linear_combination hs

end DVOC.Params

/-! ### Stiff-DC dVOC: the angle–amplitude pair can be oscillatory -/

namespace DVOC.Params

variable (p : DVOC.Params)

/-- The power `e₁ ī₁` of an EMF `E e^{jδ}` into a lossless Thevenin network `jX` with source
`V`: `p = EV sin δ/X`, `q = (E² − EV cos δ)/X`. -/
@[tmio M, powerlib_domain] private theorem termPower_lossless (E δ V X : ℝ) (hX : X ≠ 0) :
    termPower 0 ((E : ℂ) * cexp (δ * I)) (((E : ℂ) * cexp (δ * I) - V) / ((X : ℂ) * I)) =
      ((E * V * Real.sin δ / X : ℝ) : ℂ) + ((E ^ 2 - E * V * Real.cos δ) / X : ℝ) * I := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have he : cexp (δ * I) = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcs := Real.cos_sq_add_sin_sq δ
  rw [he, termPower]
  generalize Real.cos δ = a at *
  generalize Real.sin δ = b at *
  have hcs' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hi : (((E : ℂ) * (a + b * I) - V) / ((X : ℂ) * I)) =
      ((E * b / X : ℝ) : ℂ) + ((V - E * a) / X : ℝ) * I := by
    rw [div_eq_iff (mul_ne_zero hX' I_ne_zero)]
    push_cast
    field_simp
    linear_combination (E * a - V : ℂ) * I_sq
  rw [hi]
  simp only [zero_mul, sub_zero, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  field_simp
  ring_nf
  linear_combination (E : ℂ) ^ 2 * I * hcs' + ((E : ℂ) ^ 2 * a * b - E * V * b) * I_sq

/-- The stiff-DC `(δ, E)` rows (`v₁ = 1`) behind a lossless network (`Z₁ + Z_g = jX`) with the
Thevenin source `v_g + Z_g I₂ = V` real: `η(P₀ + k_{i1}x_I − EV sin δ/(XE²))` and
`−η(E² − EV cos δ)/(XE) + ηα(1 − E²)E`. -/
@[tmio M, powerlib_domain] private theorem stiffDC_rows (c : Coupling) (hZ1 : c.net.Z1 ≠ 0)
    (hZg : c.net.Zg ≠ 0) {X : ℝ} (hX : X ≠ 0) (hZ : c.net.Z1 + c.net.Zg = X * I) {V : ℝ}
    {vg Ic : ℂ} (hU : vg + c.net.Zg * Ic = V) (δ E xI : ℝ) :
    p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 0 =
        p.η * (p.P0 + p.ki1 * xI - E * V * Real.sin δ / X / E ^ 2) ∧
      p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 1 =
        -(p.η * ((E ^ 2 - E * V * Real.cos δ) / X)) / E + p.η * p.α * (1 - E ^ 2) * E := by
  have hZ0 : c.net.Z1 + c.net.Zg ≠ 0 := by
    rw [hZ]; exact mul_ne_zero (by exact_mod_cast hX) I_ne_zero
  have he : emf ![δ, E, 1, xI] = (E : ℂ) * cexp (δ * I) := by simp [emf]
  have hT : termPower 0 (emf ![δ, E, 1, xI]) (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) =
      ((E * V * Real.sin δ / X : ℝ) : ℂ) + ((E ^ 2 - E * V * Real.cos δ) / X : ℝ) * I := by
    rw [c.net.i1_thevenin hZ1 hZg hZ0, hU, hZ, he, termPower_lossless E δ V X hX]
  refine ⟨?_, ?_⟩ <;> simp only [rows, Pset, hT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, add_re,
    ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] <;> ring

/-- **Conclusion 1, stiff-DC dVOC: the angle–amplitude pair `(δ, E)`.** With `v₁ ≡ 1` (stiff
DC), `x_I` frozen, a lossless network `Z₁ + Z_g = jX` and the Thevenin source `v_g + Z_g I₂ = V`
(GFL current frozen in the grid frame, stiff grid), at an angle `δ₀` with `V cos δ₀ = 1` (so
that `E = 1` is an equilibrium of the amplitude row): the `δ` row is `η(P₀ + k_{i1}x_I − S/X)`
with `S = V sin δ₀` (zero at the equilibrium `P₀ + k_{i1}x_I = S/X`), the `E` row vanishes, the
Jacobian of the pair is `[[−η/X, ηS/X], [−ηS/X, −η/X − 2ηα]]`, its characteristic polynomial is
`s² + 2η(1/X + α)s + (η/X)²(1 + 2αX + S²)`, and its roots are all real iff `S² ≤ (αX)²`
(`Criteria.quadratic_roots_real_iff`). For `S² > (αX)²` the pair is oscillatory, with damping
ratio `ζ² = (1 + αX)²/(1 + 2αX + S²)`. -/
@[tmio M, powerlib_domain] theorem stiffDC_amplitude (c : Coupling) (hZ1 : c.net.Z1 ≠ 0)
    (hZg : c.net.Zg ≠ 0) {X : ℝ} (hX : X ≠ 0) (hZ : c.net.Z1 + c.net.Zg = X * I) {V : ℝ}
    {vg Ic : ℂ} (hU : vg + c.net.Zg * Ic = V) (xI : ℝ) {δ₀ : ℝ} (hc : V * Real.cos δ₀ = 1)
    (hη : p.η ≠ 0) :
    p.rows ![δ₀, 1, 1, xI] (c.net.i1 (emf ![δ₀, 1, 1, xI]) vg Ic) 0 =
        p.η * (p.P0 + p.ki1 * xI - V * Real.sin δ₀ / X) ∧
      p.rows ![δ₀, 1, 1, xI] (c.net.i1 (emf ![δ₀, 1, 1, xI]) vg Ic) 1 = 0 ∧
      HasDerivAt (fun δ => p.rows ![δ, 1, 1, xI] (c.net.i1 (emf ![δ, 1, 1, xI]) vg Ic) 0)
        (-(p.η / X)) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 0)
        (p.η * (V * Real.sin δ₀) / X) 1 ∧
      HasDerivAt (fun δ => p.rows ![δ, 1, 1, xI] (c.net.i1 (emf ![δ, 1, 1, xI]) vg Ic) 1)
        (-(p.η * (V * Real.sin δ₀) / X)) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 1)
        (-(p.η / X) - 2 * p.η * p.α) 1 ∧
      (∀ s : ℂ, (Linear.characteristicMatrix !![-(p.η / X), p.η * (V * Real.sin δ₀) / X;
          -(p.η * (V * Real.sin δ₀) / X), -(p.η / X) - 2 * p.η * p.α] s).det =
        s ^ 2 + ((2 * p.η * (1 / X + p.α) : ℝ) : ℂ) * s +
          (((p.η / X) ^ 2 * (1 + 2 * p.α * X + (V * Real.sin δ₀) ^ 2) : ℝ) : ℂ)) ∧
      ((∀ s : ℂ, s ^ 2 + ((2 * p.η * (1 / X + p.α) : ℝ) : ℂ) * s +
          (((p.η / X) ^ 2 * (1 + 2 * p.α * X + (V * Real.sin δ₀) ^ 2) : ℝ) : ℂ) = 0 →
            s.im = 0) ↔ (V * Real.sin δ₀) ^ 2 ≤ (p.α * X) ^ 2) := by
  have hr := stiffDC_rows p c hZ1 hZg hX hZ hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s => ?_, ?_⟩
  · rw [(hr δ₀ 1 xI).1]; ring
  · rw [(hr δ₀ 1 xI).2]; simp only [one_pow, one_mul, hc]; ring
  · have e : (fun δ => p.rows ![δ, 1, 1, xI] (c.net.i1 (emf ![δ, 1, 1, xI]) vg Ic) 0) =
        fun δ => p.η * (p.P0 + p.ki1 * xI - V * Real.sin δ / X) := by
      funext δ; rw [(hr δ 1 xI).1]; ring
    rw [e]
    have h := (((Real.hasDerivAt_sin δ₀).const_mul V).div_const X).const_sub (p.P0 + p.ki1 * xI)
      |>.const_mul p.η
    convert h using 1
    rw [hc]; ring
  · have e : (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 0) =
        fun E => p.η * (p.P0 + p.ki1 * xI - E * V * Real.sin δ₀ / X / E ^ 2) := by
      funext E; rw [(hr δ₀ E xI).1]
    rw [e]
    have h := ((((hasDerivAt_id (1 : ℝ)).mul_const (V * Real.sin δ₀ / X)).div
      (hasDerivAt_pow 2 (1 : ℝ)) (by norm_num)).const_sub (p.P0 + p.ki1 * xI)).const_mul p.η
    convert h using 1
    · funext E; simp only [Pi.div_apply, id]; ring
    · simp only [id, Nat.cast_ofNat, one_pow, mul_one, one_mul]; ring
  · have e : (fun δ => p.rows ![δ, 1, 1, xI] (c.net.i1 (emf ![δ, 1, 1, xI]) vg Ic) 1) =
        fun δ => -(p.η * ((1 - V * Real.cos δ) / X)) := by
      funext δ; rw [(hr δ 1 xI).2]; ring
    rw [e]
    have h := ((((Real.hasDerivAt_cos δ₀).const_mul V).const_sub 1).div_const X
      |>.const_mul p.η).neg
    convert h using 1
    ring
  · have e : (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 1) =
        fun E => -(p.η * ((E ^ 2 - E * V * Real.cos δ₀) / X)) / E +
          p.η * p.α * (1 - E ^ 2) * E := by
      funext E; rw [(hr δ₀ E xI).2]
    rw [e]
    have h1 := ((((hasDerivAt_pow 2 (1 : ℝ)).sub ((hasDerivAt_id (1 : ℝ)).mul_const
      (V * Real.cos δ₀))).div_const X).const_mul p.η).neg.div (hasDerivAt_id (1 : ℝ))
      one_ne_zero
    have h2 := ((((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).const_mul (p.η * p.α)).mul
      (hasDerivAt_id (1 : ℝ)))
    convert h1.add h2 using 1
    · funext E
      simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, id]
      ring
    · simp only [Pi.neg_apply, Pi.sub_apply, id, Nat.cast_ofNat, one_pow, mul_one, one_mul]
      ring
  · have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX
    simp [Linear.characteristicMatrix, Matrix.det_fin_two]
    field_simp
    ring
  · rw [Criteria.quadratic_roots_real_iff]
    have hk : 0 < 4 * (p.η / X) ^ 2 := by
      have := div_ne_zero hη hX
      positivity
    rw [show (2 * p.η * (1 / X + p.α)) ^ 2 -
        4 * ((p.η / X) ^ 2 * (1 + 2 * p.α * X + (V * Real.sin δ₀) ^ 2)) =
        4 * (p.η / X) ^ 2 * ((p.α * X) ^ 2 - (V * Real.sin δ₀) ^ 2) by field_simp; ring,
      mul_nonneg_iff_of_pos_left hk, sub_nonneg]

/-- **Correction to conclusion 1, stiff-DC dVOC: an oscillatory `(δ, E)` mode.** For `η = α = 1`,
`P₀ = 4/3`, `k_{p1} = k_{i1} = 0`, `Z₁ = Z_g = j/2` (`X = 1`), `v_g = V = 5/3`, `I₂ = 0` and
`δ₀ = arccos(3/5)` (`V sin δ₀ = 4/3`), the point `(δ₀, E = 1, v₁ = 1, x_I = 0)` is an equilibrium
of the `(δ, E)` rows, their Jacobian is `[[−1, 4/3], [−4/3, −3]]`, and `−2 + j√7/3` is a
characteristic root: the stiff-DC dVOC against a stiff grid has an oscillatory mode. -/
@[tmio M, powerlib_domain] theorem stiffDC_oscillatory : ∃ (p : DVOC.Params) (c : Coupling)
    (V δ₀ : ℝ), p.rows ![δ₀, 1, 1, 0] (c.net.i1 (emf ![δ₀, 1, 1, 0]) V 0) 0 = 0 ∧
      p.rows ![δ₀, 1, 1, 0] (c.net.i1 (emf ![δ₀, 1, 1, 0]) V 0) 1 = 0 ∧
      HasDerivAt (fun δ => p.rows ![δ, 1, 1, 0] (c.net.i1 (emf ![δ, 1, 1, 0]) V 0) 0) (-1) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, 0] (c.net.i1 (emf ![δ₀, E, 1, 0]) V 0) 0)
        (4 / 3) 1 ∧
      HasDerivAt (fun δ => p.rows ![δ, 1, 1, 0] (c.net.i1 (emf ![δ, 1, 1, 0]) V 0) 1)
        (-(4 / 3)) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, 0] (c.net.i1 (emf ![δ₀, E, 1, 0]) V 0) 1) (-3) 1 ∧
      (Linear.characteristicMatrix !![-1, 4 / 3; -(4 / 3), -3]
        (-2 + ((√7 / 3 : ℝ) : ℂ) * I)).det = 0 := by
  have hcos : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨h0, h1, hd0, hd1, hd2, hd3, -, -⟩ := stiffDC_amplitude ⟨1, 1, 4 / 3, 0, 1, 0, 0⟩
    ⟨⟨I / 2, I / 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩ (by simp) (by simp) (X := 1) one_ne_zero
    (by simp) (V := 5 / 3) (vg := ((5 / 3 : ℝ) : ℂ)) (Ic := 0) (by simp) 0
    (δ₀ := Real.arccos (3 / 5)) (by rw [hcos]; norm_num) one_ne_zero
  refine ⟨_, _, 5 / 3, Real.arccos (3 / 5), ?_, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hsin]; norm_num
  · convert hd0 using 1; norm_num
  · convert hd1 using 1; rw [hsin]; norm_num
  · convert hd2 using 1; rw [hsin]; norm_num
  · convert hd3 using 1; norm_num
  · have h7 : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp [Linear.characteristicMatrix, Matrix.det_fin_two]
    linear_combination ((√7 : ℂ) ^ 2 / 9) * I_sq - (1 / 9 : ℂ) * h7

end DVOC.Params

end powerlib.GFM.FiveTypes
