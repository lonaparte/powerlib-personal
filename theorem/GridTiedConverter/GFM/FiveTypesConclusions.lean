import theorem.GridTiedConverter.GFM.FiveTypesLinks
import theorem.GridTiedConverter.GFM.PSCPump

/-! # The five GFM + GFL systems: the conclusions, the corrections and the practical procedure

The structural content of §2 (conclusions 1–6), §3, §4 and §5 of the five-types document, read
against the library. The two model-level facts of conclusion 1 are proved here on the coupled
models of `GFM.FiveTypes`: the droop's synchronous subsystem against a stiff grid has its
oscillatory roots at real part exactly `−ω_c/2` (`Droop.Params.sync_root_re`), and the angle loop
of the stiff-DC dVOC is first order with a single real root (`DVOC.Params.stiffDC_angle`). The
generic statements are in `ParametricResonance.PumpMetrics`, `ParametricResonance.TongueQuadratic`
(tongue tip) and `ParametricResonance.DissipativeModulation`; the docstring below lists, claim by
claim, what is proved, what is corrected and what stays numerical.

Model boundary.
* Droop: the `(δ_g, p_f)` rows of `FiveTypes.Droop.Params.field` with `q_f`, the grid input `w`
  (stiff grid) and the GFL state frozen (`rows_eq_droopField`), any differentiable port power
  `P = Droop.Params.portPower`; it is the PSC loop of `PSCCore` with `k = m_p`, `ω_f = ω_c`.
  In the coupled model (`q_f`, GFL and network moving) `−ω_c/2` is not exact: the source's own
  `−5.97 s⁻¹` against `ω_c/2 = 6.0 s⁻¹` is numerical evidence of that.
* Stiff-DC dVOC: the dVOC core (`DVOC.Params.toCore`, `E = 1`, GFL current frozen in the grid
  frame, `rows_eq_core`) with `v₁ ≡ 1` and `x_I` frozen; only the angle row. The amplitude row
  `E` and the network are not part of the statement.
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
* Claim by claim (P proved, C corrected, N numerical):
  - §1.3 `η = cos(arg K/2)`, principal `η ≡ 1`: P (`Combination.efficiency`,
    `Combination.efficiency_mem`, `PumpMetrics.efficiency_sumK_self`,
    `PumpMetrics.efficiency_mem_Ioo_iff`). `ε₁ = 2√(2σ_lσ_m/(|K| + Re K))`: P
    (`Combination.tipEps`, `Combination.charFun_tip`). `χ = ε₁² Re s₂/σ`: P as the tip of the
    second-order slow flow (`TongueQuadratic` `growth_eq`, `secondOrder_tip`), `s₂` N. `C`: P
    (`PumpMetrics.cancelIndex`). Participation and GFM row share: definitions P
    (`PumpMetrics.partShare`, `AnglePump.rowShare`), values N. `κ`, `κ_bal`, `ε_F/ε₁`, exchange and
    non-resonant ratios: N.
  - Conclusion 1: droop P (`sync_root_re`, with C: exact for the frozen subsystem only); stiff-DC
    dVOC P for the angle loop (`stiffDC_angle`, with C below); ownership classes and participation
    values N; "combination resonances between two machines only in systems with GFM-own lightly
    damped modes" N (a reading of the seven modes, not a theorem).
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
    `tipRatio_eq`, `secondOrder_tip`, `tipRatio_lt_one_iff`, `tendsto_tipRatio`), with C below;
    the bands `C ≲ 2`, `C ≳ 5` and `4.02°` vs `4.06°` N (empirical, as the source says).
  - Conclusion 5: P (`DissipativeModulation.dissipative_counterexample`: Hamiltonian `A₀`, equal
    Krein signs, one modulated diagonal damping element, `η(K±) ∈ (0, 1)`; also
    `NetworkOscillator.counterexample`, `NetworkOscillator.damping_counterexample`); the matching
    and dVOC `η` values and the 0°–170° spread N.
  - Conclusion 6: P for the Mathieu type (`PumpMetrics.mathieu_type`,
    `PumpMetrics.cancelIndex_single`), for the dissipative cross terms
    (`DissipativeModulation.sumK_kreinLeft_add`, `DissipativeModulation.diffK_kreinLeft_add`,
    `DissipativeModulation.sumK_diffK_damped`, `DissipativeModulation.efficiency_damped`), and for
    the modulated elements of the dVOC core: only `(δ, δ)`, `(v_dc, δ)`, `(v_dc, v_dc)`
    (`DVOCCore.jacAt_const`, `DVOCCore.modulation_eq`); the shares 99%, 75%, `3.5|g|` and the
    `(v₁, v₁)`-zeroing experiment N.
  - §3: droop `σ = ω_c/2` P (`sync_root_re`); PSC without active damping `σ_m = ω_f/2` P
    (`PSCCore.root_re`); dVOC D modulated entries P (`DVOCCore.jacAt_const`); near-degenerate
    clusters P as `ModeCluster` (`ModeCluster.cluster_unstable_iff`); all numbers of `tab:types` N.
  - §4 item 1: the criteria are P (Krein form `Krein.sumK_kreinLeft`, `Krein.diffK_kreinLeft`;
    first-order threshold `Combination.tipEps_principal`; second-order tip `secondOrder_tip`);
    which mode of which model meets them is N. Item 2: P as the exact deviation formula
    (`DissipativeModulation.sumK_kreinLeft_add`), with C below. Item 3: as conclusion 2.
  - §5 step 1: `PumpMetrics.partShare` (`partShare_mem`, `partShare_add_compl`), classes N. Step 2:
    `2σ/|g|` is `Combination.tipEps_principal` and `slowFlow_threshold_iff`
    (`Element.canonical_threshold_iff`), the correction `secondOrder_tip`, `C` and `χ` values N.
    Step 3: `ε = 2√(σ_lσ_m)/(√|K| η)` is `Combination.tipEps_eq` with `Combination.charFun_tip`;
    "do not presume the difference unreachable" is `dissipative_counterexample`. Step 4: diagonal
    balancing as conclusion 2; the cluster check is `ModeCluster`.

Corrections.
* Conclusion 1, droop: `σ = ω_c/2` is exact for the synchronous subsystem against a stiff grid
  with `q_f` and the GFL frozen (`sync_root_re`); in the coupled model it is approximate (the
  source's `−5.97` against `6.0`).
* Conclusion 1, stiff-DC dVOC: the order argument proves only that the angle loop alone has no
  oscillatory mode (`stiffDC_angle`); the angle–amplitude pair `(δ, E)` and the network coupling
  are not excluded by it, and "no weakest mode belongs to the dVOC" rests on the 467-design scan
  (N).
* Conclusion 4: the second-order formula `x = (√(1 + 4χ) − 1)/(2χ)` is the unique positive root
  only for `χ ≥ 0`; for `−1/4 < χ < 0` it is the smaller of two (the threshold), for `χ < −1/4` the
  truncated model has no threshold (`TongueQuadratic` Corrections). `C` needs `g ≠ 0`.
* Conclusion 6 and §4 item 2: a modulated damping alone keeps `K` real (`η ∈ {0, 1}`, possibly
  with a difference tongue); `η ∉ {0, 1}` needs damping and stiffness of the same mode pair both
  modulated (`DissipativeModulation.efficiency_damped`). The general deviation formula is for a
  Hamiltonian `A₀`; dissipation inside `A₀` is not covered.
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

end powerlib.GFM.FiveTypes
