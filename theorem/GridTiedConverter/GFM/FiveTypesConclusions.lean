import theorem.GridTiedConverter.GFM.FiveTypesLinks
import theorem.GridTiedConverter.GFM.PSCPump
import theorem.Criteria.Hurwitz2

/-! # The five GFM + GFL systems: the conclusions, the corrections and the practical procedure

The structural content of §2 (conclusions 1–6), §3, §4 and §5 of the five-types document, read
against the library. The two model-level facts of conclusion 1 are proved here on the coupled
models of `GFM.FiveTypes`: the droop's synchronous subsystem against a stiff grid has its
oscillatory roots at real part exactly `−ω_c/2` (`Droop.Params.sync_root_re`); the angle loop
of the stiff-DC dVOC is first order with a single real root (`DVOC.Params.stiffDC_angle`), but
its angle–amplitude pair `(δ, E)` against a stiff grid, at any operating point `(δ₀, E₀)` and
behind a lossy network `R + jX`, has the Jacobian `DVOC.Params.stiffDCJac` and is oscillatory
exactly when the discriminant of its characteristic polynomial is negative
(`DVOC.Params.stiffDC_amplitude`); at `E₀ = 1`, `R = 0` that is `(V sin δ₀)² > (αX)²`, which
occurs (`DVOC.Params.stiffDC_oscillatory`). The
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
  `v₁ ≡ 1`, `x_I` frozen, a network `Z₁ + Z_g = R + jX` (`R² + X² ≠ 0`; lossy or lossless) and a
  real Thevenin source `v_g + Z_g I₂ = V` (stiff grid, GFL current frozen in the grid frame), at
  any point `(δ₀, E₀)` with `E₀ ≠ 0`, in particular at every equilibrium. The motion of the GFL
  and of `v₁` is not covered.
* Second-order orbit terms (`LurOrbit`, `LineOrbit`, `FiveTypesSecondOrder`,
  `FiveTypesPortOrbit`), on reduced loops against a stiff grid only: the VSG loop
  `(δ_v, Δω, p_f)` with `q_f`, `E` and the GFL frozen, the matching loop `(θ₁, v_f, v₁, i_s)`
  with `q_f` and the voltage in the port power frozen (`rows_eq_syncField`), the droop and PSC
  power-filter loops `(θ, p_f)` with `q_f` (droop) or `x_v`, `ℓ` (PSC) frozen
  (`rows_eq_filterField`), each a Lur'e field in `ψ = δ − θ_g`; the dVOC loop `(δ, v₁, x_dc)`
  with `E = 1` (`DVOC.Params.rows_eq_portField`) and the GFL PLL–DC loop
  `(θ_pll, x_pll, v₂, x_dc)` at a stiff source behind `jX` (`rows_eq_gflField`), which are not
  Lur'e fields.
* Values that need the coupled eigenvectors (numerical evidence only, not computed here): for
  every one of the seven modes of the coupled models, `s₂(m)`, `(L N̄₂ R)_mm`, the drive
  response `z` and amplitude `ζ`, `C`, `κ`, `κ_bal`, `ε_F/ε₁` and the participation shares.
  The reduced loops are not the coupled modes: the coupled mode differs from the reduced root
  (the reduced VSG loop is even unstable at the script's `D_p`, `sync_script_unstable`); the
  PSC mode A is a hybrid of the PSC loop (with active damping) and the GFL PLL (GFM
  participation 0.27 in the source), which the reduced power-filter loop does not contain;
  the dVOC and GFL reduced loops drop the network coupling to the other machine. No reduced
  closed form is evaluated at the script parameters; the reduced forms decide signs (negative
  for all parameters, zero for all parameters, or either sign, with examples).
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
* `DVOC.Params.stiffDCJac` — the Jacobian of the stiff-DC `(δ, E)` rows at `(δ₀, E₀)` behind
  `R + jX`: with `k = 1/(R² + X²)`, `a = V cos δ₀`, `b = V sin δ₀`,
  `[[−(ηk/E₀)(Rb + Xa), −(ηk/E₀²)(Ra − Xb)], [ηk(Ra − Xb), −ηkX + ηα(1 − 3E₀²)]]`.
* `DVOC.Params.stiffDC_amplitude` — the stiff-DC `(δ, E)` pair at any `(δ₀, E₀)`, `E₀ ≠ 0`,
  behind `R + jX`: rows, Jacobian `stiffDCJac`, characteristic polynomial
  `s² − (J₀₀ + J₁₁)s + J₀₀J₁₁ + (ηk/E₀)²(Ra − Xb)²`, and all roots real iff
  `(J₀₀ − J₁₁)² ≥ 4(ηk/E₀)²(Ra − Xb)²`.
* `DVOC.Params.stiffDC_oscillatory` — the case `R = 0`, `E₀ = 1` of `stiffDC_amplitude`: an
  equilibrium (`η = α = 1`, `X = 1`, `V = 5/3`, `cos δ₀ = 3/5`, `P₀ = 4/3`) with the
  characteristic root `−2 + j√7/3`.
* Claim by claim (P proved, C corrected, N numerical):
  - §1.3 `η = cos(arg K/2)`, principal `η ≡ 1`: P (`Combination.efficiency`,
    `Combination.efficiency_mem`, `PumpMetrics.efficiency_sumK_self`,
    `PumpMetrics.efficiency_mem_Ioo_iff`). `ε₁ = 2√(2σ_lσ_m/(|K| + Re K))`: P
    (`Combination.tipEps`, `Combination.charFun_tip`). `χ = ε₁² Re s₂/σ`: P as the tip of the
    second-order slow flow (`TongueQuadratic` `growth_eq`, `secondOrder_tip`) and at Floquet
    level for a modal periodic system (`SecondOrderTip`: `SecondOrderAveraging.Data.tip_threshold`,
    `tip_stable2`, `tip_unstable2`; uniformly over a compact `σ₂`-range, threshold `c + O(ε)`:
    `tip_threshold_unif`, `tip_threshold_compact`), for the physical variational matrix
    (`SecondOrderOrbitTip`: `physJ_tip_threshold`, `physJ_tip_threshold_unif`) and end to end
    for the forced orbit of a smooth field (`SecondOrderOrbitTip.orbit_tip_threshold`, `κ₂` from
    the orbit's `N₂` in closed form, `SecondOrderOrbit.orbitN2_harm`; uniformly over a compact
    family of fields: `orbit_tip_threshold_unif`, `orbit_tip_threshold_compact`), with the
    coefficient corrected (C below);
    `s₂` P as the diagonal of the mean second-order coefficient (`SecondOrderShift.s2`,
    `meanSecond_diag`, `nearId_identity`, `floquet_transfer`,
    `SecondOrderAveraging.pump_Nhat_diag`) and as the exponent `λ_m + ε²s₂(m) + O(ε³)` of a simple
    mode of a Mathieu-type system (`SecondOrderSimple`: `simple_mode_mathieu`), the values N. `C`: P
    (`PumpMetrics.cancelIndex`). Participation and GFM row share: definitions P
    (`PumpMetrics.partShare`, `AnglePump.rowShare`), values N. `κ`,
    `κ_bal`, `ε_F/ε₁`, exchange and non-resonant ratios: N.
  - Conclusion 1: droop P (`sync_root_re`, with C: exact for the frozen subsystem only); stiff-DC
    dVOC P for the angle loop (`stiffDC_angle`) and C for the `(δ, E)` pair at any operating
    point behind a lossy network (`stiffDC_amplitude`, `stiffDC_oscillatory`, below); ownership
    classes and participation values N; "combination resonances between two machines only in
    systems with GFM-own lightly damped modes" N (a reading of the seven modes, not a theorem).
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
    `SecondOrderAveraging.Data.tip_threshold`, `tip_threshold_unif`; end to end for a forced
    orbit `SecondOrderOrbitTip.orbit_tip_threshold`, uniformly over a compact family of fields
    `orbit_tip_threshold_unif`), with C below; the orbit's extra tip term for the additive
    five-types pump, `Re (L N̄₂ R)_mm` (`δ(m) = 0`): P (`LurOrbit`: `orbit_simple_additive`,
    `orbit_tipCoeff_additive`), in closed form and with its sign for the reduced
    synchronization loops: VSG negative for all parameters (`FiveTypesSecondOrder`:
    `VSG.Params.sync_n2`, `VSG.Params.sync_n2_sin`), matching of either sign
    (`Matching.Params.sync_n2`, `sync_example_pos`, `sync_example_neg`), droop and PSC zero
    for all parameters (`filter_n2`: `ρ = −kω_f/(2λ + ω_f)` is purely imaginary), dVOC of
    either sign (`FiveTypesPortOrbit`: `DVOC.Params.n2_portField`, `port_example_pos`,
    `port_example_neg`) and GFL PLL–DC of either sign (`n2_gflField`, `gfl_example_pos`,
    `gfl_example_neg`); its values for the coupled models N (Model boundary);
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
    (`PSCCore.root_re`), and for both the orbit adds nothing to the tip coefficient of the
    reduced loop (`filter_n2`); dVOC D modulated entries P (`DVOCCore.jacAt_const`); near-degenerate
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
    `SecondOrderAveraging.Data.tip_threshold`; end to end for a forced orbit, with `c` computed
    from the orbit data: `SecondOrderOrbitTip.orbit_tip_threshold`; for the additive pump the
    orbit adds `Re (L N̄₂ R)_mm`, `LurOrbit.orbit_tipCoeff_additive`, `FiveTypesSecondOrder`,
    `FiveTypesPortOrbit`),
    `C` and `χ` values N.
    Step 3: `ε = 2√(σ_lσ_m)/(√|K| η)` is `Combination.tipEps_eq` with `Combination.charFun_tip`;
    "do not presume the difference unreachable" is `dissipative_counterexample`. Step 4: diagonal
    balancing as conclusion 2; the cluster check is `ModeCluster`.

Corrections.
* Conclusion 1, droop: `σ = ω_c/2` is exact for the synchronous subsystem against a stiff grid
  with `q_f` and the GFL frozen (`sync_root_re`); in the coupled model it is approximate (the
  source's `−5.97` against `6.0`).
* Conclusion 1, stiff-DC dVOC: the order argument proves only that the angle loop alone has no
  oscillatory mode (`stiffDC_angle`). "The stiff-DC dVOC has no oscillatory mode" is false: the
  angle–amplitude pair `(δ, E)` against a stiff grid, at any operating point `(δ₀, E₀)` behind
  `Z₁ + Z_g = R + jX`, is oscillatory iff `(J₀₀ − J₁₁)² < 4(ηk/E₀)²(Ra − Xb)²`
  (`stiffDC_amplitude`; `J = stiffDCJac`, `k = 1/(R² + X²)`, `a = V cos δ₀`, `b = V sin δ₀`).
  The product of the off-diagonal entries, `−(ηk/E₀)²(Ra − Xb)²`, is never positive, so the pair
  is oscillatory as soon as `Ra ≠ Xb` and the two diagonal entries are close enough. At
  `E₀ = 1`, `R = 0` (`V cos δ₀ = 1`) the condition reads `(V sin δ₀)² > (αX)²`, the
  characteristic polynomial is `s² + 2η(1/X + α)s + (η/X)²(1 + 2αX + (V sin δ₀)²)` and the
  damping ratio `ζ² = (1 + αX)²/(1 + 2αX + (V sin δ₀)²)`, small for a weak amplitude law (`α`
  small) and a heavy load angle; counterexample `η = α = 1`, `X = 1`, `V = 5/3`,
  `cos δ₀ = 3/5`: roots `−2 ± j√7/3` (`stiffDC_oscillatory`, derived from `stiffDC_amplitude`).
  "No weakest mode belongs to the dVOC" still rests on the 467-design scan (N).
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
  (`SecondOrderOrbit.orbit_x2`, `orbit_second`); for a phasor drive `d = Re{ŵ e^{jωt}}`,
  `N̄₂ = D(∂ₓF)[(−A₀⁻¹h̄₂, 0)] + ¼ Re D²(∂ₓF)[(z, ŵ), (z̄, ŵ̄)]`,
  `h̄₂ = ¼ Re D²F[(z, ŵ), (z̄, ŵ̄)]` (`SecondOrderOrbit.n2Mean`, `orbitN2_harm`, `orbit_simple`).
  `frame.py`'s `s₂` is the `A₁` part only and
  omits `δ(m)`, `(L N̄₂ R)_mm` and, at the principal tip, `Re(ḡ N̂_{m m̄})/|g|`; all vanish for a
  Mathieu-type variational matrix (`pump_Nhat_diag_mathieu`; `SecondOrderAveraging`
  Corrections). The five-types pump `θ_g` is an additive input (`A₀' = 0`): `δ(m) = 0`, the
  `±1` harmonics of `N₂` vanish and the orbit's tip coefficient is the LTP one plus exactly
  `Re (L N̄₂ R)_mm` (`LurOrbit.orbit_simple_additive`, `orbit_tipCoeff_additive`). The printed
  `ε_F/ε₁` is the Floquet ratio of the LTP `A₀ + ε Re{A₁e^{jωt}}`, which the source says
  excludes the `A₂` terms, so it does not contain this term. For the reduced synchronization
  loops it is `¼|ζ|²(P''' − P''²/p₁) Re ρ_m`: negative for the VSG for all parameters
  (`FiveTypesSecondOrder`, `VSG.Params.sync_n2_sin`, tip ratio
  `χ_N = −4Hσ(Im λ)²/(ω_b ω_c K cos ψ₀ sin² ψ₀)`), of either sign for the matching
  (`Matching.Params.sync_example_pos`, `sync_example_neg`), zero for droop and PSC for all
  parameters (`filter_n2`). The dVOC and GFL PLL–DC loops are not Lur'e fields (`1/v₁`,
  `i_d/v₂`); their terms in closed form (`LineOrbit`; `DVOC.Params.n2_portField`,
  `n2_gflField`) have either sign (`port_example_pos`, `port_example_neg`, `gfl_example_pos`,
  `gfl_example_neg`). The reduced VSG loop is unstable at the script's `D_p`
  (`VSG.Params.sync_script_unstable`), so the coupled values stay N.
  The threshold so corrected holds uniformly over a compact range of `σ₂`, up to an
  `O(ε)` band around `σ₂ = c` (`tip_threshold_unif`; for the physical variational matrix
  `SecondOrderOrbitTip.physJ_tip_threshold_unif`), and end to end for the forced orbit of a
  smooth field driven by a phasor, with `κ₂` from the orbit's `N₂`
  (`SecondOrderOrbitTip.orbit_tip_threshold`), also uniformly over a compact family of fields
  `F_p` with uniform `C⁴` bounds on a fixed ball (`orbit_tip_threshold_unif`,
  `orbit_tip_threshold_compact`).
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

/-- The power `e₁ ī₁` of an EMF `E e^{jδ}` into a Thevenin network `R + jX` with real source `V`:
`p = (R(E² − EV cos δ) + XEV sin δ)/(R² + X²)`, `q = (X(E² − EV cos δ) − REV sin δ)/(R² + X²)`. -/
@[tmio M, powerlib_domain] private theorem termPower_thevenin (E δ V R X : ℝ)
    (hZ : R ^ 2 + X ^ 2 ≠ 0) :
    termPower 0 ((E : ℂ) * cexp (δ * I)) (((E : ℂ) * cexp (δ * I) - V) / ((R : ℂ) + X * I)) =
      (((R * (E ^ 2 - E * V * Real.cos δ) + X * (E * V * Real.sin δ)) / (R ^ 2 + X ^ 2) : ℝ) :
        ℂ) + ((X * (E ^ 2 - E * V * Real.cos δ) - R * (E * V * Real.sin δ)) /
          (R ^ 2 + X ^ 2) : ℝ) * I := by
  have hZ' : (R : ℂ) + X * I ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact hZ (by rw [h1, h2]; ring)
  have he : cexp (δ * I) = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcs := Real.cos_sq_add_sin_sq δ
  rw [he, termPower]
  generalize Real.cos δ = a at *
  generalize Real.sin δ = b at *
  set u := (R * (E * a - V) + X * (E * b)) / (R ^ 2 + X ^ 2) with hu
  set w := (R * (E * b) - X * (E * a - V)) / (R ^ 2 + X ^ 2) with hw
  have hi : (((E : ℂ) * (a + b * I) - V) / ((R : ℂ) + X * I)) = (u : ℂ) + (w : ℂ) * I := by
    rw [div_eq_iff hZ']
    have h1 : u * R - w * X = E * a - V := by rw [hu, hw]; field_simp; ring
    have h2 : u * X + w * R = E * b := by rw [hu, hw]; field_simp; ring
    apply Complex.ext <;>
      simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
      <;> linarith
  rw [hi]
  have h3 : E * a * u + E * b * w =
      (R * (E ^ 2 - E * V * a) + X * (E * V * b)) / (R ^ 2 + X ^ 2) := by
    rw [hu, hw]; field_simp; linear_combination (E ^ 2 * R) * hcs
  have h4 : E * b * u - E * a * w =
      (X * (E ^ 2 - E * V * a) - R * (E * V * b)) / (R ^ 2 + X ^ 2) := by
    rw [hu, hw]; field_simp; linear_combination (E ^ 2 * X) * hcs
  apply Complex.ext <;>
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im,
      zero_mul, sub_zero] <;> linarith

/-- The stiff-DC `(δ, E)` rows (`v₁ = 1`) behind a Thevenin network `Z₁ + Z_g = R + jX` with the
real source `v_g + Z_g I₂ = V`: `η(P₀ + k_{i1}x_I − p/E²)` and `−ηq/E + ηα(1 − E²)E` with
`p + jq` of `termPower_thevenin`. -/
@[tmio M, powerlib_domain] private theorem stiffDC_rows (c : Coupling) (hZ1 : c.net.Z1 ≠ 0)
    (hZg : c.net.Zg ≠ 0) {R X : ℝ} (hZ : c.net.Z1 + c.net.Zg = R + X * I)
    (hRX : R ^ 2 + X ^ 2 ≠ 0) {V : ℝ} {vg Ic : ℂ} (hU : vg + c.net.Zg * Ic = V) (δ E xI : ℝ) :
    p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 0 =
        p.η * (p.P0 + p.ki1 * xI - (R * (E ^ 2 - E * V * Real.cos δ) +
          X * (E * V * Real.sin δ)) / (R ^ 2 + X ^ 2) / E ^ 2) ∧
      p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 1 =
        -(p.η * ((X * (E ^ 2 - E * V * Real.cos δ) - R * (E * V * Real.sin δ)) /
          (R ^ 2 + X ^ 2))) / E + p.η * p.α * (1 - E ^ 2) * E := by
  have hZ0 : c.net.Z1 + c.net.Zg ≠ 0 := by
    rw [hZ]
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact hRX (by rw [h1, h2]; ring)
  have he : emf ![δ, E, 1, xI] = (E : ℂ) * cexp (δ * I) := by simp [emf]
  have hT := termPower_thevenin E δ V R X hRX
  rw [← he, ← hU, ← hZ, ← c.net.i1_thevenin hZ1 hZg hZ0] at hT
  refine ⟨?_, ?_⟩ <;> simp only [rows, Pset, hT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, add_re,
    ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] <;> ring

/-- The Jacobian of the stiff-DC `(δ, E)` rows at `(δ₀, E₀)` behind a Thevenin network `R + jX`
with the real source `V`: with `k = 1/(R² + X²)`, `a = V cos δ₀`, `b = V sin δ₀`,
`[[−(ηk/E₀)(Rb + Xa), −(ηk/E₀²)(Ra − Xb)], [ηk(Ra − Xb), −ηkX + ηα(1 − 3E₀²)]]`. -/
def stiffDCJac (R X V δ₀ E₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.η / (R ^ 2 + X ^ 2) / E₀ * (R * (V * Real.sin δ₀) + X * (V * Real.cos δ₀))),
      -(p.η / (R ^ 2 + X ^ 2) / E₀ ^ 2 * (R * (V * Real.cos δ₀) - X * (V * Real.sin δ₀)));
    p.η / (R ^ 2 + X ^ 2) * (R * (V * Real.cos δ₀) - X * (V * Real.sin δ₀)),
      -(p.η / (R ^ 2 + X ^ 2) * X) + p.η * p.α * (1 - 3 * E₀ ^ 2)]

/-- **Conclusion 1, stiff-DC dVOC: the angle–amplitude pair `(δ, E)` at any operating point and
behind a lossy network.** With `v₁ ≡ 1` (stiff DC), `x_I` frozen, a network `Z₁ + Z_g = R + jX`
(`R² + X² ≠ 0`) and the Thevenin source `v_g + Z_g I₂ = V` (stiff grid, GFL current frozen in the
grid frame): the rows are `η(P₀ + k_{i1}x_I − p/E²)` and `−ηq/E + ηα(1 − E²)E` with
`p = (R(E² − EV cos δ) + XEV sin δ)/(R² + X²)`, `q = (X(E² − EV cos δ) − REV sin δ)/(R² + X²)`;
at any `(δ₀, E₀)` with `E₀ ≠ 0` (an equilibrium when both rows vanish) their Jacobian is
`stiffDCJac`, and its eigenvalues are all real iff the discriminant is nonnegative,
`(J₀₀ − J₁₁)² ≥ 4(ηk/E₀)²(Ra − Xb)²` (`k = 1/(R² + X²)`, `a = V cos δ₀`, `b = V sin δ₀`; the
product of the off-diagonal entries is `−(ηk/E₀)²(Ra − Xb)² ≤ 0`,
`Criteria.eigenvalues_real_iff_discriminant_nonneg`). The pair is oscillatory exactly when this
fails. -/
@[tmio M, powerlib_domain] theorem stiffDC_amplitude (c : Coupling) (hZ1 : c.net.Z1 ≠ 0)
    (hZg : c.net.Zg ≠ 0) {R X : ℝ} (hZ : c.net.Z1 + c.net.Zg = R + X * I)
    (hRX : R ^ 2 + X ^ 2 ≠ 0) {V : ℝ} {vg Ic : ℂ} (hU : vg + c.net.Zg * Ic = V) (xI δ₀ : ℝ)
    {E₀ : ℝ} (hE : E₀ ≠ 0) :
    (∀ δ E, p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 0 =
        p.η * (p.P0 + p.ki1 * xI - (R * (E ^ 2 - E * V * Real.cos δ) +
          X * (E * V * Real.sin δ)) / (R ^ 2 + X ^ 2) / E ^ 2)) ∧
      (∀ δ E, p.rows ![δ, E, 1, xI] (c.net.i1 (emf ![δ, E, 1, xI]) vg Ic) 1 =
        -(p.η * ((X * (E ^ 2 - E * V * Real.cos δ) - R * (E * V * Real.sin δ)) /
          (R ^ 2 + X ^ 2))) / E + p.η * p.α * (1 - E ^ 2) * E) ∧
      HasDerivAt (fun δ => p.rows ![δ, E₀, 1, xI] (c.net.i1 (emf ![δ, E₀, 1, xI]) vg Ic) 0)
        (p.stiffDCJac R X V δ₀ E₀ 0 0) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 0)
        (p.stiffDCJac R X V δ₀ E₀ 0 1) E₀ ∧
      HasDerivAt (fun δ => p.rows ![δ, E₀, 1, xI] (c.net.i1 (emf ![δ, E₀, 1, xI]) vg Ic) 1)
        (p.stiffDCJac R X V δ₀ E₀ 1 0) δ₀ ∧
      HasDerivAt (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 1)
        (p.stiffDCJac R X V δ₀ E₀ 1 1) E₀ ∧
      (∀ s : ℂ, (Linear.characteristicMatrix (p.stiffDCJac R X V δ₀ E₀) s).det =
        s ^ 2 - ((p.stiffDCJac R X V δ₀ E₀ 0 0 + p.stiffDCJac R X V δ₀ E₀ 1 1 : ℝ) : ℂ) * s +
          ((p.stiffDCJac R X V δ₀ E₀ 0 0 * p.stiffDCJac R X V δ₀ E₀ 1 1 +
            (p.η / (R ^ 2 + X ^ 2) / E₀) ^ 2 *
              (R * (V * Real.cos δ₀) - X * (V * Real.sin δ₀)) ^ 2 : ℝ) : ℂ)) ∧
      ((∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
          ((p.stiffDCJac R X V δ₀ E₀).map (algebraMap ℝ ℂ)).mulVec v = μ • v → μ.im = 0) ↔
        4 * (p.η / (R ^ 2 + X ^ 2) / E₀) ^ 2 *
            (R * (V * Real.cos δ₀) - X * (V * Real.sin δ₀)) ^ 2 ≤
          (p.stiffDCJac R X V δ₀ E₀ 0 0 - p.stiffDCJac R X V δ₀ E₀ 1 1) ^ 2) := by
  have hr := stiffDC_rows p c hZ1 hZg hZ hRX hU
  set a := V * Real.cos δ₀ with ha
  set b := V * Real.sin δ₀ with hb
  have hJ : p.stiffDCJac R X V δ₀ E₀ = !![-(p.η / (R ^ 2 + X ^ 2) / E₀ * (R * b + X * a)),
      -(p.η / (R ^ 2 + X ^ 2) / E₀ ^ 2 * (R * a - X * b));
      p.η / (R ^ 2 + X ^ 2) * (R * a - X * b),
      -(p.η / (R ^ 2 + X ^ 2) * X) + p.η * p.α * (1 - 3 * E₀ ^ 2)] := rfl
  simp only [hJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨fun δ E => (hr δ E xI).1, fun δ E => (hr δ E xI).2, ?_, ?_, ?_, ?_, fun s => ?_, ?_⟩
  · have e : (fun δ => p.rows ![δ, E₀, 1, xI] (c.net.i1 (emf ![δ, E₀, 1, xI]) vg Ic) 0) =
        fun δ => p.η * (p.P0 + p.ki1 * xI - (R * (E₀ ^ 2 - E₀ * V * Real.cos δ) +
          X * (E₀ * V * Real.sin δ)) / (R ^ 2 + X ^ 2) / E₀ ^ 2) := by
      funext δ; rw [(hr δ E₀ xI).1]
    rw [e]
    have h1 : HasDerivAt (fun δ => R * (E₀ ^ 2 - E₀ * V * Real.cos δ) + X * (E₀ * V * Real.sin δ))
        (E₀ * (R * b + X * a)) δ₀ :=
      (((((Real.hasDerivAt_cos δ₀).const_mul (E₀ * V)).const_sub (E₀ ^ 2)).const_mul R).add
        (((Real.hasDerivAt_sin δ₀).const_mul (E₀ * V)).const_mul X)).congr_deriv
          (by rw [ha, hb]; ring)
    refine ((((h1.div_const (R ^ 2 + X ^ 2)).div_const (E₀ ^ 2)).const_sub
      (p.P0 + p.ki1 * xI)).const_mul p.η).congr_deriv ?_
    field_simp
  · have e : (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 0) =
        fun E => p.η * (p.P0 + p.ki1 * xI - (R * (E ^ 2 - E * a) + X * (E * b)) /
          (R ^ 2 + X ^ 2) / E ^ 2) := by
      funext E; rw [(hr δ₀ E xI).1, ha, hb]; ring
    rw [e]
    have h1 : HasDerivAt (fun E => R * (E ^ 2 - E * a) + X * (E * b))
        (R * (2 * E₀ - a) + X * b) E₀ :=
      ((((hasDerivAt_pow 2 E₀).sub ((hasDerivAt_id' E₀).mul_const a)).const_mul R).add
        (((hasDerivAt_id' E₀).mul_const b).const_mul X)).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun E : ℝ => E ^ 2) (2 * E₀) E₀ :=
      (hasDerivAt_pow 2 E₀).congr_deriv (by push_cast; ring)
    refine ((((h1.div_const (R ^ 2 + X ^ 2)).div h2 (pow_ne_zero 2 hE)).const_sub
      (p.P0 + p.ki1 * xI)).const_mul p.η).congr_deriv ?_
    field_simp
    ring
  · have e : (fun δ => p.rows ![δ, E₀, 1, xI] (c.net.i1 (emf ![δ, E₀, 1, xI]) vg Ic) 1) =
        fun δ => -(p.η * ((X * (E₀ ^ 2 - E₀ * V * Real.cos δ) - R * (E₀ * V * Real.sin δ)) /
          (R ^ 2 + X ^ 2))) / E₀ + p.η * p.α * (1 - E₀ ^ 2) * E₀ := by
      funext δ; rw [(hr δ E₀ xI).2]
    rw [e]
    have h1 : HasDerivAt (fun δ => X * (E₀ ^ 2 - E₀ * V * Real.cos δ) - R * (E₀ * V * Real.sin δ))
        (E₀ * (X * b - R * a)) δ₀ :=
      (((((Real.hasDerivAt_cos δ₀).const_mul (E₀ * V)).const_sub (E₀ ^ 2)).const_mul X).sub
        (((Real.hasDerivAt_sin δ₀).const_mul (E₀ * V)).const_mul R)).congr_deriv
          (by rw [ha, hb]; ring)
    refine ((((h1.div_const (R ^ 2 + X ^ 2)).const_mul p.η).neg.div_const E₀).add_const
      (p.η * p.α * (1 - E₀ ^ 2) * E₀)).congr_deriv ?_
    field_simp
    ring
  · have e : (fun E => p.rows ![δ₀, E, 1, xI] (c.net.i1 (emf ![δ₀, E, 1, xI]) vg Ic) 1) =
        fun E => -(p.η * ((X * (E ^ 2 - E * a) - R * (E * b)) / (R ^ 2 + X ^ 2))) / E +
          p.η * p.α * (E - E ^ 3) := by
      funext E; rw [(hr δ₀ E xI).2, ha, hb]; ring
    rw [e]
    have h1 : HasDerivAt (fun E => X * (E ^ 2 - E * a) - R * (E * b))
        (X * (2 * E₀ - a) - R * b) E₀ :=
      ((((hasDerivAt_pow 2 E₀).sub ((hasDerivAt_id' E₀).mul_const a)).const_mul X).sub
        (((hasDerivAt_id' E₀).mul_const b).const_mul R)).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun E : ℝ => E - E ^ 3) (1 - 3 * E₀ ^ 2) E₀ :=
      ((hasDerivAt_id' E₀).sub (hasDerivAt_pow 3 E₀)).congr_deriv (by push_cast; ring)
    refine ((((h1.div_const (R ^ 2 + X ^ 2)).const_mul p.η).neg.div (hasDerivAt_id' E₀) hE).add
      (h2.const_mul (p.η * p.α))).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  · rw [Criteria.det_characteristicMatrix_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    ring
  · rw [Criteria.eigenvalues_real_iff_discriminant_nonneg, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have key : ∀ A B C D K Q : ℝ, C * D = -(K ^ 2 * Q ^ 2) →
        (0 ≤ (A + B) ^ 2 - 4 * (A * B - C * D) ↔ 4 * K ^ 2 * Q ^ 2 ≤ (A - B) ^ 2) := by
      intro A B C D K Q h
      rw [h]
      constructor <;> intro h' <;> nlinarith
    exact key _ _ _ _ _ _ (by ring)

/-- **Correction to conclusion 1, stiff-DC dVOC: an oscillatory `(δ, E)` mode** (the case `R = 0`,
`E₀ = 1` of `stiffDC_amplitude`). For `η = α = 1`, `P₀ = 4/3`, `k_{p1} = k_{i1} = 0`,
`Z₁ = Z_g = j/2` (`X = 1`), `v_g = V = 5/3`, `I₂ = 0` and `δ₀ = arccos(3/5)` (`V sin δ₀ = 4/3`),
the point `(δ₀, E = 1, v₁ = 1, x_I = 0)` is an equilibrium of the `(δ, E)` rows, their Jacobian is
`[[−1, 4/3], [−4/3, −3]]`, and `−2 + j√7/3` is a characteristic root: the stiff-DC dVOC against a
stiff grid has an oscillatory mode. -/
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
    ⟨⟨I / 2, I / 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩ (by simp) (by simp) (R := 0) (X := 1)
    (by push_cast; ring) (by norm_num) (V := 5 / 3) (vg := ((5 / 3 : ℝ) : ℂ)) (Ic := 0) (by simp) 0
    (Real.arccos (3 / 5)) one_ne_zero
  refine ⟨⟨1, 1, 4 / 3, 0, 1, 0, 0⟩, ⟨⟨I / 2, I / 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, 5 / 3,
    Real.arccos (3 / 5), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hcos, hsin]; norm_num
  · rw [h1, hcos, hsin]; norm_num
  · convert hd0 using 1; simp [stiffDCJac, hcos, hsin]
  · convert hd1 using 1; simp [stiffDCJac, hcos, hsin]
  · convert hd2 using 1; simp [stiffDCJac, hcos, hsin]
  · convert hd3 using 1; simp [stiffDCJac]; norm_num
  · have h7 : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp [Linear.characteristicMatrix, Matrix.det_fin_two]
    linear_combination ((√7 : ℂ) ^ 2 / 9) * I_sq - (1 / 9 : ℂ) * h7

end DVOC.Params

end powerlib.GFM.FiveTypes
