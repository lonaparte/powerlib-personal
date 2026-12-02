import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayerIdealDelta10Identity

noncomputable section
namespace powerlib.GFM.FullModel

namespace Params

variable (p : Params)

/-- `Δ₁₀` of the ideal design (`L_f, C_f, L_g ≠ 0`). -/
@[tmio M, powerlib_domain] theorem fastDelta_four_ideal (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) (hid : p.kff = 1 ∧ p.kdv = 1 ∧ p.Rv = 0 ∧ p.Xv = 0) :
    p.fastDelta 4 = p.Kic / p.Lf * (p.Kiv / p.Cf) * IdealLevel.delta10R (p.Kpc / p.Lf)
      (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0 (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf)
      (p.Kiv / p.Cf) := by
  simp only [fastDelta, p.fastCoeff_ideal hLf hCf hLg hid, Matrix.cons_val]
  exact IdealLevel.quinticBilharz10_eq _ _ _ _ _ _ _ _

/-- **The boundary layer of the ideal design, all five conditions explicit** (`L_f, C_f,
L_g ≠ 0`, `k_ff = k_dv = 1`, `Z_v = 0`, every other parameter value). -/
@[tmio M, powerlib_domain] theorem spectrallyStable_fastBlock_iff_ideal_explicit
    (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0) (hLg : p.Lg ≠ 0)
    (hid : p.kff = 1 ∧ p.kdv = 1 ∧ p.Rv = 0 ∧ p.Xv = 0) (δ : ℝ) :
    Linear.SpectrallyStable (p.fastBlock δ) ↔
      0 < (p.Kpc + p.Rf) / p.Lf + p.Rg / p.Lg ∧
        0 < FastLevel.delta4 (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0
          (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) 0 (p.Kiv / p.Cf) 0 0 0 ∧
        0 < IdealLevel.delta6 (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0
          (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (p.Kiv / p.Cf) ∧
        0 < IdealLevel.delta8 (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0
          (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (p.Kiv / p.Cf) ∧
        0 < p.Kic / p.Lf * (p.Kiv / p.Cf) * IdealLevel.delta10R (p.Kpc / p.Lf) (p.Kic / p.Lf)
          (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0 (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (p.Kiv / p.Cf) := by
  rw [p.spectrallyStable_fastBlock_iff_ideal hLf hCf hLg hid δ,
    p.fastDelta_four_ideal hLf hCf hLg hid]

end Params

end powerlib.GFM.FullModel
