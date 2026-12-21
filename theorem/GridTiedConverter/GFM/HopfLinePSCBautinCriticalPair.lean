import theorem.GridTiedConverter.GFM.HopfLinePSCBautinAlgebra

/-! # Hopf and fold points of power synchronization on a dynamic line, part `BautinCriticalPair`

Part `BautinCriticalPair` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `pc_isCriticalPair` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
namespace Internal
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

@[tmio M, powerlib_domain] theorem pc_isCriticalPair {f : State 3 → State 3}
    {g b κ σ w ω : ℝ} (hb : 0 < b) (hw : 0 < w) (hω : 0 < ω)
    (h1 : ω ^ 2 = σ ^ 2 + w ^ 2 - 2 * σ * κ) (h2 : g * b * w = 2 * σ * (ω ^ 2 + κ ^ 2))
    (hf : f 0 = 0) (hJ : jacobianC f 0 = pcJ g b κ σ w) :
    IsCriticalPair f 0 ω (pcQC b σ w ω I)
      ((starRingEnd ℂ (pcCC b κ σ w ω I))⁻¹ • pcLC b κ σ w ω I) := by
  have hj : (I : ℂ) ^ 2 = -1 := I_sq
  have hjc : starRingEnd ℂ I = -I := conj_I
  have h1c : (ω : ℂ) ^ 2 = (σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - 2 * σ * κ := by exact_mod_cast h1
  have h2c : (g : ℂ) * b * w = 2 * σ * ((ω : ℂ) ^ 2 + (κ : ℂ) ^ 2) := by exact_mod_cast h2
  have hR := conj_ofReal
  have hc0 : pcCC b κ σ w ω I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [pcCC] at h'
    norm_num at h'
    rcases h' with (h | h) | h <;> linarith
  refine ⟨⟨hω, ?_, ?_, ?_⟩, hf⟩
  · rw [hJ]
    exact pc_right hj h1c h2c
  · rw [hJ, Matrix.mulVec_smul, pc_left hj h1c h2c, smul_comm]
  · have hstar : star ((starRingEnd ℂ (pcCC b κ σ w ω I))⁻¹ • pcLC b κ σ w ω I) =
        (pcCC b κ σ w ω I)⁻¹ • star (pcLC b κ σ w ω I) := by
      ext k
      simp [Pi.star_apply]
    rw [hstar, smul_dotProduct, pc_norm (hR b) (hR κ) (hR σ) (hR w) (hR ω) hjc hj h1c,
      smul_eq_mul, inv_mul_cancel₀ hc0]


end Internal
end PSC
end powerlib.GFM.Line
