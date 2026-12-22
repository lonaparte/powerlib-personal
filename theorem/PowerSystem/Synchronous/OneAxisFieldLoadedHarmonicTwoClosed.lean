import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoLeaves

/-! # The loaded one-axis machine: `harmG G 2` in closed form

`Loaded.harmG_two_loaded` writes the second harmonic coefficient `harmG harmData 2` of the loaded
one-axis machine as a composition of `let`s: the modal matrices `K0, K±, L0, L±1, L−2` and the
third-order ones, the solved vectors `C±1, C3, D±1, D3, D−3` and the scalars `a₁, b₁, a₂, b₂,
a₃, b₃`. The chain `OneAxisFieldLoadedHarmonicTwoChain01` … `Chain18` carries every
intermediate quantity `X` in the form `X · qXD = qXR + qXI j` and proves each step from the
forms of its inputs; `OneAxisFieldLoadedHarmonicTwoLeaves` gives the forms of the 34 inputs.
This file matches each `let` to its step of the chain — the modal entries through
`Loaded.modalK_apply`, the sparse form `![0, A x₀ + B x₂, C x₀]` of every perturbation matrix
and `Loaded.harmData_solve` — and composes the chain:
`harmG harmData 2 = qHR / qHD` with
`qHD = 14929920 ν¹⁴ s² (s² + ν²)⁵ (s² + 4ν²)³ (s² + 9ν²)² (s² + 16ν²)`
and `qHR` the explicit polynomial of `OneAxisFieldLoadedHarmonicTwoChain17`.

Scope.
* At the Hopf point of the loaded one-axis machine, under the hypotheses of
  `Loaded.response_closed` together with `0 < X_q + X_e` (the hypothesis of
  `Loaded.smA1_point`); in the reduced variables `w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`,
  `s = σ`, `ν`, `α = K₁δ/(2H)`, `β = K₁E/(2H)`, `γ = K₄δ/T'_{d0}`, `α₂ = K₁δδ/(2H)`,
  `β₂ = K₁δE/(2H)`, `γ₂ = K₄δδ/T'_{d0}`, `α₃ = K₁δδδ/(2H)`, `k = D_h/(2H)`, `V = V̂/T'_{d0}`.
* The sign of `qHR` (hence of `harmG harmData 2`) is not decided here.

Source: `Loaded.harmG_two_loaded` (`OneAxisFieldLoadedHarmonicTwo`); the steps
`HarmTwoChain.g…` of `OneAxisFieldLoadedHarmonicTwoChain01` … `Chain18`; the leaves
`HarmTwoChain.leaf_…` and `Loaded.z_closed`; `Loaded.response_closed`, `Loaded.R3c_closed`,
`Loaded.R3f_closed`, `Loaded.smA1_point`.

Results.
* `Loaded.harmG_two_closed` — `harmG harmData 2 = qHR / qHD` in the reduced variables.

Corrections.
None: an extension (the closed form of `harmG harmData 2`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smA1)
open powerlib.ParametricResonance.HopfThree (hopfLeft hopfRight hopfFieldLeft hopfFieldRight)
open BlockThirdOrderClosedForm (cj)
open CoupledThirdOrder (harmG)
open HarmTwoChain

namespace Loaded

variable (m : Loaded)

/-- The physical vector `Σⱼ cⱼ colⱼ` of a modal vector. -/
private def modalPhys (c : Fin 2 ⊕ Fin 1 → ℂ) : Fin 3 → ℂ :=
  fun k => c (Sum.inl 0) * m.rightVec k + c (Sum.inl 1) * star (m.rightVec k) +
    c (Sum.inr 0) * (m.fieldRight k : ℂ)

/-- A modal matrix applied to a modal vector. -/
@[tmio M, powerlib_domain] private theorem modalK_mulVec (M : Matrix (Fin 3) (Fin 3) ℂ)
    (c : Fin 2 ⊕ Fin 1 → ℂ) (i : Fin 2 ⊕ Fin 1) :
    (m.modalK M *ᵥ c) i = m.modalRow i ⬝ᵥ (M *ᵥ m.modalPhys c) := by
  simp only [Matrix.mulVec, dotProduct, m.modalK_apply, modalPhys, modalCol,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Pi.star_apply]
  ring

/-- A row against a sparse vector. -/
@[tmio M, powerlib_domain] private theorem dot3 (r : Fin 3 → ℂ) (y1 y2 : ℂ) :
    r ⬝ᵥ ![0, y1, y2] = r 1 * y1 + r 2 * y2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The `p`-entry of the solve at frequency `k`. -/
@[tmio M, powerlib_domain] private theorem solve_p (k : ℤ) (v : Fin 2 ⊕ Fin 1 → ℂ) (a ν : ℝ)
    (hν : ν = m.ν) (ha : (k : ℝ) - 1 = a) :
    m.harmData.base.solve k v (Sum.inl 0) = v (Sum.inl 0) / (I * ((a * ν : ℝ) : ℂ)) := by
  rw [m.harmData_solve, ← ha, hν]
  simp only [Sum.elim_inl, Matrix.cons_val_zero]
  push_cast
  ring_nf

/-- The `q`-entry of the solve at frequency `k`. -/
@[tmio M, powerlib_domain] private theorem solve_q (k : ℤ) (v : Fin 2 ⊕ Fin 1 → ℂ) (a ν : ℝ)
    (hν : ν = m.ν) (ha : (k : ℝ) + 1 = a) :
    m.harmData.base.solve k v (Sum.inl 1) = v (Sum.inl 1) / (I * ((a * ν : ℝ) : ℂ)) := by
  rw [m.harmData_solve, ← ha, hν]
  simp only [Sum.elim_inl, Matrix.cons_val_one, Matrix.head_cons]
  push_cast
  ring_nf

/-- The field entry of the solve at frequency `k`. -/
@[tmio M, powerlib_domain] private theorem solve_y (k : ℤ) (v : Fin 2 ⊕ Fin 1 → ℂ)
    (a ν s : ℝ) (hν : ν = m.ν) (hs : s = m.sigma) (ha : (k : ℝ) = a) :
    m.harmData.base.solve k v (Sum.inr 0) =
      v (Sum.inr 0) / (I * ((a * ν : ℝ) : ℂ) + (s : ℂ)) := by
  rw [m.harmData_solve, ← ha, hν, hs]
  simp only [Sum.elim_inr]
  push_cast
  ring_nf

/-- The resonant `p`-entry of the solve at frequency `1` is set to zero. -/
@[tmio M, powerlib_domain] private theorem solve_p1 (v : Fin 2 ⊕ Fin 1 → ℂ) :
    m.harmData.base.solve 1 v (Sum.inl 0) = 0 := by
  rw [m.harmData_solve]; simp

/-- The resonant `q`-entry of the solve at frequency `−1` is set to zero. -/
@[tmio M, powerlib_domain] private theorem solve_qm1 (v : Fin 2 ⊕ Fin 1 → ℂ) :
    m.harmData.base.solve (-1) v (Sum.inl 1) = 0 := by
  rw [m.harmData_solve]; simp

/-- The Hopf relations of the loaded machine in the reduced variables:
`d = −K₄/T'_{d0} = −(e + s)(e² + ν²)/(w c)`, `c ≠ 0`, `e + s ≠ 0`. -/
@[tmio M, powerlib_domain] private theorem hopf_reduced (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    -m.K4 / m.Td0 = -(-1 / m.tau + m.sigma) * ((-1 / m.tau) ^ 2 + m.ν ^ 2) /
      (m.ω₀ * (-m.K2 / (2 * m.H))) ∧ -m.K2 / (2 * m.H) ≠ 0 ∧ -1 / m.tau + m.sigma ≠ 0 := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) - m.ω₀ * (-m.K1 / (2 * m.H)) := by
    simp only [tau] at hβ; rw [hβ]; field_simp; ring
  have h2 : m.ω₀ * (-m.K1 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
        -m.K2 / (2 * m.H) * (-m.K4 / m.Td0)) =
        -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) * m.ν ^ 2 := by
    simp only [tau, sigma] at hγ
    rw [show -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) = 1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)
      by ring, ← hγ]
    field_simp
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  have hes : -1 / (m.K3 * m.Td0) + m.sigma ≠ 0 := by
    rw [show -1 / (m.K3 * m.Td0) + m.sigma = m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]
    exact div_ne_zero hD0 (by positivity)
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hD : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  have he2 : (-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2 ≠ 0 := by have := hν.ne'; positivity
  have hc : -m.K2 / (2 * m.H) ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero, zero_mul] at hD
    exact mul_ne_zero (neg_ne_zero.2 hes) he2 (by linarith)
  refine ⟨?_, hc, hes⟩
  simp only [tau]
  rw [eq_div_iff (mul_ne_zero hω.ne' hc)]
  linear_combination hD

set_option maxHeartbeats 20000000 in
/-- **`harmG harmData 2` of the loaded one-axis machine in closed form.** At the Hopf point,
in the reduced variables of `response_closed` and the curvatures of `R3f_closed`:
`harmG harmData 2 = qHR / qHD`, with
`qHD = 14929920 ν¹⁴ s² (s² + ν²)⁵ (s² + 4ν²)³ (s² + 9ν²)² (s² + 16ν²)`. -/
@[tmio M, powerlib_domain] theorem harmG_two_closed (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    harmG m.harmData 2 =
      qHR m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
          (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.K1δδ / (2 * m.H)) (m.K1δE / (2 * m.H))
          (m.K4δδ / m.Td0) (m.K1δδδ / (2 * m.H)) (m.Dh / (2 * m.H)) (m.Vh / m.Td0) /
        qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν := by
  obtain ⟨hdp, hc0, hes0⟩ := m.hopf_reduced hH hT ha hd hω hν hD0 hβ hγ
  obtain ⟨hw0v, hw1v, hw2v, -⟩ := m.response_closed hH hT ha hd hω hν hD0 hβ hγ hσ
  have hzv := m.z_closed hH hT ha hd hω hν hβ hσ
  have hR3c := m.R3c_closed hH hT ha hd hω hν hD0 hβ hγ hσ
  have hR3f := m.R3f_closed hH hT ha hd hω hν hD0 hβ hγ hσ
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
  have huv : m.leftVec = hopfLeft m.ω₀ (-m.sigma - -1 / m.tau) (-m.K2 / (2 * m.H)) (-1 / m.tau) m.ν
      := by
    rw [show -m.sigma - -1 / m.tau = -m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]; rfl
  have hlv : m.fieldLeft = hopfFieldLeft m.ω₀ (-m.sigma - -1 / m.tau) (-m.K2 / (2 * m.H)) (-1 /
      m.tau) m.ν := by
    rw [show -m.sigma - -1 / m.tau = -m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]; rfl
  have hrv : m.rightVec = hopfRight m.ω₀ (-(-1 / m.tau + m.sigma) * ((-1 / m.tau) ^ 2 + m.ν ^ 2) /
      (m.ω₀ * (-m.K2 / (2 * m.H)))) (-1 / m.tau) m.ν := by
    rw [← hdp]; rfl
  have hpv : m.fieldRight = hopfFieldRight m.ω₀ (-m.sigma - -1 / m.tau) (-(-1 / m.tau + m.sigma) *
      ((-1 / m.tau) ^ 2 + m.ν ^ 2) / (m.ω₀ * (-m.K2 / (2 * m.H)))) (-1 / m.tau) := by
    rw [← hdp, show -m.sigma - -1 / m.tau = -m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]; rfl
  have hν0 : m.ν ≠ 0 := hν.ne'
  have hs0 : m.sigma ≠ 0 := hσ.ne'
  have hw0 : m.ω₀ ≠ 0 := hω.ne'
  have hG := m.harmG_two_loaded
  extract_lets e1 K0 Kp Km L0 L1 Lm1 Lm2 S C3 C1 Cm1 a1 b1 D3 D1 Dm1 Dm3 a2 b2 a3 b3 at hG
  rw [hG]
  obtain ⟨w, hwv⟩ : ∃ x : ℝ, x = m.ω₀ := ⟨_, rfl⟩
  obtain ⟨c, hcv⟩ : ∃ x : ℝ, x = -m.K2 / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨e, hev⟩ : ∃ x : ℝ, x = -1 / m.tau := ⟨_, rfl⟩
  obtain ⟨s, hsv⟩ : ∃ x : ℝ, x = m.sigma := ⟨_, rfl⟩
  obtain ⟨ν, hνv⟩ : ∃ x : ℝ, x = m.ν := ⟨_, rfl⟩
  obtain ⟨α, hαv⟩ : ∃ x : ℝ, x = m.K1δ / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨β, hβv⟩ : ∃ x : ℝ, x = m.K1E / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨γ, hγv⟩ : ∃ x : ℝ, x = m.K4δ / m.Td0 := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂v⟩ : ∃ x : ℝ, x = m.K1δδ / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂v⟩ : ∃ x : ℝ, x = m.K1δE / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨γ₂, hγ₂v⟩ : ∃ x : ℝ, x = m.K4δδ / m.Td0 := ⟨_, rfl⟩
  obtain ⟨α₃, hα₃v⟩ : ∃ x : ℝ, x = m.K1δδδ / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨k, hkv⟩ : ∃ x : ℝ, x = m.Dh / (2 * m.H) := ⟨_, rfl⟩
  obtain ⟨V, hVv⟩ : ∃ x : ℝ, x = m.Vh / m.Td0 := ⟨_, rfl⟩
  simp only [← hcv, ← hev, ← hαv, ← hβv, ← hγv, ← hα₂v, ← hβ₂v, ← hγ₂v, ← hα₃v, ← hkv, ← hVv, ← hwv,
      ← hsv, ← hνv] at hc0 hes0 hw0v hw1v hw2v hzv hR3c hR3f huv hlv hrv hpv hν0 hs0 hw0 ⊢
  have L_u1 := leaf_u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_u2 := leaf_u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_l1 := leaf_l1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_l2 := leaf_l2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_r0 := leaf_r0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_r1 := leaf_r1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_r2 := leaf_r2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_p0 := leaf_p0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_p1 := leaf_p1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_p2 := leaf_p2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_z0 := leaf_z0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_z2 := leaf_z2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_z0r := leaf_z0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_z0i := leaf_z0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_z2r := leaf_z2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_z2i := leaf_z2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_w00 := leaf_w00 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_w02 := leaf_w02 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_w10 := leaf_w10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_w12 := leaf_w12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_w20 := leaf_w20 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_w22 := leaf_w22 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_v00 := leaf_v00 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_v02 := leaf_v02 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hes0
  have L_v10 := leaf_v10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_v12 := leaf_v12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hes0
  have L_kc0 := leaf_kc0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_kc1 := leaf_kc1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_kc2 := leaf_kc2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_q0 := leaf_q0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_q1 := leaf_q1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_q2 := leaf_q2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_q3 := leaf_q3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  have L_q4 := leaf_q4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 hs0 hw0 hc0 hes0
  obtain ⟨X_X1, hX_X1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (zClosed w c e s ν V 0) + (-1:ℂ) * (β : ℂ)
      * (zClosed w c e s ν V 2) := ⟨_, rfl⟩
  have G_X1 := gX1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X1 (zClosed w c e s ν V 0) (zClosed w c e s ν V
      2) hX_X1 L_z0 L_z2
  obtain ⟨X_Y1, hX_Y1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (zClosed w c e s ν V 0) := ⟨_, rfl⟩
  have G_Y1 := gY1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y1 (zClosed w c e s ν V 0) hX_Y1 L_z0
  obtain ⟨X_Z1, hX_Z1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (zClosed w c e s ν V 0) := ⟨_, rfl⟩
  have G_Z1 := gZ1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z1 (zClosed w c e s ν V 0) hX_Z1 L_z0
  obtain ⟨X_Xc_0, hX_Xc_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) + (-1:ℂ) * (β : ℂ) * (((w0Closed w c e s ν α β γ V 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Xc_0 := gXcu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xc_0 (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) (((w0Closed w c e s ν α β γ V 2 : ℝ) : ℂ)) hX_Xc_0 L_w00 L_w02
  obtain ⟨X_Xc_1, hX_Xc_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (α₂ : ℂ) * ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).re : ℝ) : ℂ)) + (-1/2:ℂ) * (β₂ : ℂ) * ((((zClosed w c e s ν V
      0).re : ℝ) : ℂ)) * ((((zClosed w c e s ν V 2).re : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Xc_1 := gXcu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xc_1 ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) ((((zClosed w c e s ν V 2).re : ℝ) : ℂ)) hX_Xc_1 L_z0r L_z2r
  obtain ⟨X_Xc_2, hX_Xc_2⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (α₂ : ℂ) * ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).im : ℝ) : ℂ)) + (-1/2:ℂ) * (β₂ : ℂ) * ((((zClosed w c e s ν V
      0).im : ℝ) : ℂ)) * ((((zClosed w c e s ν V 2).im : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Xc_2 := gXcu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xc_2 ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) ((((zClosed w c e s ν V 2).im : ℝ) : ℂ)) hX_Xc_2 L_z0i L_z2i
  obtain ⟨X_Xc, hX_Xc⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Xc_0 + (1:ℂ) * X_Xc_1 + (1:ℂ) * X_Xc_2 := ⟨_, rfl⟩
  have G_Xc := gXc w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Xc X_Xc_0 X_Xc_1 X_Xc_2 hX_Xc G_Xc_0 G_Xc_1
      G_Xc_2
  obtain ⟨X_Yc_0, hX_Yc_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) := ⟨_, rfl⟩
  have G_Yc_0 := gYcu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Yc_0 (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) hX_Yc_0 L_w00
  obtain ⟨X_Yc_1, hX_Yc_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (β₂ : ℂ) * ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).re : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Yc_1 := gYcu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Yc_1 ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) hX_Yc_1 L_z0r
  obtain ⟨X_Yc_2, hX_Yc_2⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (β₂ : ℂ) * ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).im : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Yc_2 := gYcu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Yc_2 ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) hX_Yc_2 L_z0i
  obtain ⟨X_Yc, hX_Yc⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Yc_0 + (1:ℂ) * X_Yc_1 + (1:ℂ) * X_Yc_2 := ⟨_, rfl⟩
  have G_Yc := gYc w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Yc X_Yc_0 X_Yc_1 X_Yc_2 hX_Yc G_Yc_0 G_Yc_1
      G_Yc_2
  obtain ⟨X_Zc_0, hX_Zc_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) := ⟨_, rfl⟩
  have G_Zc_0 := gZcu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zc_0 (((w0Closed w c e s ν α β γ V 0 : ℝ) :
      ℂ)) hX_Zc_0 L_w00
  obtain ⟨X_Zc_1, hX_Zc_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (γ₂ : ℂ) * ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).re : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Zc_1 := gZcu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zc_1 ((((zClosed w c e s ν V 0).re : ℝ) :
      ℂ)) hX_Zc_1 L_z0r
  obtain ⟨X_Zc_2, hX_Zc_2⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (γ₂ : ℂ) * ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) * ((((zClosed w c e s ν V 0).im : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Zc_2 := gZcu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zc_2 ((((zClosed w c e s ν V 0).im : ℝ) :
      ℂ)) hX_Zc_2 L_z0i
  obtain ⟨X_Zc, hX_Zc⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Zc_0 + (1:ℂ) * X_Zc_1 + (1:ℂ) * X_Zc_2 := ⟨_, rfl⟩
  have G_Zc := gZc w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Zc X_Zc_0 X_Zc_1 X_Zc_2 hX_Zc G_Zc_0 G_Zc_1
      G_Zc_2
  obtain ⟨X_Xf, hX_Xf⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (w1Closed w c e s ν k V 0) + (-1:ℂ) * (β :
      ℂ) * (w1Closed w c e s ν k V 2) := ⟨_, rfl⟩
  have G_Xf := gXf w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xf (w1Closed w c e s ν k V 0) (w1Closed w c e s
      ν k V 2) hX_Xf L_w10 L_w12
  obtain ⟨X_Yf, hX_Yf⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (w1Closed w c e s ν k V 0) := ⟨_, rfl⟩
  have G_Yf := gYf w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Yf (w1Closed w c e s ν k V 0) hX_Yf L_w10
  obtain ⟨X_Zf, hX_Zf⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (w1Closed w c e s ν k V 0) := ⟨_, rfl⟩
  have G_Zf := gZf w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zf (w1Closed w c e s ν k V 0) hX_Zf L_w10
  obtain ⟨X_Xs_0, hX_Xs_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (w2Closed w c e s ν α β γ V 0) + (-1:ℂ)
      * (β : ℂ) * (w2Closed w c e s ν α β γ V 2) := ⟨_, rfl⟩
  have G_Xs_0 := gXsu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xs_0 (w2Closed w c e s ν α β γ V 0)
      (w2Closed w c e s ν α β γ V 2) hX_Xs_0 L_w20 L_w22
  obtain ⟨X_Xs_1, hX_Xs_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (α₂ : ℂ) * (zClosed w c e s ν V 0) * (zClosed w
      c e s ν V 0) + (-1/2:ℂ) * (β₂ : ℂ) * (zClosed w c e s ν V 0) * (zClosed w c e s ν V 2) := ⟨_,
      rfl⟩
  have G_Xs_1 := gXsu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xs_1 (zClosed w c e s ν V 0) (zClosed w c e
      s ν V 2) hX_Xs_1 L_z0 L_z2
  obtain ⟨X_Xs, hX_Xs⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Xs_0 + (1:ℂ) * X_Xs_1 := ⟨_, rfl⟩
  have G_Xs := gXs w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Xs X_Xs_0 X_Xs_1 hX_Xs G_Xs_0 G_Xs_1
  obtain ⟨X_Ys_0, hX_Ys_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (w2Closed w c e s ν α β γ V 0) := ⟨_,
      rfl⟩
  have G_Ys_0 := gYsu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Ys_0 (w2Closed w c e s ν α β γ V 0) hX_Ys_0
      L_w20
  obtain ⟨X_Ys_1, hX_Ys_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (β₂ : ℂ) * (zClosed w c e s ν V 0) * (zClosed w
      c e s ν V 0) := ⟨_, rfl⟩
  have G_Ys_1 := gYsu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Ys_1 (zClosed w c e s ν V 0) hX_Ys_1 L_z0
  obtain ⟨X_Ys, hX_Ys⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Ys_0 + (1:ℂ) * X_Ys_1 := ⟨_, rfl⟩
  have G_Ys := gYs w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Ys X_Ys_0 X_Ys_1 hX_Ys G_Ys_0 G_Ys_1
  obtain ⟨X_Zs_0, hX_Zs_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (w2Closed w c e s ν α β γ V 0) := ⟨_,
      rfl⟩
  have G_Zs_0 := gZsu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zs_0 (w2Closed w c e s ν α β γ V 0) hX_Zs_0
      L_w20
  obtain ⟨X_Zs_1, hX_Zs_1⟩ : ∃ x : ℂ, x = (-1/4:ℂ) * (γ₂ : ℂ) * (zClosed w c e s ν V 0) * (zClosed w
      c e s ν V 0) := ⟨_, rfl⟩
  have G_Zs_1 := gZsu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zs_1 (zClosed w c e s ν V 0) hX_Zs_1 L_z0
  obtain ⟨X_Zs, hX_Zs⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Zs_0 + (1:ℂ) * X_Zs_1 := ⟨_, rfl⟩
  have G_Zs := gZs w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Zs X_Zs_0 X_Zs_1 hX_Zs G_Zs_0 G_Zs_1
  obtain ⟨X_X3c_0, hX_X3c_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) + (-1:ℂ) * (β : ℂ) * (((v0Closed w c e s ν α β γ k V 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_X3c_0 := gX3cu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3c_0 (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) (((v0Closed w c e s ν α β γ k V 2 : ℝ) : ℂ)) hX_X3c_0 L_v00 L_v02
  obtain ⟨X_X3c_1, hX_X3c_1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α₂ : ℂ) * (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) + (-1:ℂ) * (β₂ : ℂ) * (((kyCClosed w c e s ν k V 2 : ℝ) : ℂ)) + (-1:ℂ) * (β₂ : ℂ) *
      (((kyCClosed w c e s ν k V 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_X3c_1 := gX3cu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3c_1 (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) (((kyCClosed w c e s ν k V 2 : ℝ) : ℂ)) (((kyCClosed w c e s ν k V 1 : ℝ) : ℂ)) hX_X3c_1
      L_kc0 L_kc2 L_kc1
  obtain ⟨X_X3c, hX_X3c⟩ : ∃ x : ℂ, x = (1:ℂ) * X_X3c_0 + (1:ℂ) * X_X3c_1 := ⟨_, rfl⟩
  have G_X3c := gX3c w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3c X_X3c_0 X_X3c_1 hX_X3c G_X3c_0 G_X3c_1
  obtain ⟨X_Y3c_0, hX_Y3c_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Y3c_0 := gY3cu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3c_0 (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) hX_Y3c_0 L_v00
  obtain ⟨X_Y3c_1, hX_Y3c_1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β₂ : ℂ) * (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) := ⟨_, rfl⟩
  have G_Y3c_1 := gY3cu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3c_1 (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) hX_Y3c_1 L_kc0
  obtain ⟨X_Y3c, hX_Y3c⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Y3c_0 + (1:ℂ) * X_Y3c_1 := ⟨_, rfl⟩
  have G_Y3c := gY3c w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3c X_Y3c_0 X_Y3c_1 hX_Y3c G_Y3c_0 G_Y3c_1
  obtain ⟨X_Z3c_0, hX_Z3c_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Z3c_0 := gZ3cu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3c_0 (((v0Closed w c e s ν α β γ k V 0 :
      ℝ) : ℂ)) hX_Z3c_0 L_v00
  obtain ⟨X_Z3c_1, hX_Z3c_1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ₂ : ℂ) * (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) := ⟨_, rfl⟩
  have G_Z3c_1 := gZ3cu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3c_1 (((kyCClosed w c e s ν k V 0 : ℝ) :
      ℂ)) hX_Z3c_1 L_kc0
  obtain ⟨X_Z3c, hX_Z3c⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Z3c_0 + (1:ℂ) * X_Z3c_1 := ⟨_, rfl⟩
  have G_Z3c := gZ3c w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3c X_Z3c_0 X_Z3c_1 hX_Z3c G_Z3c_0 G_Z3c_1
  obtain ⟨X_X3f_0, hX_X3f_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α : ℂ) * (v1Closed w c e s ν α β γ α₂ β₂ γ₂ k
      V 0) + (-1:ℂ) * (β : ℂ) * (v1Closed w c e s ν α β γ α₂ β₂ γ₂ k V 2) := ⟨_, rfl⟩
  have G_X3f_0 := gX3fu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3f_0 (v1Closed w c e s ν α β γ α₂ β₂ γ₂
      k V 0) (v1Closed w c e s ν α β γ α₂ β₂ γ₂ k V 2) hX_X3f_0 L_v10 L_v12
  obtain ⟨X_X3f_1, hX_X3f_1⟩ : ∃ x : ℂ, x = (-1/6:ℂ) * (α₃ : ℂ) * (r3PiecesClosed w c e s ν α β γ V
      0) := ⟨_, rfl⟩
  have G_X3f_1 := gX3fu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3f_1 (r3PiecesClosed w c e s ν α β γ V
      0) hX_X3f_1 L_q0
  obtain ⟨X_X3f_2, hX_X3f_2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * (β : ℂ) * (r3PiecesClosed w c e s ν α β γ V 1)
      := ⟨_, rfl⟩
  have G_X3f_2 := gX3fu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3f_2 (r3PiecesClosed w c e s ν α β γ V
      1) hX_X3f_2 L_q1
  obtain ⟨X_X3f_3, hX_X3f_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * (α₂ : ℂ) * (r3PiecesClosed w c e s ν α β γ V 2)
      + (-1:ℂ) * (β₂ : ℂ) * (r3PiecesClosed w c e s ν α β γ V 4) + (-1:ℂ) * (β₂ : ℂ) *
      (r3PiecesClosed w c e s ν α β γ V 3) := ⟨_, rfl⟩
  have G_X3f_3 := gX3fu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3f_3 (r3PiecesClosed w c e s ν α β γ V
      2) (r3PiecesClosed w c e s ν α β γ V 4) (r3PiecesClosed w c e s ν α β γ V 3) hX_X3f_3 L_q2
      L_q4 L_q3
  obtain ⟨X_X3f, hX_X3f⟩ : ∃ x : ℂ, x = (1:ℂ) * X_X3f_0 + (1:ℂ) * X_X3f_1 + (1:ℂ) * X_X3f_2 + (1:ℂ)
      * X_X3f_3 := ⟨_, rfl⟩
  have G_X3f := gX3f w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_X3f X_X3f_0 X_X3f_1 X_X3f_2 X_X3f_3 hX_X3f
      G_X3f_0 G_X3f_1 G_X3f_2 G_X3f_3
  obtain ⟨X_Y3f_0, hX_Y3f_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β : ℂ) * (v1Closed w c e s ν α β γ α₂ β₂ γ₂ k
      V 0) := ⟨_, rfl⟩
  have G_Y3f_0 := gY3fu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3f_0 (v1Closed w c e s ν α β γ α₂ β₂ γ₂
      k V 0) hX_Y3f_0 L_v10
  obtain ⟨X_Y3f_1, hX_Y3f_1⟩ : ∃ x : ℂ, x = (1/6:ℂ) * (β : ℂ) * (r3PiecesClosed w c e s ν α β γ V 0)
      := ⟨_, rfl⟩
  have G_Y3f_1 := gY3fu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3f_1 (r3PiecesClosed w c e s ν α β γ V
      0) hX_Y3f_1 L_q0
  obtain ⟨X_Y3f_2, hX_Y3f_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (β₂ : ℂ) * (r3PiecesClosed w c e s ν α β γ V 2)
      := ⟨_, rfl⟩
  have G_Y3f_2 := gY3fu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3f_2 (r3PiecesClosed w c e s ν α β γ V
      2) hX_Y3f_2 L_q2
  obtain ⟨X_Y3f, hX_Y3f⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Y3f_0 + (1:ℂ) * X_Y3f_1 + (1:ℂ) * X_Y3f_2 := ⟨_,
      rfl⟩
  have G_Y3f := gY3f w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Y3f X_Y3f_0 X_Y3f_1 X_Y3f_2 hX_Y3f G_Y3f_0
      G_Y3f_1 G_Y3f_2
  obtain ⟨X_Z3f_0, hX_Z3f_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ : ℂ) * (v1Closed w c e s ν α β γ α₂ β₂ γ₂ k
      V 0) := ⟨_, rfl⟩
  have G_Z3f_0 := gZ3fu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3f_0 (v1Closed w c e s ν α β γ α₂ β₂ γ₂
      k V 0) hX_Z3f_0 L_v10
  obtain ⟨X_Z3f_1, hX_Z3f_1⟩ : ∃ x : ℂ, x = (1/6:ℂ) * (γ : ℂ) * (r3PiecesClosed w c e s ν α β γ V 0)
      := ⟨_, rfl⟩
  have G_Z3f_1 := gZ3fu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3f_1 (r3PiecesClosed w c e s ν α β γ V
      0) hX_Z3f_1 L_q0
  obtain ⟨X_Z3f_2, hX_Z3f_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (γ₂ : ℂ) * (r3PiecesClosed w c e s ν α β γ V 2)
      := ⟨_, rfl⟩
  have G_Z3f_2 := gZ3fu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3f_2 (r3PiecesClosed w c e s ν α β γ V
      2) hX_Z3f_2 L_q2
  obtain ⟨X_Z3f, hX_Z3f⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Z3f_0 + (1:ℂ) * X_Z3f_1 + (1:ℂ) * X_Z3f_2 := ⟨_,
      rfl⟩
  have G_Z3f := gZ3f w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Z3f X_Z3f_0 X_Z3f_1 X_Z3f_2 hX_Z3f G_Z3f_0
      G_Z3f_1 G_Z3f_2
  obtain ⟨X_a1, hX_a1⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * (hopfLeft w (-s - e) c e ν 1) * (hopfRight
      w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_a1 := ga1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_a1 (hopfLeft w (-s - e) c e ν 1) (hopfRight
      w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_a1 L_u1 L_r1
  obtain ⟨X_K0eq, hX_K0eq⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * star (hopfLeft w (-s - e) c e ν 1) *
      (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_K0eq := gK0eq w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_K0eq (hopfLeft w (-s - e) c e ν 1)
      (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_K0eq L_u1 L_r1
  obtain ⟨X_C1q, hX_C1q⟩ : ∃ x : ℂ, x = X_K0eq / (I * (((2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_C1q := gC1q w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_C1q X_K0eq hX_C1q G_K0eq
  obtain ⟨X_K0ey, hX_K0ey⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 :
      ℝ) : ℂ)) * (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_K0ey := gK0ey w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_K0ey (((hopfFieldLeft w (-s - e) c e ν 1 :
      ℝ) : ℂ)) (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_K0ey L_l1 L_r1
  obtain ⟨X_C1y, hX_C1y⟩ : ∃ x : ℂ, x = X_K0ey / (I * (((1:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_, rfl⟩
  have G_C1y := gC1y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_C1y X_K0ey hX_C1y G_K0ey
  obtain ⟨X_mKm1_0, hX_mKm1_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mKm1_0 := gmKm1u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKm1_0 X_X1 (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mKm1_0 G_X1 L_r0
  obtain ⟨X_mKm1_1, hX_mKm1_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_mKm1_1 := gmKm1u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mKm1_1 X_Y1 (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_mKm1_1 G_Y1 L_r2
  obtain ⟨X_mKm1, hX_mKm1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mKm1_0 + (1:ℂ) * X_mKm1_1 := ⟨_, rfl⟩
  have G_mKm1 := gmKm1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKm1 X_mKm1_0 X_mKm1_1 hX_mKm1 G_mKm1_0
      G_mKm1_1
  obtain ⟨X_mKm2, hX_mKm2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mKm2 := gmKm2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKm2 X_Z1 (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) hX_mKm2 G_Z1 L_r0
  obtain ⟨X_mKp1_0, hX_mKp1_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_X1 * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mKp1_0 := gmKp1u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKp1_0 X_X1 (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mKp1_0 G_X1 L_r0
  obtain ⟨X_mKp1_1, hX_mKp1_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Y1 * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_mKp1_1 := gmKp1u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mKp1_1 X_Y1 (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_mKp1_1 G_Y1 L_r2
  obtain ⟨X_mKp1, hX_mKp1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mKp1_0 + (1:ℂ) * X_mKp1_1 := ⟨_, rfl⟩
  have G_mKp1 := gmKp1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKp1 X_mKp1_0 X_mKp1_1 hX_mKp1 G_mKp1_0
      G_mKp1_1
  obtain ⟨X_mKp2, hX_mKp2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Z1 * (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2)
      / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mKp2 := gmKp2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mKp2 X_Z1 (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) hX_mKp2 G_Z1 L_r0
  obtain ⟨X_b1_0, hX_b1_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_mKm1 := ⟨_,
      rfl⟩
  have G_b1_0 := gb1u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b1_0 (hopfLeft w (-s - e) c e ν 1) X_mKm1
      hX_b1_0 L_u1 G_mKm1
  obtain ⟨X_b1_1, hX_b1_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_mKm2 := ⟨_,
      rfl⟩
  have G_b1_1 := gb1u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b1_1 (hopfLeft w (-s - e) c e ν 2) X_mKm2
      hX_b1_1 L_u2 G_mKm2
  obtain ⟨X_b1, hX_b1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_b1_0 + (1:ℂ) * X_b1_1 := ⟨_, rfl⟩
  have G_b1 := gb1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b1 X_b1_0 X_b1_1 hX_b1 G_b1_0 G_b1_1
  obtain ⟨X_Kmep_0, hX_Kmep_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_mKm1 := ⟨_,
      rfl⟩
  have G_Kmep_0 := gKmepu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kmep_0 (hopfLeft w (-s - e) c e ν 1)
      X_mKm1 hX_Kmep_0 L_u1 G_mKm1
  obtain ⟨X_Kmep_1, hX_Kmep_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_mKm2 := ⟨_,
      rfl⟩
  have G_Kmep_1 := gKmepu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Kmep_1 (hopfLeft w (-s - e) c e ν
      2) X_mKm2 hX_Kmep_1 L_u2 G_mKm2
  obtain ⟨X_Kmep, hX_Kmep⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Kmep_0 + (1:ℂ) * X_Kmep_1 := ⟨_, rfl⟩
  have G_Kmep := gKmep w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kmep X_Kmep_0 X_Kmep_1 hX_Kmep G_Kmep_0
      G_Kmep_1
  obtain ⟨X_Cm1p, hX_Cm1p⟩ : ∃ x : ℂ, x = X_Kmep / (I * (((-2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Cm1p := gCm1p w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Cm1p X_Kmep hX_Cm1p G_Kmep
  obtain ⟨X_Kmey_0, hX_Kmey_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) : ℂ))
      * X_mKm1 := ⟨_, rfl⟩
  have G_Kmey_0 := gKmeyu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kmey_0 (((hopfFieldLeft w (-s - e) c e
      ν 1 : ℝ) : ℂ)) X_mKm1 hX_Kmey_0 L_l1 G_mKm1
  obtain ⟨X_Kmey_1, hX_Kmey_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) : ℂ))
      * X_mKm2 := ⟨_, rfl⟩
  have G_Kmey_1 := gKmeyu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kmey_1 (((hopfFieldLeft w (-s - e) c e
      ν 2 : ℝ) : ℂ)) X_mKm2 hX_Kmey_1 L_l2 G_mKm2
  obtain ⟨X_Kmey, hX_Kmey⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Kmey_0 + (1:ℂ) * X_Kmey_1 := ⟨_, rfl⟩
  have G_Kmey := gKmey w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kmey X_Kmey_0 X_Kmey_1 hX_Kmey G_Kmey_0
      G_Kmey_1
  obtain ⟨X_Cm1y, hX_Cm1y⟩ : ∃ x : ℂ, x = X_Kmey / (I * (((-1:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_,
      rfl⟩
  have G_Cm1y := gCm1y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Cm1y X_Kmey hX_Cm1y G_Kmey
  obtain ⟨X_Kpep_0, hX_Kpep_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_mKp1 := ⟨_,
      rfl⟩
  have G_Kpep_0 := gKpepu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpep_0 (hopfLeft w (-s - e) c e ν 1)
      X_mKp1 hX_Kpep_0 L_u1 G_mKp1
  obtain ⟨X_Kpep_1, hX_Kpep_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_mKp2 := ⟨_,
      rfl⟩
  have G_Kpep_1 := gKpepu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Kpep_1 (hopfLeft w (-s - e) c e ν
      2) X_mKp2 hX_Kpep_1 L_u2 G_mKp2
  obtain ⟨X_Kpep, hX_Kpep⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Kpep_0 + (1:ℂ) * X_Kpep_1 := ⟨_, rfl⟩
  have G_Kpep := gKpep w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpep X_Kpep_0 X_Kpep_1 hX_Kpep G_Kpep_0
      G_Kpep_1
  obtain ⟨X_C3p, hX_C3p⟩ : ∃ x : ℂ, x = X_Kpep / (I * (((2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_C3p := gC3p w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_C3p X_Kpep hX_C3p G_Kpep
  obtain ⟨X_Kpeq_0, hX_Kpeq_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_mKp1 :=
      ⟨_, rfl⟩
  have G_Kpeq_0 := gKpequ0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpeq_0 (hopfLeft w (-s - e) c e ν 1)
      X_mKp1 hX_Kpeq_0 L_u1 G_mKp1
  obtain ⟨X_Kpeq_1, hX_Kpeq_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_mKp2 :=
      ⟨_, rfl⟩
  have G_Kpeq_1 := gKpequ1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpeq_1 (hopfLeft w (-s - e) c e ν 2)
      X_mKp2 hX_Kpeq_1 L_u2 G_mKp2
  obtain ⟨X_Kpeq, hX_Kpeq⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Kpeq_0 + (1:ℂ) * X_Kpeq_1 := ⟨_, rfl⟩
  have G_Kpeq := gKpeq w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpeq X_Kpeq_0 X_Kpeq_1 hX_Kpeq G_Kpeq_0
      G_Kpeq_1
  obtain ⟨X_C3q, hX_C3q⟩ : ∃ x : ℂ, x = X_Kpeq / (I * (((4:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_C3q := gC3q w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_C3q X_Kpeq hX_C3q G_Kpeq
  obtain ⟨X_Kpey_0, hX_Kpey_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) : ℂ))
      * X_mKp1 := ⟨_, rfl⟩
  have G_Kpey_0 := gKpeyu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpey_0 (((hopfFieldLeft w (-s - e) c e
      ν 1 : ℝ) : ℂ)) X_mKp1 hX_Kpey_0 L_l1 G_mKp1
  obtain ⟨X_Kpey_1, hX_Kpey_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) : ℂ))
      * X_mKp2 := ⟨_, rfl⟩
  have G_Kpey_1 := gKpeyu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpey_1 (((hopfFieldLeft w (-s - e) c e
      ν 2 : ℝ) : ℂ)) X_mKp2 hX_Kpey_1 L_l2 G_mKp2
  obtain ⟨X_Kpey, hX_Kpey⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Kpey_0 + (1:ℂ) * X_Kpey_1 := ⟨_, rfl⟩
  have G_Kpey := gKpey w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Kpey X_Kpey_0 X_Kpey_1 hX_Kpey G_Kpey_0
      G_Kpey_1
  obtain ⟨X_C3y, hX_C3y⟩ : ∃ x : ℂ, x = X_Kpey / (I * (((3:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_, rfl⟩
  have G_C3y := gC3y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_C3y X_Kpey hX_C3y G_Kpey
  obtain ⟨X_xC10_0, hX_xC10_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xC10_0 := gxC10u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC10_0 X_C1q (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xC10_0 G_C1q L_r0
  obtain ⟨X_xC10_1, hX_xC10_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC10_1 := gxC10u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC10_1 X_C1y (((hopfFieldRight w (-s -
      e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xC10_1 G_C1y L_p0
  obtain ⟨X_xC10, hX_xC10⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC10_0 + (1:ℂ) * X_xC10_1 := ⟨_, rfl⟩
  have G_xC10 := gxC10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC10 X_xC10_0 X_xC10_1 hX_xC10 G_xC10_0
      G_xC10_1
  obtain ⟨X_xC11_0, hX_xC11_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xC11_0 := gxC11u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC11_0 X_C1q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xC11_0 G_C1q L_r1
  obtain ⟨X_xC11_1, hX_xC11_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC11_1 := gxC11u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC11_1 X_C1y (((hopfFieldRight w (-s -
      e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xC11_1 G_C1y L_p1
  obtain ⟨X_xC11, hX_xC11⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC11_0 + (1:ℂ) * X_xC11_1 := ⟨_, rfl⟩
  have G_xC11 := gxC11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC11 X_xC11_0 X_xC11_1 hX_xC11 G_xC11_0
      G_xC11_1
  obtain ⟨X_xC12_0, hX_xC12_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xC12_0 := gxC12u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC12_0 X_C1q (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xC12_0 G_C1q L_r2
  obtain ⟨X_xC12_1, hX_xC12_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC12_1 := gxC12u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC12_1 X_C1y (((hopfFieldRight w (-s -
      e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xC12_1 G_C1y L_p2
  obtain ⟨X_xC12, hX_xC12⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC12_0 + (1:ℂ) * X_xC12_1 := ⟨_, rfl⟩
  have G_xC12 := gxC12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC12 X_xC12_0 X_xC12_1 hX_xC12 G_xC12_0
      G_xC12_1
  obtain ⟨X_xCm10_0, hX_xCm10_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xCm10_0 := gxCm10u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xCm10_0 X_Cm1p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xCm10_0 G_Cm1p L_r0
  obtain ⟨X_xCm10_1, hX_xCm10_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xCm10_1 := gxCm10u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xCm10_1 X_Cm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xCm10_1 G_Cm1y L_p0
  obtain ⟨X_xCm10, hX_xCm10⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xCm10_0 + (1:ℂ) * X_xCm10_1 := ⟨_, rfl⟩
  have G_xCm10 := gxCm10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xCm10 X_xCm10_0 X_xCm10_1 hX_xCm10
      G_xCm10_0 G_xCm10_1
  obtain ⟨X_xCm11_0, hX_xCm11_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xCm11_0 := gxCm11u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xCm11_0 X_Cm1p (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xCm11_0 G_Cm1p L_r1
  obtain ⟨X_xCm11_1, hX_xCm11_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xCm11_1 := gxCm11u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xCm11_1 X_Cm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xCm11_1 G_Cm1y L_p1
  obtain ⟨X_xCm11, hX_xCm11⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xCm11_0 + (1:ℂ) * X_xCm11_1 := ⟨_, rfl⟩
  have G_xCm11 := gxCm11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xCm11 X_xCm11_0 X_xCm11_1 hX_xCm11
      G_xCm11_0 G_xCm11_1
  obtain ⟨X_xCm12_0, hX_xCm12_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xCm12_0 := gxCm12u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xCm12_0 X_Cm1p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xCm12_0 G_Cm1p L_r2
  obtain ⟨X_xCm12_1, hX_xCm12_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Cm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xCm12_1 := gxCm12u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xCm12_1 X_Cm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xCm12_1 G_Cm1y L_p2
  obtain ⟨X_xCm12, hX_xCm12⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xCm12_0 + (1:ℂ) * X_xCm12_1 := ⟨_, rfl⟩
  have G_xCm12 := gxCm12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xCm12 X_xCm12_0 X_xCm12_1 hX_xCm12
      G_xCm12_0 G_xCm12_1
  obtain ⟨X_xC30_0, hX_xC30_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xC30_0 := gxC30u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC30_0 X_C3p (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xC30_0 G_C3p L_r0
  obtain ⟨X_xC30_1, hX_xC30_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xC30_1 := gxC30u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC30_1 X_C3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xC30_1 G_C3q L_r0
  obtain ⟨X_xC30_2, hX_xC30_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC30_2 := gxC30u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xC30_2 X_C3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xC30_2 G_C3y L_p0
  obtain ⟨X_xC30, hX_xC30⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC30_0 + (1:ℂ) * X_xC30_1 + (1:ℂ) * X_xC30_2 :=
      ⟨_, rfl⟩
  have G_xC30 := gxC30 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC30 X_xC30_0 X_xC30_1 X_xC30_2 hX_xC30
      G_xC30_0 G_xC30_1 G_xC30_2
  obtain ⟨X_xC31_0, hX_xC31_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xC31_0 := gxC31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC31_0 X_C3p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xC31_0 G_C3p L_r1
  obtain ⟨X_xC31_1, hX_xC31_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xC31_1 := gxC31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC31_1 X_C3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xC31_1 G_C3q L_r1
  obtain ⟨X_xC31_2, hX_xC31_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC31_2 := gxC31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xC31_2 X_C3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xC31_2 G_C3y L_p1
  obtain ⟨X_xC31, hX_xC31⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC31_0 + (1:ℂ) * X_xC31_1 + (1:ℂ) * X_xC31_2 :=
      ⟨_, rfl⟩
  have G_xC31 := gxC31 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC31 X_xC31_0 X_xC31_1 X_xC31_2 hX_xC31
      G_xC31_0 G_xC31_1 G_xC31_2
  obtain ⟨X_xC32_0, hX_xC32_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xC32_0 := gxC32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xC32_0 X_C3p (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xC32_0 G_C3p L_r2
  obtain ⟨X_xC32_1, hX_xC32_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xC32_1 := gxC32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC32_1 X_C3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xC32_1 G_C3q L_r2
  obtain ⟨X_xC32_2, hX_xC32_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_C3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xC32_2 := gxC32u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xC32_2 X_C3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xC32_2 G_C3y L_p2
  obtain ⟨X_xC32, hX_xC32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xC32_0 + (1:ℂ) * X_xC32_1 + (1:ℂ) * X_xC32_2 :=
      ⟨_, rfl⟩
  have G_xC32 := gxC32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xC32 X_xC32_0 X_xC32_1 X_xC32_2 hX_xC32
      G_xC32_0 G_xC32_1 G_xC32_2
  obtain ⟨X_ma21_0, hX_ma21_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_X1 * X_xCm10 := ⟨_, rfl⟩
  have G_ma21_0 := gma21u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma21_0 X_X1 X_xCm10 hX_ma21_0 G_X1
      G_xCm10
  obtain ⟨X_ma21_1, hX_ma21_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Y1 * X_xCm12 := ⟨_, rfl⟩
  have G_ma21_1 := gma21u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma21_1 X_Y1 X_xCm12 hX_ma21_1
      G_Y1 G_xCm12
  obtain ⟨X_ma21_2, hX_ma21_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * X_xC11 := ⟨_, rfl⟩
  have G_ma21_2 := gma21u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma21_2 X_xC11 hX_ma21_2 G_xC11
  obtain ⟨X_ma21_3, hX_ma21_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * X_xC30 := ⟨_, rfl⟩
  have G_ma21_3 := gma21u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma21_3 X_X1 X_xC30 hX_ma21_3 G_X1
      G_xC30
  obtain ⟨X_ma21_4, hX_ma21_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * X_xC32 := ⟨_, rfl⟩
  have G_ma21_4 := gma21u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma21_4 X_Y1 X_xC32 hX_ma21_4
      G_Y1 G_xC32
  obtain ⟨X_ma21_5, hX_ma21_5⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Xc * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_ma21_5 := gma21u5 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma21_5 X_Xc (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_ma21_5 G_Xc L_r0
  obtain ⟨X_ma21_6, hX_ma21_6⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Yc * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_ma21_6 := gma21u6 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_ma21_6 X_Yc (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_ma21_6 G_Yc L_r2
  obtain ⟨X_ma21, hX_ma21⟩ : ∃ x : ℂ, x = (1:ℂ) * X_ma21_0 + (1:ℂ) * X_ma21_1 + (1:ℂ) * X_ma21_2 +
      (1:ℂ) * X_ma21_3 + (1:ℂ) * X_ma21_4 + (1:ℂ) * X_ma21_5 + (1:ℂ) * X_ma21_6 := ⟨_, rfl⟩
  have G_ma21 := gma21 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma21 X_ma21_0 X_ma21_1 X_ma21_2 X_ma21_3
      X_ma21_4 X_ma21_5 X_ma21_6 hX_ma21 G_ma21_0 G_ma21_1 G_ma21_2 G_ma21_3 G_ma21_4 G_ma21_5
      G_ma21_6
  obtain ⟨X_ma22_0, hX_ma22_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Z1 * X_xCm10 := ⟨_, rfl⟩
  have G_ma22_0 := gma22u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma22_0 X_Z1 X_xCm10 hX_ma22_0 G_Z1
      G_xCm10
  obtain ⟨X_ma22_1, hX_ma22_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * X_xC30 := ⟨_, rfl⟩
  have G_ma22_1 := gma22u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma22_1 X_Z1 X_xC30 hX_ma22_1 G_Z1
      G_xC30
  obtain ⟨X_ma22_2, hX_ma22_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Zc * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_ma22_2 := gma22u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma22_2 X_Zc (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_ma22_2 G_Zc L_r0
  obtain ⟨X_ma22, hX_ma22⟩ : ∃ x : ℂ, x = (1:ℂ) * X_ma22_0 + (1:ℂ) * X_ma22_1 + (1:ℂ) * X_ma22_2 :=
      ⟨_, rfl⟩
  have G_ma22 := gma22 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma22 X_ma22_0 X_ma22_1 X_ma22_2 hX_ma22
      G_ma22_0 G_ma22_1 G_ma22_2
  obtain ⟨X_a2_0, hX_a2_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_ma21 := ⟨_, rfl⟩
  have G_a2_0 := ga2u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_a2_0 (hopfLeft w (-s - e) c e ν 1) X_ma21
      hX_a2_0 L_u1 G_ma21
  obtain ⟨X_a2_1, hX_a2_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_ma22 := ⟨_, rfl⟩
  have G_a2_1 := ga2u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_a2_1 (hopfLeft w (-s - e) c e ν 2)
      X_ma22 hX_a2_1 L_u2 G_ma22
  obtain ⟨X_a2, hX_a2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_a2_0 + (1:ℂ) * X_a2_1 := ⟨_, rfl⟩
  have G_a2 := ga2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_a2 X_a2_0 X_a2_1 hX_a2 G_a2_0 G_a2_1
  obtain ⟨X_D1qn_0, hX_D1qn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_ma21 :=
      ⟨_, rfl⟩
  have G_D1qn_0 := gD1qnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1qn_0 (hopfLeft w (-s - e) c e ν 1)
      X_ma21 hX_D1qn_0 L_u1 G_ma21
  obtain ⟨X_D1qn_1, hX_D1qn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_ma22 :=
      ⟨_, rfl⟩
  have G_D1qn_1 := gD1qnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1qn_1 (hopfLeft w (-s - e) c e ν 2)
      X_ma22 hX_D1qn_1 L_u2 G_ma22
  obtain ⟨X_D1qn_2, hX_D1qn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_C1q := ⟨_, rfl⟩
  have G_D1qn_2 := gD1qnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D1qn_2 X_a1 X_C1q hX_D1qn_2 G_a1
      G_C1q
  obtain ⟨X_D1qn_3, hX_D1qn_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_Cm1p := ⟨_, rfl⟩
  have G_D1qn_3 := gD1qnu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D1qn_3 X_b1 X_Cm1p hX_D1qn_3 G_b1
      G_Cm1p
  obtain ⟨X_D1qn, hX_D1qn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1qn_0 + (1:ℂ) * X_D1qn_1 + (1:ℂ) * X_D1qn_2 +
      (1:ℂ) * X_D1qn_3 := ⟨_, rfl⟩
  have G_D1qn := gD1qn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1qn X_D1qn_0 X_D1qn_1 X_D1qn_2 X_D1qn_3
      hX_D1qn G_D1qn_0 G_D1qn_1 G_D1qn_2 G_D1qn_3
  obtain ⟨X_D1q, hX_D1q⟩ : ∃ x : ℂ, x = X_D1qn / (I * (((2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_D1q := gD1q w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D1q X_D1qn hX_D1q G_D1qn
  obtain ⟨X_D1yn_0, hX_D1yn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) : ℂ))
      * X_ma21 := ⟨_, rfl⟩
  have G_D1yn_0 := gD1ynu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1yn_0 (((hopfFieldLeft w (-s - e) c e
      ν 1 : ℝ) : ℂ)) X_ma21 hX_D1yn_0 L_l1 G_ma21
  obtain ⟨X_D1yn_1, hX_D1yn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) : ℂ))
      * X_ma22 := ⟨_, rfl⟩
  have G_D1yn_1 := gD1ynu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1yn_1 (((hopfFieldLeft w (-s - e) c e
      ν 2 : ℝ) : ℂ)) X_ma22 hX_D1yn_1 L_l2 G_ma22
  obtain ⟨X_D1yn_2, hX_D1yn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_C1y := ⟨_, rfl⟩
  have G_D1yn_2 := gD1ynu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1yn_2 X_a1 X_C1y hX_D1yn_2 G_a1 G_C1y
  obtain ⟨X_D1yn_3, hX_D1yn_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_Cm1y := ⟨_, rfl⟩
  have G_D1yn_3 := gD1ynu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D1yn_3 X_b1 X_Cm1y hX_D1yn_3 G_b1
      G_Cm1y
  obtain ⟨X_D1yn, hX_D1yn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1yn_0 + (1:ℂ) * X_D1yn_1 + (1:ℂ) * X_D1yn_2 +
      (1:ℂ) * X_D1yn_3 := ⟨_, rfl⟩
  have G_D1yn := gD1yn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D1yn X_D1yn_0 X_D1yn_1 X_D1yn_2 X_D1yn_3
      hX_D1yn G_D1yn_0 G_D1yn_1 G_D1yn_2 G_D1yn_3
  obtain ⟨X_D1y, hX_D1y⟩ : ∃ x : ℂ, x = X_D1yn / (I * (((1:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_, rfl⟩
  have G_D1y := gD1y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D1y X_D1yn hX_D1y G_D1yn
  obtain ⟨X_mb21_0, hX_mb21_0⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * X_xCm11 := ⟨_, rfl⟩
  have G_mb21_0 := gmb21u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb21_0 X_xCm11 hX_mb21_0 G_xCm11
  obtain ⟨X_mb21_1, hX_mb21_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * X_xC10 := ⟨_, rfl⟩
  have G_mb21_1 := gmb21u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb21_1 X_X1 X_xC10 hX_mb21_1 G_X1
      G_xC10
  obtain ⟨X_mb21_2, hX_mb21_2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * X_xC12 := ⟨_, rfl⟩
  have G_mb21_2 := gmb21u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb21_2 X_Y1 X_xC12 hX_mb21_2 G_Y1
      G_xC12
  obtain ⟨X_mb21_3, hX_mb21_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Xf * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mb21_3 := gmb21u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb21_3 X_Xf (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mb21_3 G_Xf L_r0
  obtain ⟨X_mb21_4, hX_mb21_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Yf * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_mb21_4 := gmb21u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb21_4 X_Yf (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_mb21_4 G_Yf L_r2
  obtain ⟨X_mb21, hX_mb21⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mb21_0 + (1:ℂ) * X_mb21_1 + (1:ℂ) * X_mb21_2 +
      (1:ℂ) * X_mb21_3 + (1:ℂ) * X_mb21_4 := ⟨_, rfl⟩
  have G_mb21 := gmb21 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb21 X_mb21_0 X_mb21_1 X_mb21_2 X_mb21_3
      X_mb21_4 hX_mb21 G_mb21_0 G_mb21_1 G_mb21_2 G_mb21_3 G_mb21_4
  obtain ⟨X_mb22_0, hX_mb22_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * X_xC10 := ⟨_, rfl⟩
  have G_mb22_0 := gmb22u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb22_0 X_Z1 X_xC10 hX_mb22_0 G_Z1
      G_xC10
  obtain ⟨X_mb22_1, hX_mb22_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Zf * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mb22_1 := gmb22u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb22_1 X_Zf (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mb22_1 G_Zf L_r0
  obtain ⟨X_mb22, hX_mb22⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mb22_0 + (1:ℂ) * X_mb22_1 := ⟨_, rfl⟩
  have G_mb22 := gmb22 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb22 X_mb22_0 X_mb22_1 hX_mb22 G_mb22_0
      G_mb22_1
  obtain ⟨X_b2_0, hX_b2_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_mb21 := ⟨_,
      rfl⟩
  have G_b2_0 := gb2u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b2_0 (hopfLeft w (-s - e) c e ν 1) X_mb21
      hX_b2_0 L_u1 G_mb21
  obtain ⟨X_b2_1, hX_b2_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_mb22 := ⟨_,
      rfl⟩
  have G_b2_1 := gb2u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_b2_1 (hopfLeft w (-s - e) c e ν 2)
      X_mb22 hX_b2_1 L_u2 G_mb22
  obtain ⟨X_b2, hX_b2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_b2_0 + (1:ℂ) * X_b2_1 := ⟨_, rfl⟩
  have G_b2 := gb2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b2 X_b2_0 X_b2_1 hX_b2 G_b2_0 G_b2_1
  obtain ⟨X_Dm1pn_0, hX_Dm1pn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_mb21 :=
      ⟨_, rfl⟩
  have G_Dm1pn_0 := gDm1pnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1pn_0 (hopfLeft w (-s - e) c e ν 1)
      X_mb21 hX_Dm1pn_0 L_u1 G_mb21
  obtain ⟨X_Dm1pn_1, hX_Dm1pn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_mb22 :=
      ⟨_, rfl⟩
  have G_Dm1pn_1 := gDm1pnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1pn_1 (hopfLeft w (-s - e) c e
      ν 2) X_mb22 hX_Dm1pn_1 L_u2 G_mb22
  obtain ⟨X_Dm1pn_2, hX_Dm1pn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_Cm1p := ⟨_, rfl⟩
  have G_Dm1pn_2 := gDm1pnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1pn_2 X_a1 X_Cm1p hX_Dm1pn_2 G_a1
      G_Cm1p
  obtain ⟨X_Dm1pn_3, hX_Dm1pn_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_C1q := ⟨_, rfl⟩
  have G_Dm1pn_3 := gDm1pnu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1pn_3 X_b1 X_C1q hX_Dm1pn_3
      G_b1 G_C1q
  obtain ⟨X_Dm1pn, hX_Dm1pn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1pn_0 + (1:ℂ) * X_Dm1pn_1 + (1:ℂ) *
      X_Dm1pn_2 + (1:ℂ) * X_Dm1pn_3 := ⟨_, rfl⟩
  have G_Dm1pn := gDm1pn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1pn X_Dm1pn_0 X_Dm1pn_1 X_Dm1pn_2
      X_Dm1pn_3 hX_Dm1pn G_Dm1pn_0 G_Dm1pn_1 G_Dm1pn_2 G_Dm1pn_3
  obtain ⟨X_Dm1p, hX_Dm1p⟩ : ∃ x : ℂ, x = X_Dm1pn / (I * (((-2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Dm1p := gDm1p w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1p X_Dm1pn hX_Dm1p G_Dm1pn
  obtain ⟨X_Dm1yn_0, hX_Dm1yn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) :
      ℂ)) * X_mb21 := ⟨_, rfl⟩
  have G_Dm1yn_0 := gDm1ynu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1yn_0 (((hopfFieldLeft w (-s - e) c
      e ν 1 : ℝ) : ℂ)) X_mb21 hX_Dm1yn_0 L_l1 G_mb21
  obtain ⟨X_Dm1yn_1, hX_Dm1yn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) :
      ℂ)) * X_mb22 := ⟨_, rfl⟩
  have G_Dm1yn_1 := gDm1ynu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1yn_1 (((hopfFieldLeft w (-s - e) c
      e ν 2 : ℝ) : ℂ)) X_mb22 hX_Dm1yn_1 L_l2 G_mb22
  obtain ⟨X_Dm1yn_2, hX_Dm1yn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_Cm1y := ⟨_, rfl⟩
  have G_Dm1yn_2 := gDm1ynu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1yn_2 X_a1 X_Cm1y hX_Dm1yn_2
      G_a1 G_Cm1y
  obtain ⟨X_Dm1yn_3, hX_Dm1yn_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_C1y := ⟨_, rfl⟩
  have G_Dm1yn_3 := gDm1ynu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1yn_3 X_b1 X_C1y hX_Dm1yn_3
      G_b1 G_C1y
  obtain ⟨X_Dm1yn, hX_Dm1yn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1yn_0 + (1:ℂ) * X_Dm1yn_1 + (1:ℂ) *
      X_Dm1yn_2 + (1:ℂ) * X_Dm1yn_3 := ⟨_, rfl⟩
  have G_Dm1yn := gDm1yn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm1yn X_Dm1yn_0 X_Dm1yn_1 X_Dm1yn_2
      X_Dm1yn_3 hX_Dm1yn G_Dm1yn_0 G_Dm1yn_1 G_Dm1yn_2 G_Dm1yn_3
  obtain ⟨X_Dm1y, hX_Dm1y⟩ : ∃ x : ℂ, x = X_Dm1yn / (I * (((-1:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_,
      rfl⟩
  have G_Dm1y := gDm1y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm1y X_Dm1yn hX_Dm1y G_Dm1yn
  obtain ⟨X_md31_0, hX_md31_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_X1 * X_xC10 := ⟨_, rfl⟩
  have G_md31_0 := gmd31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md31_0 X_X1 X_xC10 hX_md31_0 G_X1
      G_xC10
  obtain ⟨X_md31_1, hX_md31_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Y1 * X_xC12 := ⟨_, rfl⟩
  have G_md31_1 := gmd31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_md31_1 X_Y1 X_xC12 hX_md31_1 G_Y1
      G_xC12
  obtain ⟨X_md31_2, hX_md31_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * X_xC31 := ⟨_, rfl⟩
  have G_md31_2 := gmd31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md31_2 X_xC31 hX_md31_2 G_xC31
  obtain ⟨X_md31_3, hX_md31_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Xf * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_md31_3 := gmd31u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md31_3 X_Xf (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_md31_3 G_Xf L_r0
  obtain ⟨X_md31_4, hX_md31_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Yf * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_md31_4 := gmd31u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_md31_4 X_Yf (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_md31_4 G_Yf L_r2
  obtain ⟨X_md31, hX_md31⟩ : ∃ x : ℂ, x = (1:ℂ) * X_md31_0 + (1:ℂ) * X_md31_1 + (1:ℂ) * X_md31_2 +
      (1:ℂ) * X_md31_3 + (1:ℂ) * X_md31_4 := ⟨_, rfl⟩
  have G_md31 := gmd31 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md31 X_md31_0 X_md31_1 X_md31_2 X_md31_3
      X_md31_4 hX_md31 G_md31_0 G_md31_1 G_md31_2 G_md31_3 G_md31_4
  obtain ⟨X_md32_0, hX_md32_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Z1 * X_xC10 := ⟨_, rfl⟩
  have G_md32_0 := gmd32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md32_0 X_Z1 X_xC10 hX_md32_0 G_Z1
      G_xC10
  obtain ⟨X_md32_1, hX_md32_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Zf * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_md32_1 := gmd32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md32_1 X_Zf (hopfRight w (-(e + s) * (e
      ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_md32_1 G_Zf L_r0
  obtain ⟨X_md32, hX_md32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_md32_0 + (1:ℂ) * X_md32_1 := ⟨_, rfl⟩
  have G_md32 := gmd32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_md32 X_md32_0 X_md32_1 hX_md32 G_md32_0
      G_md32_1
  obtain ⟨X_D3pn_0, hX_D3pn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_md31 := ⟨_,
      rfl⟩
  have G_D3pn_0 := gD3pnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3pn_0 (hopfLeft w (-s - e) c e ν 1)
      X_md31 hX_D3pn_0 L_u1 G_md31
  obtain ⟨X_D3pn_1, hX_D3pn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_md32 := ⟨_,
      rfl⟩
  have G_D3pn_1 := gD3pnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3pn_1 (hopfLeft w (-s - e) c e ν
      2) X_md32 hX_D3pn_1 L_u2 G_md32
  obtain ⟨X_D3pn_2, hX_D3pn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_C3p := ⟨_, rfl⟩
  have G_D3pn_2 := gD3pnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3pn_2 X_a1 X_C3p hX_D3pn_2 G_a1 G_C3p
  obtain ⟨X_D3pn, hX_D3pn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3pn_0 + (1:ℂ) * X_D3pn_1 + (1:ℂ) * X_D3pn_2 :=
      ⟨_, rfl⟩
  have G_D3pn := gD3pn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3pn X_D3pn_0 X_D3pn_1 X_D3pn_2 hX_D3pn
      G_D3pn_0 G_D3pn_1 G_D3pn_2
  obtain ⟨X_D3p, hX_D3p⟩ : ∃ x : ℂ, x = X_D3pn / (I * (((2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_D3p := gD3p w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3p X_D3pn hX_D3p G_D3pn
  obtain ⟨X_D3qn_0, hX_D3qn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_md31 :=
      ⟨_, rfl⟩
  have G_D3qn_0 := gD3qnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3qn_0 (hopfLeft w (-s - e) c e ν
      1) X_md31 hX_D3qn_0 L_u1 G_md31
  obtain ⟨X_D3qn_1, hX_D3qn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_md32 :=
      ⟨_, rfl⟩
  have G_D3qn_1 := gD3qnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3qn_1 (hopfLeft w (-s - e) c e ν
      2) X_md32 hX_D3qn_1 L_u2 G_md32
  obtain ⟨X_D3qn_2, hX_D3qn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_C3q := ⟨_, rfl⟩
  have G_D3qn_2 := gD3qnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3qn_2 X_a1 X_C3q hX_D3qn_2 G_a1
      G_C3q
  obtain ⟨X_D3qn, hX_D3qn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3qn_0 + (1:ℂ) * X_D3qn_1 + (1:ℂ) * X_D3qn_2 :=
      ⟨_, rfl⟩
  have G_D3qn := gD3qn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3qn X_D3qn_0 X_D3qn_1 X_D3qn_2 hX_D3qn
      G_D3qn_0 G_D3qn_1 G_D3qn_2
  obtain ⟨X_D3q, hX_D3q⟩ : ∃ x : ℂ, x = X_D3qn / (I * (((4:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_D3q := gD3q w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3q X_D3qn hX_D3q G_D3qn
  obtain ⟨X_D3yn_0, hX_D3yn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) : ℂ))
      * X_md31 := ⟨_, rfl⟩
  have G_D3yn_0 := gD3ynu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3yn_0 (((hopfFieldLeft w (-s - e) c e
      ν 1 : ℝ) : ℂ)) X_md31 hX_D3yn_0 L_l1 G_md31
  obtain ⟨X_D3yn_1, hX_D3yn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) : ℂ))
      * X_md32 := ⟨_, rfl⟩
  have G_D3yn_1 := gD3ynu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3yn_1 (((hopfFieldLeft w (-s - e) c e
      ν 2 : ℝ) : ℂ)) X_md32 hX_D3yn_1 L_l2 G_md32
  obtain ⟨X_D3yn_2, hX_D3yn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_a1 * X_C3y := ⟨_, rfl⟩
  have G_D3yn_2 := gD3ynu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3yn_2 X_a1 X_C3y hX_D3yn_2 G_a1 G_C3y
  obtain ⟨X_D3yn, hX_D3yn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3yn_0 + (1:ℂ) * X_D3yn_1 + (1:ℂ) * X_D3yn_2 :=
      ⟨_, rfl⟩
  have G_D3yn := gD3yn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_D3yn X_D3yn_0 X_D3yn_1 X_D3yn_2 hX_D3yn
      G_D3yn_0 G_D3yn_1 G_D3yn_2
  obtain ⟨X_D3y, hX_D3y⟩ : ∃ x : ℂ, x = X_D3yn / (I * (((3:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_, rfl⟩
  have G_D3y := gD3y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_D3y X_D3yn hX_D3y G_D3yn
  obtain ⟨X_mdm31_0, hX_mdm31_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * X_xCm10 := ⟨_, rfl⟩
  have G_mdm31_0 := gmdm31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm31_0 X_X1 X_xCm10 hX_mdm31_0 G_X1
      G_xCm10
  obtain ⟨X_mdm31_1, hX_mdm31_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * X_xCm12 := ⟨_, rfl⟩
  have G_mdm31_1 := gmdm31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mdm31_1 X_Y1 X_xCm12 hX_mdm31_1
      G_Y1 G_xCm12
  obtain ⟨X_mdm31_2, hX_mdm31_2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Xs * (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mdm31_2 := gmdm31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm31_2 X_Xs (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mdm31_2 G_Xs L_r0
  obtain ⟨X_mdm31_3, hX_mdm31_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Ys * (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_mdm31_3 := gmdm31u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mdm31_3 X_Ys (hopfRight w (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_mdm31_3 G_Ys L_r2
  obtain ⟨X_mdm31, hX_mdm31⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mdm31_0 + (1:ℂ) * X_mdm31_1 + (1:ℂ) *
      X_mdm31_2 + (1:ℂ) * X_mdm31_3 := ⟨_, rfl⟩
  have G_mdm31 := gmdm31 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm31 X_mdm31_0 X_mdm31_1 X_mdm31_2
      X_mdm31_3 hX_mdm31 G_mdm31_0 G_mdm31_1 G_mdm31_2 G_mdm31_3
  obtain ⟨X_mdm32_0, hX_mdm32_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * X_xCm10 := ⟨_, rfl⟩
  have G_mdm32_0 := gmdm32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm32_0 X_Z1 X_xCm10 hX_mdm32_0 G_Z1
      G_xCm10
  obtain ⟨X_mdm32_1, hX_mdm32_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Zs * (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mdm32_1 := gmdm32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm32_1 X_Zs (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mdm32_1 G_Zs L_r0
  obtain ⟨X_mdm32, hX_mdm32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mdm32_0 + (1:ℂ) * X_mdm32_1 := ⟨_, rfl⟩
  have G_mdm32 := gmdm32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mdm32 X_mdm32_0 X_mdm32_1 hX_mdm32
      G_mdm32_0 G_mdm32_1
  obtain ⟨X_Dm3pn_0, hX_Dm3pn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_mdm31 :=
      ⟨_, rfl⟩
  have G_Dm3pn_0 := gDm3pnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3pn_0 (hopfLeft w (-s - e) c e
      ν 1) X_mdm31 hX_Dm3pn_0 L_u1 G_mdm31
  obtain ⟨X_Dm3pn_1, hX_Dm3pn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_mdm32 :=
      ⟨_, rfl⟩
  have G_Dm3pn_1 := gDm3pnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3pn_1 (hopfLeft w (-s - e) c e
      ν 2) X_mdm32 hX_Dm3pn_1 L_u2 G_mdm32
  obtain ⟨X_Dm3pn_2, hX_Dm3pn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_C3q := ⟨_, rfl⟩
  have G_Dm3pn_2 := gDm3pnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3pn_2 X_b1 X_C3q hX_Dm3pn_2
      G_b1 G_C3q
  obtain ⟨X_Dm3pn, hX_Dm3pn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3pn_0 + (1:ℂ) * X_Dm3pn_1 + (1:ℂ) *
      X_Dm3pn_2 := ⟨_, rfl⟩
  have G_Dm3pn := gDm3pn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3pn X_Dm3pn_0 X_Dm3pn_1 X_Dm3pn_2
      hX_Dm3pn G_Dm3pn_0 G_Dm3pn_1 G_Dm3pn_2
  obtain ⟨X_Dm3p, hX_Dm3p⟩ : ∃ x : ℂ, x = X_Dm3pn / (I * (((-4:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Dm3p := gDm3p w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3p X_Dm3pn hX_Dm3p G_Dm3pn
  obtain ⟨X_Dm3qn_0, hX_Dm3qn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_mdm31
      := ⟨_, rfl⟩
  have G_Dm3qn_0 := gDm3qnu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3qn_0 (hopfLeft w (-s - e) c e ν 1)
      X_mdm31 hX_Dm3qn_0 L_u1 G_mdm31
  obtain ⟨X_Dm3qn_1, hX_Dm3qn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_mdm32
      := ⟨_, rfl⟩
  have G_Dm3qn_1 := gDm3qnu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3qn_1 (hopfLeft w (-s - e) c e ν 2)
      X_mdm32 hX_Dm3qn_1 L_u2 G_mdm32
  obtain ⟨X_Dm3qn_2, hX_Dm3qn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_C3p := ⟨_, rfl⟩
  have G_Dm3qn_2 := gDm3qnu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3qn_2 X_b1 X_C3p hX_Dm3qn_2 G_b1
      G_C3p
  obtain ⟨X_Dm3qn, hX_Dm3qn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3qn_0 + (1:ℂ) * X_Dm3qn_1 + (1:ℂ) *
      X_Dm3qn_2 := ⟨_, rfl⟩
  have G_Dm3qn := gDm3qn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3qn X_Dm3qn_0 X_Dm3qn_1 X_Dm3qn_2
      hX_Dm3qn G_Dm3qn_0 G_Dm3qn_1 G_Dm3qn_2
  obtain ⟨X_Dm3q, hX_Dm3q⟩ : ∃ x : ℂ, x = X_Dm3qn / (I * (((-2:ℝ) * ν : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_Dm3q := gDm3q w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3q X_Dm3qn hX_Dm3q G_Dm3qn
  obtain ⟨X_Dm3yn_0, hX_Dm3yn_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 1 : ℝ) :
      ℂ)) * X_mdm31 := ⟨_, rfl⟩
  have G_Dm3yn_0 := gDm3ynu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3yn_0 (((hopfFieldLeft w (-s - e) c
      e ν 1 : ℝ) : ℂ)) X_mdm31 hX_Dm3yn_0 L_l1 G_mdm31
  obtain ⟨X_Dm3yn_1, hX_Dm3yn_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (((hopfFieldLeft w (-s - e) c e ν 2 : ℝ) :
      ℂ)) * X_mdm32 := ⟨_, rfl⟩
  have G_Dm3yn_1 := gDm3ynu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3yn_1 (((hopfFieldLeft w (-s - e) c
      e ν 2 : ℝ) : ℂ)) X_mdm32 hX_Dm3yn_1 L_l2 G_mdm32
  obtain ⟨X_Dm3yn_2, hX_Dm3yn_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_b1 * star X_C3y := ⟨_, rfl⟩
  have G_Dm3yn_2 := gDm3ynu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3yn_2 X_b1 X_C3y hX_Dm3yn_2
      G_b1 G_C3y
  obtain ⟨X_Dm3yn, hX_Dm3yn⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3yn_0 + (1:ℂ) * X_Dm3yn_1 + (1:ℂ) *
      X_Dm3yn_2 := ⟨_, rfl⟩
  have G_Dm3yn := gDm3yn w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_Dm3yn X_Dm3yn_0 X_Dm3yn_1 X_Dm3yn_2
      hX_Dm3yn G_Dm3yn_0 G_Dm3yn_1 G_Dm3yn_2
  obtain ⟨X_Dm3y, hX_Dm3y⟩ : ∃ x : ℂ, x = X_Dm3yn / (I * (((-3:ℝ) * ν : ℝ) : ℂ) + (s : ℂ)) := ⟨_,
      rfl⟩
  have G_Dm3y := gDm3y w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_Dm3y X_Dm3yn hX_Dm3y G_Dm3yn
  obtain ⟨X_xD10_0, hX_xD10_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xD10_0 := gxD10u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD10_0 X_D1q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xD10_0 G_D1q L_r0
  obtain ⟨X_xD10_1, hX_xD10_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD10_1 := gxD10u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xD10_1 X_D1y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xD10_1 G_D1y L_p0
  obtain ⟨X_xD10, hX_xD10⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xD10_0 + (1:ℂ) * X_xD10_1 := ⟨_, rfl⟩
  have G_xD10 := gxD10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xD10 X_xD10_0 X_xD10_1 hX_xD10 G_xD10_0
      G_xD10_1
  obtain ⟨X_xD11_0, hX_xD11_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xD11_0 := gxD11u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD11_0 X_D1q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xD11_0 G_D1q L_r1
  obtain ⟨X_xD11_1, hX_xD11_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD11_1 := gxD11u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hs0 hes0 X_xD11_1 X_D1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xD11_1 G_D1y L_p1
  obtain ⟨X_xD11, hX_xD11⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xD11_0 + (1:ℂ) * X_xD11_1 := ⟨_, rfl⟩
  have G_xD11 := gxD11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xD11 X_xD11_0 X_xD11_1 hX_xD11 G_xD11_0
      G_xD11_1
  obtain ⟨X_xD12_0, hX_xD12_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xD12_0 := gxD12u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD12_0 X_D1q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xD12_0 G_D1q L_r2
  obtain ⟨X_xD12_1, hX_xD12_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D1y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD12_1 := gxD12u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xD12_1 X_D1y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xD12_1 G_D1y L_p2
  obtain ⟨X_xD12, hX_xD12⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xD12_0 + (1:ℂ) * X_xD12_1 := ⟨_, rfl⟩
  have G_xD12 := gxD12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xD12 X_xD12_0 X_xD12_1 hX_xD12 G_xD12_0
      G_xD12_1
  obtain ⟨X_xDm10_0, hX_xDm10_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xDm10_0 := gxDm10u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm10_0 X_Dm1p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xDm10_0 G_Dm1p L_r0
  obtain ⟨X_xDm10_1, hX_xDm10_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm10_1 := gxDm10u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm10_1 X_Dm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xDm10_1 G_Dm1y L_p0
  obtain ⟨X_xDm10, hX_xDm10⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xDm10_0 + (1:ℂ) * X_xDm10_1 := ⟨_, rfl⟩
  have G_xDm10 := gxDm10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm10 X_xDm10_0 X_xDm10_1 hX_xDm10
      G_xDm10_0 G_xDm10_1
  obtain ⟨X_xDm11_0, hX_xDm11_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xDm11_0 := gxDm11u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm11_0 X_Dm1p (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xDm11_0 G_Dm1p L_r1
  obtain ⟨X_xDm11_1, hX_xDm11_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm11_1 := gxDm11u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm11_1 X_Dm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xDm11_1 G_Dm1y L_p1
  obtain ⟨X_xDm11, hX_xDm11⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xDm11_0 + (1:ℂ) * X_xDm11_1 := ⟨_, rfl⟩
  have G_xDm11 := gxDm11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm11 X_xDm11_0 X_xDm11_1 hX_xDm11
      G_xDm11_0 G_xDm11_1
  obtain ⟨X_xDm12_0, hX_xDm12_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xDm12_0 := gxDm12u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm12_0 X_Dm1p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xDm12_0 G_Dm1p L_r2
  obtain ⟨X_xDm12_1, hX_xDm12_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm1y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm12_1 := gxDm12u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm12_1 X_Dm1y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xDm12_1 G_Dm1y L_p2
  obtain ⟨X_xDm12, hX_xDm12⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xDm12_0 + (1:ℂ) * X_xDm12_1 := ⟨_, rfl⟩
  have G_xDm12 := gxDm12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm12 X_xDm12_0 X_xDm12_1 hX_xDm12
      G_xDm12_0 G_xDm12_1
  obtain ⟨X_xD30_0, hX_xD30_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xD30_0 := gxD30u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xD30_0 X_D3p (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xD30_0 G_D3p L_r0
  obtain ⟨X_xD30_1, hX_xD30_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xD30_1 := gxD30u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD30_1 X_D3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xD30_1 G_D3q L_r0
  obtain ⟨X_xD30_2, hX_xD30_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD30_2 := gxD30u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xD30_2 X_D3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xD30_2 G_D3y L_p0
  obtain ⟨X_xD30, hX_xD30⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xD30_0 + (1:ℂ) * X_xD30_1 + (1:ℂ) * X_xD30_2 :=
      ⟨_, rfl⟩
  have G_xD30 := gxD30 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD30 X_xD30_0 X_xD30_1 X_xD30_2 hX_xD30
      G_xD30_0 G_xD30_1 G_xD30_2
  obtain ⟨X_xD31_0, hX_xD31_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xD31_0 := gxD31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD31_0 X_D3p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xD31_0 G_D3p L_r1
  obtain ⟨X_xD31_1, hX_xD31_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xD31_1 := gxD31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD31_1 X_D3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xD31_1 G_D3q L_r1
  obtain ⟨X_xD31_2, hX_xD31_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD31_2 := gxD31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xD31_2 X_D3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xD31_2 G_D3y L_p1
  obtain ⟨X_xD32_0, hX_xD32_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3p * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xD32_0 := gxD32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xD32_0 X_D3p (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xD32_0 G_D3p L_r2
  obtain ⟨X_xD32_1, hX_xD32_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3q * star (hopfRight w (-(e + s) * (e ^ 2 +
      ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xD32_1 := gxD32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD32_1 X_D3q (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xD32_1 G_D3q L_r2
  obtain ⟨X_xD32_2, hX_xD32_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_D3y * (((hopfFieldRight w (-s - e) (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xD32_2 := gxD32u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xD32_2 X_D3y (((hopfFieldRight w
      (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xD32_2 G_D3y L_p2
  obtain ⟨X_xD32, hX_xD32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xD32_0 + (1:ℂ) * X_xD32_1 + (1:ℂ) * X_xD32_2 :=
      ⟨_, rfl⟩
  have G_xD32 := gxD32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xD32 X_xD32_0 X_xD32_1 X_xD32_2 hX_xD32
      G_xD32_0 G_xD32_1 G_xD32_2
  obtain ⟨X_xDm30_0, hX_xDm30_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xDm30_0 := gxDm30u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm30_0 X_Dm3p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xDm30_0 G_Dm3p L_r0
  obtain ⟨X_xDm30_1, hX_xDm30_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3q * star (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_xDm30_1 := gxDm30u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm30_1 X_Dm3q (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_xDm30_1 G_Dm3q L_r0
  obtain ⟨X_xDm30_2, hX_xDm30_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm30_2 := gxDm30u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm30_2 X_Dm3y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 0 : ℝ) : ℂ)) hX_xDm30_2 G_Dm3y L_p0
  obtain ⟨X_xDm30, hX_xDm30⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xDm30_0 + (1:ℂ) * X_xDm30_1 + (1:ℂ) *
      X_xDm30_2 := ⟨_, rfl⟩
  have G_xDm30 := gxDm30 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm30 X_xDm30_0 X_xDm30_1 X_xDm30_2
      hX_xDm30 G_xDm30_0 G_xDm30_1 G_xDm30_2
  obtain ⟨X_xDm31_0, hX_xDm31_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xDm31_0 := gxDm31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm31_0 X_Dm3p (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xDm31_0 G_Dm3p L_r1
  obtain ⟨X_xDm31_1, hX_xDm31_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3q * star (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 1) := ⟨_, rfl⟩
  have G_xDm31_1 := gxDm31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm31_1 X_Dm3q (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) hX_xDm31_1 G_Dm3q L_r1
  obtain ⟨X_xDm31_2, hX_xDm31_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm31_2 := gxDm31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm31_2 X_Dm3y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 1 : ℝ) : ℂ)) hX_xDm31_2 G_Dm3y L_p1
  obtain ⟨X_xDm32_0, hX_xDm32_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3p * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xDm32_0 := gxDm32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_xDm32_0 X_Dm3p (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xDm32_0 G_Dm3p L_r2
  obtain ⟨X_xDm32_1, hX_xDm32_1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3q * star (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_xDm32_1 := gxDm32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm32_1 X_Dm3q (hopfRight w (-(e
      + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_xDm32_1 G_Dm3q L_r2
  obtain ⟨X_xDm32_2, hX_xDm32_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Dm3y * (((hopfFieldRight w (-s - e) (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have G_xDm32_2 := gxDm32u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hes0 X_xDm32_2 X_Dm3y (((hopfFieldRight
      w (-s - e) (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e 2 : ℝ) : ℂ)) hX_xDm32_2 G_Dm3y L_p2
  obtain ⟨X_xDm32, hX_xDm32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_xDm32_0 + (1:ℂ) * X_xDm32_1 + (1:ℂ) *
      X_xDm32_2 := ⟨_, rfl⟩
  have G_xDm32 := gxDm32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_xDm32 X_xDm32_0 X_xDm32_1 X_xDm32_2
      hX_xDm32 G_xDm32_0 G_xDm32_1 G_xDm32_2
  obtain ⟨X_ma31_0, hX_ma31_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_X1 * X_xDm10 := ⟨_, rfl⟩
  have G_ma31_0 := gma31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma31_0 X_X1 X_xDm10 hX_ma31_0 G_X1
      G_xDm10
  obtain ⟨X_ma31_1, hX_ma31_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Y1 * X_xDm12 := ⟨_, rfl⟩
  have G_ma31_1 := gma31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma31_1 X_Y1 X_xDm12 hX_ma31_1
      G_Y1 G_xDm12
  obtain ⟨X_ma31_2, hX_ma31_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * X_xD11 := ⟨_, rfl⟩
  have G_ma31_2 := gma31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma31_2 X_xD11 hX_ma31_2 G_xD11
  obtain ⟨X_ma31_3, hX_ma31_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * X_xD30 := ⟨_, rfl⟩
  have G_ma31_3 := gma31u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma31_3 X_X1 X_xD30 hX_ma31_3 G_X1
      G_xD30
  obtain ⟨X_ma31_4, hX_ma31_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * X_xD32 := ⟨_, rfl⟩
  have G_ma31_4 := gma31u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma31_4 X_Y1 X_xD32 hX_ma31_4
      G_Y1 G_xD32
  obtain ⟨X_ma31_5, hX_ma31_5⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Xf * X_xCm10 := ⟨_, rfl⟩
  have G_ma31_5 := gma31u5 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma31_5 X_Xf X_xCm10 hX_ma31_5 G_Xf
      G_xCm10
  obtain ⟨X_ma31_6, hX_ma31_6⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Yf * X_xCm12 := ⟨_, rfl⟩
  have G_ma31_6 := gma31u6 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma31_6 X_Yf X_xCm12 hX_ma31_6
      G_Yf G_xCm12
  obtain ⟨X_ma31_7, hX_ma31_7⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Xc * X_xC10 := ⟨_, rfl⟩
  have G_ma31_7 := gma31u7 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma31_7 X_Xc X_xC10 hX_ma31_7 G_Xc
      G_xC10
  obtain ⟨X_ma31_8, hX_ma31_8⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Yc * X_xC12 := ⟨_, rfl⟩
  have G_ma31_8 := gma31u8 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_ma31_8 X_Yc X_xC12 hX_ma31_8 G_Yc
      G_xC12
  obtain ⟨X_ma31_9, hX_ma31_9⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Xf * X_xC30 := ⟨_, rfl⟩
  have G_ma31_9 := gma31u9 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma31_9 X_Xf X_xC30 hX_ma31_9 G_Xf
      G_xC30
  obtain ⟨X_ma31_10, hX_ma31_10⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Yf * X_xC32 := ⟨_, rfl⟩
  have G_ma31_10 := gma31u10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_ma31_10 X_Yf X_xC32
      hX_ma31_10 G_Yf G_xC32
  obtain ⟨X_ma31_11, hX_ma31_11⟩ : ∃ x : ℂ, x = (1:ℂ) * X_X3c * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_ma31_11 := gma31u11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma31_11 X_X3c (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_ma31_11 G_X3c L_r0
  obtain ⟨X_ma31_12, hX_ma31_12⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Y3c * (hopfRight w (-(e + s) * (e ^ 2 + ν
      ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_ma31_12 := gma31u12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_ma31_12 X_Y3c (hopfRight w (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_ma31_12 G_Y3c L_r2
  obtain ⟨X_ma31, hX_ma31⟩ : ∃ x : ℂ, x = (1:ℂ) * X_ma31_0 + (1:ℂ) * X_ma31_1 + (1:ℂ) * X_ma31_2 +
      (1:ℂ) * X_ma31_3 + (1:ℂ) * X_ma31_4 + (1:ℂ) * X_ma31_5 + (1:ℂ) * X_ma31_6 + (1:ℂ) * X_ma31_7 +
      (1:ℂ) * X_ma31_8 + (1:ℂ) * X_ma31_9 + (1:ℂ) * X_ma31_10 + (1:ℂ) * X_ma31_11 + (1:ℂ) *
      X_ma31_12 := ⟨_, rfl⟩
  have G_ma31 := gma31 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma31 X_ma31_0 X_ma31_1 X_ma31_2 X_ma31_3
      X_ma31_4 X_ma31_5 X_ma31_6 X_ma31_7 X_ma31_8 X_ma31_9 X_ma31_10 X_ma31_11 X_ma31_12 hX_ma31
      G_ma31_0 G_ma31_1 G_ma31_2 G_ma31_3 G_ma31_4 G_ma31_5 G_ma31_6 G_ma31_7 G_ma31_8 G_ma31_9
      G_ma31_10 G_ma31_11 G_ma31_12
  obtain ⟨X_ma32_0, hX_ma32_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Z1 * X_xDm10 := ⟨_, rfl⟩
  have G_ma32_0 := gma32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma32_0 X_Z1 X_xDm10 hX_ma32_0 G_Z1
      G_xDm10
  obtain ⟨X_ma32_1, hX_ma32_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * X_xD30 := ⟨_, rfl⟩
  have G_ma32_1 := gma32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma32_1 X_Z1 X_xD30 hX_ma32_1 G_Z1
      G_xD30
  obtain ⟨X_ma32_2, hX_ma32_2⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Zf * X_xCm10 := ⟨_, rfl⟩
  have G_ma32_2 := gma32u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma32_2 X_Zf X_xCm10 hX_ma32_2 G_Zf
      G_xCm10
  obtain ⟨X_ma32_3, hX_ma32_3⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Zc * X_xC10 := ⟨_, rfl⟩
  have G_ma32_3 := gma32u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma32_3 X_Zc X_xC10 hX_ma32_3 G_Zc
      G_xC10
  obtain ⟨X_ma32_4, hX_ma32_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Zf * X_xC30 := ⟨_, rfl⟩
  have G_ma32_4 := gma32u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_ma32_4 X_Zf X_xC30 hX_ma32_4 G_Zf
      G_xC30
  obtain ⟨X_ma32_5, hX_ma32_5⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Z3c * (hopfRight w (-(e + s) * (e ^ 2 + ν ^
      2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_ma32_5 := gma32u5 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma32_5 X_Z3c (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_ma32_5 G_Z3c L_r0
  obtain ⟨X_ma32, hX_ma32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_ma32_0 + (1:ℂ) * X_ma32_1 + (1:ℂ) * X_ma32_2 +
      (1:ℂ) * X_ma32_3 + (1:ℂ) * X_ma32_4 + (1:ℂ) * X_ma32_5 := ⟨_, rfl⟩
  have G_ma32 := gma32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_ma32 X_ma32_0 X_ma32_1 X_ma32_2 X_ma32_3
      X_ma32_4 X_ma32_5 hX_ma32 G_ma32_0 G_ma32_1 G_ma32_2 G_ma32_3 G_ma32_4 G_ma32_5
  obtain ⟨X_a3_0, hX_a3_0⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 1) * X_ma31 := ⟨_, rfl⟩
  have G_a3_0 := ga3u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_a3_0 (hopfLeft w (-s - e) c e ν 1) X_ma31
      hX_a3_0 L_u1 G_ma31
  obtain ⟨X_a3_1, hX_a3_1⟩ : ∃ x : ℂ, x = (1:ℂ) * (hopfLeft w (-s - e) c e ν 2) * X_ma32 := ⟨_, rfl⟩
  have G_a3_1 := ga3u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_a3_1 (hopfLeft w (-s - e) c e ν 2)
      X_ma32 hX_a3_1 L_u2 G_ma32
  obtain ⟨X_a3, hX_a3⟩ : ∃ x : ℂ, x = (1:ℂ) * X_a3_0 + (1:ℂ) * X_a3_1 := ⟨_, rfl⟩
  have G_a3 := ga3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_a3 X_a3_0 X_a3_1 hX_a3 G_a3_0 G_a3_1
  obtain ⟨X_mb31_0, hX_mb31_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_X1 * X_xDm30 := ⟨_, rfl⟩
  have G_mb31_0 := gmb31u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_mb31_0 X_X1 X_xDm30 hX_mb31_0 G_X1
      G_xDm30
  obtain ⟨X_mb31_1, hX_mb31_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Y1 * X_xDm32 := ⟨_, rfl⟩
  have G_mb31_1 := gmb31u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_mb31_1 X_Y1 X_xDm32 hX_mb31_1
      G_Y1 G_xDm32
  obtain ⟨X_mb31_2, hX_mb31_2⟩ : ∃ x : ℂ, x = (-1:ℂ) * (k : ℂ) * X_xDm11 := ⟨_, rfl⟩
  have G_mb31_2 := gmb31u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31_2 X_xDm11 hX_mb31_2 G_xDm11
  obtain ⟨X_mb31_3, hX_mb31_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X1 * X_xD10 := ⟨_, rfl⟩
  have G_mb31_3 := gmb31u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31_3 X_X1 X_xD10 hX_mb31_3 G_X1
      G_xD10
  obtain ⟨X_mb31_4, hX_mb31_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y1 * X_xD12 := ⟨_, rfl⟩
  have G_mb31_4 := gmb31u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb31_4 X_Y1 X_xD12 hX_mb31_4 G_Y1
      G_xD12
  obtain ⟨X_mb31_5, hX_mb31_5⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Xc * X_xCm10 := ⟨_, rfl⟩
  have G_mb31_5 := gmb31u5 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31_5 X_Xc X_xCm10 hX_mb31_5 G_Xc
      G_xCm10
  obtain ⟨X_mb31_6, hX_mb31_6⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Yc * X_xCm12 := ⟨_, rfl⟩
  have G_mb31_6 := gmb31u6 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb31_6 X_Yc X_xCm12 hX_mb31_6 G_Yc
      G_xCm12
  obtain ⟨X_mb31_7, hX_mb31_7⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Xf * X_xC10 := ⟨_, rfl⟩
  have G_mb31_7 := gmb31u7 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31_7 X_Xf X_xC10 hX_mb31_7 G_Xf
      G_xC10
  obtain ⟨X_mb31_8, hX_mb31_8⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Yf * X_xC12 := ⟨_, rfl⟩
  have G_mb31_8 := gmb31u8 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb31_8 X_Yf X_xC12 hX_mb31_8 G_Yf
      G_xC12
  obtain ⟨X_mb31_9, hX_mb31_9⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Xs * X_xC30 := ⟨_, rfl⟩
  have G_mb31_9 := gmb31u9 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_mb31_9 X_Xs X_xC30 hX_mb31_9 G_Xs
      G_xC30
  obtain ⟨X_mb31_10, hX_mb31_10⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Ys * X_xC32 := ⟨_, rfl⟩
  have G_mb31_10 := gmb31u10 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 hν0 X_mb31_10 X_Ys X_xC32
      hX_mb31_10 G_Ys G_xC32
  obtain ⟨X_mb31_11, hX_mb31_11⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_X3f * (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mb31_11 := gmb31u11 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31_11 X_X3f (hopfRight w (-(e + s)
      * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mb31_11 G_X3f L_r0
  obtain ⟨X_mb31_12, hX_mb31_12⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Y3f * (hopfRight w (-(e + s) * (e ^
      2 + ν ^ 2) / (w * c)) e ν 2) := ⟨_, rfl⟩
  have G_mb31_12 := gmb31u12 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hc0 X_mb31_12 X_Y3f (hopfRight w (-(e +
      s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) hX_mb31_12 G_Y3f L_r2
  obtain ⟨X_mb31, hX_mb31⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mb31_0 + (1:ℂ) * X_mb31_1 + (1:ℂ) * X_mb31_2 +
      (1:ℂ) * X_mb31_3 + (1:ℂ) * X_mb31_4 + (1:ℂ) * X_mb31_5 + (1:ℂ) * X_mb31_6 + (1:ℂ) * X_mb31_7 +
      (1:ℂ) * X_mb31_8 + (1:ℂ) * X_mb31_9 + (1:ℂ) * X_mb31_10 + (1:ℂ) * X_mb31_11 + (1:ℂ) *
      X_mb31_12 := ⟨_, rfl⟩
  have G_mb31 := gmb31 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb31 X_mb31_0 X_mb31_1 X_mb31_2 X_mb31_3
      X_mb31_4 X_mb31_5 X_mb31_6 X_mb31_7 X_mb31_8 X_mb31_9 X_mb31_10 X_mb31_11 X_mb31_12 hX_mb31
      G_mb31_0 G_mb31_1 G_mb31_2 G_mb31_3 G_mb31_4 G_mb31_5 G_mb31_6 G_mb31_7 G_mb31_8 G_mb31_9
      G_mb31_10 G_mb31_11 G_mb31_12
  obtain ⟨X_mb32_0, hX_mb32_0⟩ : ∃ x : ℂ, x = (1/2:ℂ) * X_Z1 * X_xDm30 := ⟨_, rfl⟩
  have G_mb32_0 := gmb32u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_mb32_0 X_Z1 X_xDm30 hX_mb32_0 G_Z1
      G_xDm30
  obtain ⟨X_mb32_1, hX_mb32_1⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z1 * X_xD10 := ⟨_, rfl⟩
  have G_mb32_1 := gmb32u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb32_1 X_Z1 X_xD10 hX_mb32_1 G_Z1
      G_xD10
  obtain ⟨X_mb32_2, hX_mb32_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_Zc * X_xCm10 := ⟨_, rfl⟩
  have G_mb32_2 := gmb32u2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb32_2 X_Zc X_xCm10 hX_mb32_2 G_Zc
      G_xCm10
  obtain ⟨X_mb32_3, hX_mb32_3⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Zf * X_xC10 := ⟨_, rfl⟩
  have G_mb32_3 := gmb32u3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb32_3 X_Zf X_xC10 hX_mb32_3 G_Zf
      G_xC10
  obtain ⟨X_mb32_4, hX_mb32_4⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Zs * X_xC30 := ⟨_, rfl⟩
  have G_mb32_4 := gmb32u4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_mb32_4 X_Zs X_xC30 hX_mb32_4 G_Zs
      G_xC30
  obtain ⟨X_mb32_5, hX_mb32_5⟩ : ∃ x : ℂ, x = (1/2:ℂ) * star X_Z3f * (hopfRight w (-(e + s) * (e ^ 2
      + ν ^ 2) / (w * c)) e ν 0) := ⟨_, rfl⟩
  have G_mb32_5 := gmb32u5 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb32_5 X_Z3f (hopfRight w (-(e + s) *
      (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) hX_mb32_5 G_Z3f L_r0
  obtain ⟨X_mb32, hX_mb32⟩ : ∃ x : ℂ, x = (1:ℂ) * X_mb32_0 + (1:ℂ) * X_mb32_1 + (1:ℂ) * X_mb32_2 +
      (1:ℂ) * X_mb32_3 + (1:ℂ) * X_mb32_4 + (1:ℂ) * X_mb32_5 := ⟨_, rfl⟩
  have G_mb32 := gmb32 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_mb32 X_mb32_0 X_mb32_1 X_mb32_2 X_mb32_3
      X_mb32_4 X_mb32_5 hX_mb32 G_mb32_0 G_mb32_1 G_mb32_2 G_mb32_3 G_mb32_4 G_mb32_5
  obtain ⟨X_b3_0, hX_b3_0⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 1) * X_mb31 := ⟨_,
      rfl⟩
  have G_b3_0 := gb3u0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b3_0 (hopfLeft w (-s - e) c e ν 1) X_mb31
      hX_b3_0 L_u1 G_mb31
  obtain ⟨X_b3_1, hX_b3_1⟩ : ∃ x : ℂ, x = (1:ℂ) * star (hopfLeft w (-s - e) c e ν 2) * X_mb32 := ⟨_,
      rfl⟩
  have G_b3_1 := gb3u1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_b3_1 (hopfLeft w (-s - e) c e ν 2)
      X_mb32 hX_b3_1 L_u2 G_mb32
  obtain ⟨X_b3, hX_b3⟩ : ∃ x : ℂ, x = (1:ℂ) * X_b3_0 + (1:ℂ) * X_b3_1 := ⟨_, rfl⟩
  have G_b3 := gb3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_b3 X_b3_0 X_b3_1 hX_b3 G_b3_0 G_b3_1
  obtain ⟨X_T1, hX_T1⟩ : ∃ x : ℂ, x = (1:ℂ) * X_a2 * star X_a2 := ⟨_, rfl⟩
  have G_T1 := gT1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_T1 X_a2 hX_T1 G_a2
  obtain ⟨X_T2, hX_T2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_b2 * star X_b2 := ⟨_, rfl⟩
  have G_T2 := gT2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_T2 X_b2 hX_T2 G_b2
  obtain ⟨X_T3, hX_T3⟩ : ∃ x : ℂ, x = (1:ℂ) * X_a1 * star X_a3 + (1:ℂ) * star X_a1 * X_a3 := ⟨_,
      rfl⟩
  have G_T3 := gT3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_T3 X_a1 X_a3 hX_T3 G_a1 G_a3
  obtain ⟨X_T4, hX_T4⟩ : ∃ x : ℂ, x = (1:ℂ) * X_b1 * star X_b3 + (1:ℂ) * star X_b1 * X_b3 := ⟨_,
      rfl⟩
  have G_T4 := gT4 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V hν0 X_T4 X_b1 X_b3 hX_T4 G_b1 G_b3
  obtain ⟨X_H_0, hX_H_0⟩ : ∃ x : ℂ, x = (1:ℂ) * X_T1 := ⟨_, rfl⟩
  have G_H_0 := gHu0 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_H_0 X_T1 hX_H_0 G_T1
  obtain ⟨X_H_1, hX_H_1⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_T2 := ⟨_, rfl⟩
  have G_H_1 := gHu1 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_H_1 X_T2 hX_H_1 G_T2
  obtain ⟨X_H_2, hX_H_2⟩ : ∃ x : ℂ, x = (1:ℂ) * X_T3 := ⟨_, rfl⟩
  have G_H_2 := gHu2 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_H_2 X_T3 hX_H_2 G_T3
  obtain ⟨X_H_3, hX_H_3⟩ : ∃ x : ℂ, x = (-1:ℂ) * X_T4 := ⟨_, rfl⟩
  have G_H_3 := gHu3 w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_H_3 X_T4 hX_H_3 G_T4
  obtain ⟨X_H, hX_H⟩ : ∃ x : ℂ, x = (1:ℂ) * X_H_0 + (1:ℂ) * X_H_1 + (1:ℂ) * X_H_2 + (1:ℂ) * X_H_3 :=
      ⟨_, rfl⟩
  have G_H := gH w c e s ν α β γ α₂ β₂ γ₂ α₃ k V X_H X_H_0 X_H_1 X_H_2 X_H_3 hX_H G_H_0 G_H_1 G_H_2
      G_H_3
  have hMSh : ∀ x : Fin 3 → ℂ, (m.shiftMatrix.map (algebraMap ℝ ℂ)) *ᵥ x = ![0, -(k : ℂ) * x 1, 0]
      := by
    intro x
    rw [hkv]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, shiftMatrix]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, shiftMatrix]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, shiftMatrix]
  have hMP : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • smA1 m.field m.point m.Vh m.z) *ᵥ x = ![0, (1 / 2 : ℂ)
      * X_X1 * x 0 + (1 / 2 : ℂ) * X_Y1 * x 2, (1 / 2 : ℂ) * X_Z1 * x 0] := by
    intro x
    rw [hA1, hzv]
    simp only [hX_X1, hX_Y1, hX_Z1, hαv, hβv, hγv]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  have hMPb : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • (smA1 m.field m.point m.Vh m.z).map star) *ᵥ x = ![0,
      (1 / 2 : ℂ) * star X_X1 * x 0 + (1 / 2 : ℂ) * star X_Y1 * x 2, (1 / 2 : ℂ) * star X_Z1 * x 0]
      := by
    intro x
    rw [hA1, hzv]
    simp only [hX_X1, hX_Y1, hX_Z1, hαv, hβv, hγv]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  have hML0 : ∀ x : Fin 3 → ℂ, (m.R2c.map (algebraMap ℝ ℂ)) *ᵥ x = ![0, X_Xc * x 0 + X_Yc * x 2,
      X_Zc * x 0] := by
    intro x
    simp only [R2c, hw0v, hzv]
    simp only [hX_Xc, hX_Xc_0, hX_Xc_1, hX_Xc_2, hX_Yc, hX_Yc_0, hX_Yc_1, hX_Yc_2, hX_Zc, hX_Zc_0,
        hX_Zc_1, hX_Zc_2, hαv, hβv, hγv, hα₂v, hβ₂v, hγ₂v]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
  have hML1 : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • m.R2f) *ᵥ x = ![0, (1 / 2 : ℂ) * X_Xf * x 0 + (1 / 2 :
      ℂ) * X_Yf * x 2, (1 / 2 : ℂ) * X_Zf * x 0] := by
    intro x
    simp only [R2f, hw1v]
    simp only [hX_Xf, hX_Yf, hX_Zf, hαv, hβv, hγv]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  have hMLm1 : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • m.R2f.map star) *ᵥ x = ![0, (1 / 2 : ℂ) * star X_Xf *
      x 0 + (1 / 2 : ℂ) * star X_Yf * x 2, (1 / 2 : ℂ) * star X_Zf * x 0] := by
    intro x
    simp only [R2f, hw1v]
    simp only [hX_Xf, hX_Yf, hX_Zf, hαv, hβv, hγv]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  have hMLm2 : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • m.R2s.map star) *ᵥ x = ![0, (1 / 2 : ℂ) * star X_Xs *
      x 0 + (1 / 2 : ℂ) * star X_Ys * x 2, (1 / 2 : ℂ) * star X_Zs * x 0] := by
    intro x
    simp only [R2s, hw2v, hzv]
    simp only [hX_Xs, hX_Xs_0, hX_Xs_1, hX_Ys, hX_Ys_0, hX_Ys_1, hX_Zs, hX_Zs_0, hX_Zs_1, hαv, hβv,
        hγv, hα₂v, hβ₂v, hγ₂v]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
  have hMR3c : ∀ x : Fin 3 → ℂ, (m.R3c.map (algebraMap ℝ ℂ)) *ᵥ x = ![0, X_X3c * x 0 + X_Y3c * x 2,
      X_Z3c * x 0] := by
    intro x
    rw [hR3c]
    simp only [R3cClosed, hX_X3c, hX_X3c_0, hX_X3c_1, hX_Y3c, hX_Y3c_0, hX_Y3c_1, hX_Z3c, hX_Z3c_0,
        hX_Z3c_1]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
  have hMR3f : ∀ x : Fin 3 → ℂ, ((1 / 2 : ℂ) • m.R3f.map star) *ᵥ x = ![0, (1 / 2 : ℂ) * star X_X3f
      * x 0 + (1 / 2 : ℂ) * star X_Y3f * x 2, (1 / 2 : ℂ) * star X_Z3f * x 0] := by
    intro x
    rw [hR3f]
    simp only [R3fClosed, hX_X3f, hX_X3f_0, hX_X3f_1, hX_X3f_2, hX_X3f_3, hX_Y3f, hX_Y3f_0,
        hX_Y3f_1, hX_Y3f_2, hX_Z3f, hX_Z3f_0, hX_Z3f_1, hX_Z3f_2]
    funext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_div₀, map_ofNat,
        -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      ring
  have he1p : e1 (Sum.inl 0) = 1 := by simp [e1]
  have he1q : e1 (Sum.inl 1) = 0 := by simp [e1]
  have he1y : e1 (Sum.inr 0) = 0 := by simp [e1]
  have hPe0 : m.modalPhys e1 0 = (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 0) := by
    simp only [modalPhys, he1p, he1q, he1y, hrv]; ring
  have hPe1 : m.modalPhys e1 1 = (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 1) := by
    simp only [modalPhys, he1p, he1q, he1y, hrv]; ring
  have hPe2 : m.modalPhys e1 2 = (hopfRight w (-(e + s) * (e ^ 2 + ν ^ 2) / (w * c)) e ν 2) := by
    simp only [modalPhys, he1p, he1q, he1y, hrv]; ring
  have ha1v : a1 = X_a1 := by
    simp only [a1]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2]
    simp only [hX_a1]
    ring
  have hb1v : b1 = X_b1 := by
    simp only [b1]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v]
    simp only [hX_b1, hX_b1_0, hX_mKm1, hX_mKm1_0, hX_mKm1_1, hX_b1_1, hX_mKm2]
    ring
  have hC1p : C1 (Sum.inl 0) = 0 := by
    simp only [C1, S]; exact m.solve_p1 _
  have hC1q : C1 (Sum.inl 1) = X_C1q := by
    simp only [C1, S]
    rw [m.solve_q 1 _ 2 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p]
    simp only [hX_C1q, hX_K0eq]
    ring
  have hC1y : C1 (Sum.inr 0) = X_C1y := by
    simp only [C1, S]
    rw [m.solve_y 1 _ 1 ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q]
    simp only [hX_C1y, hX_K0ey]
    ring
  have hPC10 : m.modalPhys C1 0 = X_xC10 := by
    simp only [modalPhys, hC1p, hC1q, hC1y, hrv, hpv]
    simp only [hX_xC10, hX_xC10_0, hX_xC10_1]
    ring
  have hPC11 : m.modalPhys C1 1 = X_xC11 := by
    simp only [modalPhys, hC1p, hC1q, hC1y, hrv, hpv]
    simp only [hX_xC11, hX_xC11_0, hX_xC11_1]
    ring
  have hPC12 : m.modalPhys C1 2 = X_xC12 := by
    simp only [modalPhys, hC1p, hC1q, hC1y, hrv, hpv]
    simp only [hX_xC12, hX_xC12_0, hX_xC12_1]
    ring
  have hCm1p : Cm1 (Sum.inl 0) = X_Cm1p := by
    simp only [Cm1, S]
    rw [m.solve_p (-1) _ (-2) ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12]
    simp only [hX_Cm1p, hX_Kmep, hX_Kmep_0, hX_mKm1, hX_mKm1_0, hX_mKm1_1, hX_Kmep_1, hX_mKm2]
    ring
  have hCm1q : Cm1 (Sum.inl 1) = 0 := by
    simp only [Cm1, S]; exact m.solve_qm1 _
  have hCm1y : Cm1 (Sum.inr 0) = X_Cm1y := by
    simp only [Cm1, S]
    rw [m.solve_y (-1) _ (-1) ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q]
    simp only [hX_Cm1y, hX_Kmey, hX_Kmey_0, hX_mKm1, hX_mKm1_0, hX_mKm1_1, hX_Kmey_1, hX_mKm2]
    ring
  have hPCm10 : m.modalPhys Cm1 0 = X_xCm10 := by
    simp only [modalPhys, hCm1p, hCm1q, hCm1y, hrv, hpv]
    simp only [hX_xCm10, hX_xCm10_0, hX_xCm10_1]
    ring
  have hPCm11 : m.modalPhys Cm1 1 = X_xCm11 := by
    simp only [modalPhys, hCm1p, hCm1q, hCm1y, hrv, hpv]
    simp only [hX_xCm11, hX_xCm11_0, hX_xCm11_1]
    ring
  have hPCm12 : m.modalPhys Cm1 2 = X_xCm12 := by
    simp only [modalPhys, hCm1p, hCm1q, hCm1y, hrv, hpv]
    simp only [hX_xCm12, hX_xCm12_0, hX_xCm12_1]
    ring
  have hC3p : C3 (Sum.inl 0) = X_C3p := by
    simp only [C3, S]
    rw [m.solve_p 3 _ 2 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12]
    simp only [hX_C3p, hX_Kpep, hX_Kpep_0, hX_mKp1, hX_mKp1_0, hX_mKp1_1, hX_Kpep_1, hX_mKp2]
    ring
  have hC3q : C3 (Sum.inl 1) = X_C3q := by
    simp only [C3, S]
    rw [m.solve_q 3 _ 4 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p]
    simp only [hX_C3q, hX_Kpeq, hX_Kpeq_0, hX_mKp1, hX_mKp1_0, hX_mKp1_1, hX_Kpeq_1, hX_mKp2]
    ring
  have hC3y : C3 (Sum.inr 0) = X_C3y := by
    simp only [C3, S]
    rw [m.solve_y 3 _ 3 ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q]
    simp only [hX_C3y, hX_Kpey, hX_Kpey_0, hX_mKp1, hX_mKp1_0, hX_mKp1_1, hX_Kpey_1, hX_mKp2]
    ring
  have hPC30 : m.modalPhys C3 0 = X_xC30 := by
    simp only [modalPhys, hC3p, hC3q, hC3y, hrv, hpv]
    simp only [hX_xC30, hX_xC30_0, hX_xC30_1, hX_xC30_2]
    ring
  have hPC31 : m.modalPhys C3 1 = X_xC31 := by
    simp only [modalPhys, hC3p, hC3q, hC3y, hrv, hpv]
    simp only [hX_xC31, hX_xC31_0, hX_xC31_1, hX_xC31_2]
    ring
  have hPC32 : m.modalPhys C3 2 = X_xC32 := by
    simp only [modalPhys, hC3p, hC3q, hC3y, hrv, hpv]
    simp only [hX_xC32, hX_xC32_0, hX_xC32_1, hX_xC32_2]
    ring
  have ha2v : a2 = X_a2 := by
    simp only [a2]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32]
    simp only [hX_a2, hX_a2_0, hX_ma21, hX_ma21_0, hX_ma21_1, hX_ma21_2, hX_ma21_3, hX_ma21_4,
        hX_ma21_5, hX_ma21_6, hX_a2_1, hX_ma22, hX_ma22_0, hX_ma22_1, hX_ma22_2]
    ring
  have hb2v : b2 = X_b2 := by
    simp only [b2]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v]
    simp only [hX_b2, hX_b2_0, hX_mb21, hX_mb21_0, hX_mb21_1, hX_mb21_2, hX_mb21_3, hX_mb21_4,
        hX_b2_1, hX_mb22, hX_mb22_0, hX_mb22_1]
    ring
  have hD1p : D1 (Sum.inl 0) = 0 := by
    simp only [D1, S]; exact m.solve_p1 _
  have hD1q : D1 (Sum.inl 1) = X_D1q := by
    simp only [D1, S]
    rw [m.solve_q 1 _ 2 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p]
    simp only [hX_D1q, hX_D1qn, hX_D1qn_0, hX_ma21, hX_ma21_0, hX_ma21_1, hX_ma21_2, hX_ma21_3,
        hX_ma21_4, hX_ma21_5, hX_ma21_6, hX_D1qn_1, hX_ma22, hX_ma22_0, hX_ma22_1, hX_ma22_2,
        hX_D1qn_2, hX_D1qn_3]
    ring
  have hD1y : D1 (Sum.inr 0) = X_D1y := by
    simp only [D1, S]
    rw [m.solve_y 1 _ 1 ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q]
    simp only [hX_D1y, hX_D1yn, hX_D1yn_0, hX_ma21, hX_ma21_0, hX_ma21_1, hX_ma21_2, hX_ma21_3,
        hX_ma21_4, hX_ma21_5, hX_ma21_6, hX_D1yn_1, hX_ma22, hX_ma22_0, hX_ma22_1, hX_ma22_2,
        hX_D1yn_2, hX_D1yn_3]
    ring
  have hPD10 : m.modalPhys D1 0 = X_xD10 := by
    simp only [modalPhys, hD1p, hD1q, hD1y, hrv, hpv]
    simp only [hX_xD10, hX_xD10_0, hX_xD10_1]
    ring
  have hPD11 : m.modalPhys D1 1 = X_xD11 := by
    simp only [modalPhys, hD1p, hD1q, hD1y, hrv, hpv]
    simp only [hX_xD11, hX_xD11_0, hX_xD11_1]
    ring
  have hPD12 : m.modalPhys D1 2 = X_xD12 := by
    simp only [modalPhys, hD1p, hD1q, hD1y, hrv, hpv]
    simp only [hX_xD12, hX_xD12_0, hX_xD12_1]
    ring
  have hDm1p : Dm1 (Sum.inl 0) = X_Dm1p := by
    simp only [Dm1, S]
    rw [m.solve_p (-1) _ (-2) ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12]
    simp only [hX_Dm1p, hX_Dm1pn, hX_Dm1pn_0, hX_mb21, hX_mb21_0, hX_mb21_1, hX_mb21_2, hX_mb21_3,
        hX_mb21_4, hX_Dm1pn_1, hX_mb22, hX_mb22_0, hX_mb22_1, hX_Dm1pn_2, hX_Dm1pn_3]
    ring
  have hDm1q : Dm1 (Sum.inl 1) = 0 := by
    simp only [Dm1, S]; exact m.solve_qm1 _
  have hDm1y : Dm1 (Sum.inr 0) = X_Dm1y := by
    simp only [Dm1, S]
    rw [m.solve_y (-1) _ (-1) ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q]
    simp only [hX_Dm1y, hX_Dm1yn, hX_Dm1yn_0, hX_mb21, hX_mb21_0, hX_mb21_1, hX_mb21_2, hX_mb21_3,
        hX_mb21_4, hX_Dm1yn_1, hX_mb22, hX_mb22_0, hX_mb22_1, hX_Dm1yn_2, hX_Dm1yn_3]
    ring
  have hPDm10 : m.modalPhys Dm1 0 = X_xDm10 := by
    simp only [modalPhys, hDm1p, hDm1q, hDm1y, hrv, hpv]
    simp only [hX_xDm10, hX_xDm10_0, hX_xDm10_1]
    ring
  have hPDm11 : m.modalPhys Dm1 1 = X_xDm11 := by
    simp only [modalPhys, hDm1p, hDm1q, hDm1y, hrv, hpv]
    simp only [hX_xDm11, hX_xDm11_0, hX_xDm11_1]
    ring
  have hPDm12 : m.modalPhys Dm1 2 = X_xDm12 := by
    simp only [modalPhys, hDm1p, hDm1q, hDm1y, hrv, hpv]
    simp only [hX_xDm12, hX_xDm12_0, hX_xDm12_1]
    ring
  have hD3p : D3 (Sum.inl 0) = X_D3p := by
    simp only [D3, S]
    rw [m.solve_p 3 _ 2 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12]
    simp only [hX_D3p, hX_D3pn, hX_D3pn_0, hX_md31, hX_md31_0, hX_md31_1, hX_md31_2, hX_md31_3,
        hX_md31_4, hX_D3pn_1, hX_md32, hX_md32_0, hX_md32_1, hX_D3pn_2]
    ring
  have hD3q : D3 (Sum.inl 1) = X_D3q := by
    simp only [D3, S]
    rw [m.solve_q 3 _ 4 ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p]
    simp only [hX_D3q, hX_D3qn, hX_D3qn_0, hX_md31, hX_md31_0, hX_md31_1, hX_md31_2, hX_md31_3,
        hX_md31_4, hX_D3qn_1, hX_md32, hX_md32_0, hX_md32_1, hX_D3qn_2]
    ring
  have hD3y : D3 (Sum.inr 0) = X_D3y := by
    simp only [D3, S]
    rw [m.solve_y 3 _ 3 ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q]
    simp only [hX_D3y, hX_D3yn, hX_D3yn_0, hX_md31, hX_md31_0, hX_md31_1, hX_md31_2, hX_md31_3,
        hX_md31_4, hX_D3yn_1, hX_md32, hX_md32_0, hX_md32_1, hX_D3yn_2]
    ring
  have hPD30 : m.modalPhys D3 0 = X_xD30 := by
    simp only [modalPhys, hD3p, hD3q, hD3y, hrv, hpv]
    simp only [hX_xD30, hX_xD30_0, hX_xD30_1, hX_xD30_2]
    ring
  have hPD32 : m.modalPhys D3 2 = X_xD32 := by
    simp only [modalPhys, hD3p, hD3q, hD3y, hrv, hpv]
    simp only [hX_xD32, hX_xD32_0, hX_xD32_1, hX_xD32_2]
    ring
  have hDm3p : Dm3 (Sum.inl 0) = X_Dm3p := by
    simp only [Dm3, S]
    rw [m.solve_p (-3) _ (-4) ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q, hD3y, hPD30, hPD32]
    simp only [hX_Dm3p, hX_Dm3pn, hX_Dm3pn_0, hX_mdm31, hX_mdm31_0, hX_mdm31_1, hX_mdm31_2,
        hX_mdm31_3, hX_Dm3pn_1, hX_mdm32, hX_mdm32_0, hX_mdm32_1, hX_Dm3pn_2]
    ring
  have hDm3q : Dm3 (Sum.inl 1) = X_Dm3q := by
    simp only [Dm3, S]
    rw [m.solve_q (-3) _ (-2) ν hνv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q, hD3y, hPD30, hPD32, hDm3p]
    simp only [hX_Dm3q, hX_Dm3qn, hX_Dm3qn_0, hX_mdm31, hX_mdm31_0, hX_mdm31_1, hX_mdm31_2,
        hX_mdm31_3, hX_Dm3qn_1, hX_mdm32, hX_mdm32_0, hX_mdm32_1, hX_Dm3qn_2]
    ring
  have hDm3y : Dm3 (Sum.inr 0) = X_Dm3y := by
    simp only [Dm3, S]
    rw [m.solve_y (-3) _ (-3) ν s hνv hsv (by norm_num)]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q, hD3y, hPD30, hPD32, hDm3p, hDm3q]
    simp only [hX_Dm3y, hX_Dm3yn, hX_Dm3yn_0, hX_mdm31, hX_mdm31_0, hX_mdm31_1, hX_mdm31_2,
        hX_mdm31_3, hX_Dm3yn_1, hX_mdm32, hX_mdm32_0, hX_mdm32_1, hX_Dm3yn_2]
    ring
  have hPDm30 : m.modalPhys Dm3 0 = X_xDm30 := by
    simp only [modalPhys, hDm3p, hDm3q, hDm3y, hrv, hpv]
    simp only [hX_xDm30, hX_xDm30_0, hX_xDm30_1, hX_xDm30_2]
    ring
  have hPDm32 : m.modalPhys Dm3 2 = X_xDm32 := by
    simp only [modalPhys, hDm3p, hDm3q, hDm3y, hrv, hpv]
    simp only [hX_xDm32, hX_xDm32_0, hX_xDm32_1, hX_xDm32_2]
    ring
  have ha3v : a3 = X_a3 := by
    simp only [a3]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q, hD3y, hPD30, hPD32, hDm3p, hDm3q, hDm3y, hPDm30, hPDm32]
    simp only [hX_a3, hX_a3_0, hX_ma31, hX_ma31_0, hX_ma31_1, hX_ma31_2, hX_ma31_3, hX_ma31_4,
        hX_ma31_5, hX_ma31_6, hX_ma31_7, hX_ma31_8, hX_ma31_9, hX_ma31_10, hX_ma31_11, hX_ma31_12,
        hX_a3_1, hX_ma32, hX_ma32_0, hX_ma32_1, hX_ma32_2, hX_ma32_3, hX_ma32_4, hX_ma32_5]
    ring
  have hb3v : b3 = X_b3 := by
    simp only [b3]
    simp only [K0, Kp, Km, L0, L1, Lm1, Lm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ThreeStateThirdOrder.cj_inl0, ThreeStateThirdOrder.cj_inl1, ThreeStateThirdOrder.cj_inr,
        m.modalK_mulVec, dot3, modalRow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, huv, hlv, hMSh, hMP, hMPb, hML0, hML1,
        hMLm1, hMLm2, hMR3c, hMR3f, hPe0, hPe1, hPe2, ha1v, hb1v, hC1p, hC1q, hC1y, hPC10, hPC11,
        hPC12, hCm1p, hCm1q, hCm1y, hPCm10, hPCm11, hPCm12, hC3p, hC3q, hC3y, hPC30, hPC31, hPC32,
        ha2v, hb2v, hD1p, hD1q, hD1y, hPD10, hPD11, hPD12, hDm1p, hDm1q, hDm1y, hPDm10, hPDm11,
        hPDm12, hD3p, hD3q, hD3y, hPD30, hPD32, hDm3p, hDm3q, hDm3y, hPDm30, hPDm32, ha3v]
    simp only [hX_b3, hX_b3_0, hX_mb31, hX_mb31_0, hX_mb31_1, hX_mb31_2, hX_mb31_3, hX_mb31_4,
        hX_mb31_5, hX_mb31_6, hX_mb31_7, hX_mb31_8, hX_mb31_9, hX_mb31_10, hX_mb31_11, hX_mb31_12,
        hX_b3_1, hX_mb32, hX_mb32_0, hX_mb32_1, hX_mb32_2, hX_mb32_3, hX_mb32_4, hX_mb32_5]
    ring
  rw [ha1v, hb1v, ha2v, hb2v, ha3v, hb3v]
  have hD : qHD w c e s ν ≠ 0 := by
    have := fS1_ne s hν0; have := fS4_ne s hν0; have := fS9_ne s hν0
    have := fS16_ne s hν0
    simp only [qHD]; positivity
  have hH := G_H
  simp only [qHI, Complex.ofReal_zero, zero_mul, add_zero] at hH
  have hXH : X_H = ((qHR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V / qHD w c e s ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hD)]; exact hH
  have hre := congrArg Complex.re hXH
  rw [Complex.ofReal_re] at hre
  rw [← hre, hX_H, hX_H_0, hX_H_1, hX_H_2, hX_H_3, hX_T1, hX_T2, hX_T3, hX_T4]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
