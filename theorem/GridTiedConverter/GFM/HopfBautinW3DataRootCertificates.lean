import theorem.GridTiedConverter.GFM.HopfBautinW3DataLyapunovCertificates

/-! # The line `w = 3` of the zero-current Hopf boundary, part `RootCertificates`

Part `RootCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`.
Sections: the path polynomial, the numerator of `l₂(J)` and the roots. The data are exact rational
functions of `s` (integer numerators over products of powers of `bases`); the certificate modules
prove the identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions
whose value the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and
`ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `A10_W10` — `A` on `ker π`: `A10 = W10 − 3`.
* `A11_W20` — `A` on `ker π`: `A11 = W20 − s`.
* `zeval_nNN` — `nNN` is the path polynomial `bautinSurfNum s 3`.
* `cL1num` — The certificate expression of `L1V_eq`.
* `L1V_eq` — **`l₁(J)` is a multiple of the path polynomial**: `L1V = Q₁(s) N(s)/d(s)`.
* `root_upper` — **Localisation of the upper root of the path polynomial**: every zero with `s < 3`
  lies in `(2782/1309, 3681/1732)`.
* `exists_root_upper` — **The path has a Bautin point in `(2782/1309, 3681/1732)`** (intermediate
  value theorem).
* `L2V_upper` — **`l₂(J)` near the upper Bautin point**: on `(2782/1309, 3681/1732)` the numerator
  of `l₂(J)` is negative, its denominator positive.
* `root_lower` — **Localisation of the lower root of the path polynomial**: every zero with `s > 3`
  lies in `(22087/3374, 11397/1741)`.
* `exists_root_lower` — **The path has a Bautin point in `(22087/3374, 11397/1741)`** (intermediate
  value theorem).
* `L2V_lower` — **`l₂(J)` near the lower Bautin point**: on `(22087/3374, 11397/1741)` the numerator
  of `l₂(J)` is positive, its denominator positive.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## The path polynomial, the numerator of `l₂(J)` and the roots -/

/-- `A` on `ker π`: `A10 = W10 − 3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A10_W10 {s : ℝ} (hs : 0 < s) : A10 s = W10 s - 3 := by
  rw [A10_eq hs, W10_eq hs]; field_simp; ring

/-- `A` on `ker π`: `A11 = W20 − s`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A11_W20 {s : ℝ} (hs : 0 < s) : A11 s = W20 s - s := by
  rw [A11_eq hs, W20_eq hs]; field_simp; ring

/-- `nNN` is the path polynomial `bautinSurfNum s 3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem zeval_nNN (s : ℝ) : zeval nNN s = bautinSurfNum s 3 := by
  simp only [nNN, zeval, bautinSurfNum]; push_cast; ring

/-- The certificate expression of `L1V_eq`. -/
def cL1num : PExpr := (.add (.atom nL1V []) (.neg (.mul (.atom nL1Q []) (.atom nNN []))))

/-- **`l₁(J)` is a multiple of the path polynomial**: `L1V = Q₁(s) N(s)/d(s)`. Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem L1V_eq {s : ℝ} (hs : 0 < s) :
    L1V s = zeval nL1Q s * bautinSurfNum s 3 / bval bases eL1V s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cL1num (by decide +kernel)
  simp only [cL1num, PExpr.val, bval_nil_right, div_one] at h
  rw [L1V, ← zeval_nNN]
  congr 1
  linear_combination h

@[tmio M, powerlib_domain] private theorem nL2V_sign_0 {s : ℝ}
    (h1 : (2782 / 1309 : ℝ) ≤ s) (h2 : s < (3681 / 1732 : ℝ)) :
    zeval nL2V s < 0 := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 4818424) (B := 4818429) (C := 2267188)
    (p := (zscale (-1) nL2V)) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  rw [zeval_zscale] at h
  push_cast at h
  linarith

@[tmio M, powerlib_domain] private theorem nL2V_sign_1 {s : ℝ}
    (h1 : (22087 / 3374 : ℝ) ≤ s) (h2 : s < (11397 / 1741 : ℝ)) :
    0 < zeval nL2V s := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 38453467) (B := 38453478) (C := 5874134)
    (p := nL2V) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_0 {s : ℝ}
    (h1 : 0 < s) (h2 : s ≤ (1 : ℝ)) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ioc (B := 1) (C := 1)
    (p := nNN) (s := s) (by norm_num) (by norm_num)
    (by decide +kernel) h1 (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_1 {s : ℝ}
    (h1 : (1 : ℝ) ≤ s) (h2 : s < (2782 / 1309 : ℝ)) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 1309) (B := 2782) (C := 1309)
    (p := nNN) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_2 {s : ℝ}
    (h1 : (3681 / 1732 : ℝ) ≤ s) (h2 : s < (3 : ℝ)) :
    zeval nNN s < 0 := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 3681) (B := 5196) (C := 1732)
    (p := (zscale (-1) nNN)) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  rw [zeval_zscale] at h
  push_cast at h
  linarith

/-- **Localisation of the upper root of the path polynomial**: every zero with `s < 3` lies in
`(2782/1309, 3681/1732)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem root_upper {s : ℝ} (hs : 0 < s) (hw : s < (3 : ℝ))
    (hN : bautinSurfNum s 3 = 0) : (2782 / 1309 : ℝ) < s ∧ s < (3681 / 1732 : ℝ) := by
  rw [← zeval_nNN] at hN
  rcases lt_trichotomy s (2782 / 1309 : ℝ) with h | h | h
  · exfalso
    rcases lt_or_ge s (1 : ℝ) with hc0 | hc0
    · linarith [nNN_piece_0 (s := s) (by linarith) (by linarith)]
    linarith [nNN_piece_1 (s := s) (by linarith) (by linarith)]
  · exfalso
    rw [h] at hN
    norm_num [nNN, zeval] at hN
  · refine ⟨h, ?_⟩
    by_contra hb
    have hb : (3681 / 1732 : ℝ) ≤ s := not_lt.mp hb
    linarith [nNN_piece_2 (s := s) (by linarith) (by linarith)]

/-- **The path has a Bautin point in `(2782/1309, 3681/1732)`** (intermediate value theorem). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem exists_root_upper :
    ∃ s, (2782 / 1309 : ℝ) < s ∧ s < (3681 / 1732 : ℝ) ∧ bautinSurfNum s 3 = 0 := by
  have hc : ContinuousOn (fun s => bautinSurfNum s 3)
      (Set.Icc (2782 / 1309 : ℝ) (3681 / 1732 : ℝ)) := by
    unfold bautinSurfNum; fun_prop
  have ha : bautinSurfNum (2782 / 1309 : ℝ) 3 > 0 := by norm_num [bautinSurfNum]
  have hb : bautinSurfNum (3681 / 1732 : ℝ) 3 < 0 := by norm_num [bautinSurfNum]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' (by norm_num) hc ⟨hb, ha⟩
  exact ⟨c, hc1.1, hc1.2, hc2⟩

/-- **`l₂(J)` near the upper Bautin point**: on `(2782/1309, 3681/1732)` the numerator of `l₂(J)` is
negative, its denominator positive. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L2V_upper {s : ℝ}
    (h1 : (2782 / 1309 : ℝ) < s) (h2 : s < (3681 / 1732 : ℝ)) :
    L2V s < 0 := by
  have hs : 0 < s := by linarith
  rw [L2V]
  exact div_neg_of_neg_of_pos (nL2V_sign_0 (s
      := s) (by linarith) h2) (bval_pos (zeval_bases_pos hs) _)

@[tmio M, powerlib_domain] private theorem nNN_piece_3 {s : ℝ}
    (h1 : (3 : ℝ) ≤ s) (h2 : s < (22087 / 3374 : ℝ)) :
    zeval nNN s < 0 := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 10122) (B := 22087) (C := 3374)
    (p := (zscale (-1) nNN)) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  rw [zeval_zscale] at h
  push_cast at h
  linarith

@[tmio M, powerlib_domain] private theorem nNN_piece_4 {s : ℝ}
    (h1 : (11397 / 1741 : ℝ) ≤ s) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ici (A := 11397) (C := 1741)
    (p := nNN) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith)
  exact h

/-- **Localisation of the lower root of the path polynomial**: every zero with `s > 3` lies in
`(22087/3374, 11397/1741)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem root_lower {s : ℝ} (hw : (3 : ℝ) < s)
    (hN : bautinSurfNum s 3 = 0) : (22087 / 3374 : ℝ) < s ∧ s < (11397 / 1741 : ℝ) := by
  rw [← zeval_nNN] at hN
  rcases lt_trichotomy s (22087 / 3374 : ℝ) with h | h | h
  · exfalso
    linarith [nNN_piece_3 (s := s) (by linarith) (by linarith)]
  · exfalso
    rw [h] at hN
    norm_num [nNN, zeval] at hN
  · refine ⟨h, ?_⟩
    by_contra hb
    have hb : (11397 / 1741 : ℝ) ≤ s := not_lt.mp hb
    linarith [nNN_piece_4 (s := s) (by linarith)]

/-- **The path has a Bautin point in `(22087/3374, 11397/1741)`** (intermediate value theorem).
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem exists_root_lower :
    ∃ s, (22087 / 3374 : ℝ) < s ∧ s < (11397 / 1741 : ℝ) ∧ bautinSurfNum s 3 = 0 := by
  have hc : ContinuousOn (fun s => bautinSurfNum s 3)
      (Set.Icc (22087 / 3374 : ℝ) (11397 / 1741 : ℝ)) := by
    unfold bautinSurfNum; fun_prop
  have ha : bautinSurfNum (22087 / 3374 : ℝ) 3 < 0 := by norm_num [bautinSurfNum]
  have hb : bautinSurfNum (11397 / 1741 : ℝ) 3 > 0 := by norm_num [bautinSurfNum]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo (by norm_num) hc ⟨ha, hb⟩
  exact ⟨c, hc1.1, hc1.2, hc2⟩

/-- **`l₂(J)` near the lower Bautin point**: on `(22087/3374, 11397/1741)` the numerator of `l₂(J)`
is positive, its denominator positive. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L2V_lower {s : ℝ}
    (h1 : (22087 / 3374 : ℝ) < s) (h2 : s < (11397 / 1741 : ℝ)) :
    0 < L2V s := by
  have hs : 0 < s := by linarith
  rw [L2V]
  exact div_pos (nL2V_sign_1 (s := s) (by linarith) h2) (bval_pos (zeval_bases_pos hs) _)


end BautinW3
end VSM
end powerlib.GFM.Line
