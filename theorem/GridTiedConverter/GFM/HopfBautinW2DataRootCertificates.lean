import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificates

/-! # The line `w = 2` of the zero-current Hopf boundary, part `RootCertificates`

Part `RootCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`.
Sections: the path polynomial, the numerator of `l₂(J)` and the roots. The data are exact rational
functions of `s` (integer numerators over products of powers of `bases`); the certificate modules
prove the identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions
whose value the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and
`ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `A10_W10` — `A` on `ker π`: `A10 = W10 − 2`.
* `A11_W20` — `A` on `ker π`: `A11 = W20 − s`.
* `zeval_nNN` — `nNN` is the path polynomial `bautinSurfNum s 2`.
* `cL1num` — The certificate expression of `L1V_eq`.
* `L1V_eq` — **`l₁(J)` is a multiple of the path polynomial**: `L1V = Q₁(s) N(s)/d(s)`.
* `root_upper` — **Localisation of the upper root of the path polynomial**: every zero with `s < 2`
  lies in `(1157/2524, 1427/3113)`.
* `exists_root_upper` — **The path has a Bautin point in `(1157/2524, 1427/3113)`** (intermediate
  value theorem).
* `L2V_upper` — **`l₂(J)` near the upper Bautin point**: on `(1157/2524, 1427/3113)` the numerator
  of `l₂(J)` is positive, its denominator positive.
* `root_lower` — **Localisation of the lower root of the path polynomial**: every zero with `s > 2`
  lies in `(9378/2207, 9395/2211)`.
* `exists_root_lower` — **The path has a Bautin point in `(9378/2207, 9395/2211)`** (intermediate
  value theorem).
* `L2V_lower` — **`l₂(J)` near the lower Bautin point**: on `(9378/2207, 9395/2211)` the numerator
  of `l₂(J)` is positive, its denominator positive.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## The path polynomial, the numerator of `l₂(J)` and the roots -/

/-- `A` on `ker π`: `A10 = W10 − 2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A10_W10 {s : ℝ} (hs : 0 < s) : A10 s = W10 s - 2 := by
  rw [A10_eq hs, W10_eq hs]; field_simp; ring

/-- `A` on `ker π`: `A11 = W20 − s`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A11_W20 {s : ℝ} (hs : 0 < s) : A11 s = W20 s - s := by
  rw [A11_eq hs, W20_eq hs]; field_simp; ring

/-- `nNN` is the path polynomial `bautinSurfNum s 2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem zeval_nNN (s : ℝ) : zeval nNN s = bautinSurfNum s 2 := by
  simp only [nNN, zeval, bautinSurfNum]; push_cast; ring

/-- The certificate expression of `L1V_eq`. -/
def cL1num : PExpr := (.add (.atom nL1V []) (.neg (.mul (.atom nL1Q []) (.atom nNN []))))

/-- **`l₁(J)` is a multiple of the path polynomial**: `L1V = Q₁(s) N(s)/d(s)`. Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem L1V_eq {s : ℝ} (hs : 0 < s) :
    L1V s = zeval nL1Q s * bautinSurfNum s 2 / bval bases eL1V s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cL1num (by decide +kernel)
  simp only [cL1num, PExpr.val, bval_nil_right, div_one] at h
  rw [L1V, ← zeval_nNN]
  congr 1
  linear_combination h

@[tmio M, powerlib_domain] private theorem nL2V_sign_0 {s : ℝ}
    (h1 : (1157 / 2524 : ℝ) ≤ s) (h2 : s < (1427 / 3113 : ℝ)) :
    0 < zeval nL2V s := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 3601741) (B := 3601748) (C := 7857212)
    (p := nL2V) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nL2V_sign_1 {s : ℝ}
    (h1 : (9378 / 2207 : ℝ) ≤ s) (h2 : s < (9395 / 2211 : ℝ)) :
    0 < zeval nL2V s := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 20734758) (B := 20734765) (C := 4879677)
    (p := nL2V) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_0 {s : ℝ}
    (h1 : 0 < s) (h2 : s ≤ (1 / 4 : ℝ)) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ioc (B := 1) (C := 4)
    (p := nNN) (s := s) (by norm_num) (by norm_num)
    (by decide +kernel) h1 (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_1 {s : ℝ}
    (h1 : (1 / 4 : ℝ) ≤ s) (h2 : s < (1157 / 2524 : ℝ)) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 631) (B := 1157) (C := 2524)
    (p := nNN) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  exact h

@[tmio M, powerlib_domain] private theorem nNN_piece_2 {s : ℝ}
    (h1 : (1427 / 3113 : ℝ) ≤ s) (h2 : s < (2 : ℝ)) :
    zeval nNN s < 0 := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 1427) (B := 6226) (C := 3113)
    (p := (zscale (-1) nNN)) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  rw [zeval_zscale] at h
  push_cast at h
  linarith

/-- **Localisation of the upper root of the path polynomial**: every zero with `s < 2` lies in
`(1157/2524, 1427/3113)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem root_upper {s : ℝ} (hs : 0 < s) (hw : s < (2 : ℝ))
    (hN : bautinSurfNum s 2 = 0) : (1157 / 2524 : ℝ) < s ∧ s < (1427 / 3113 : ℝ) := by
  rw [← zeval_nNN] at hN
  rcases lt_trichotomy s (1157 / 2524 : ℝ) with h | h | h
  · exfalso
    rcases lt_or_ge s (1 / 4 : ℝ) with hc0 | hc0
    · linarith [nNN_piece_0 (s := s) (by linarith) (by linarith)]
    linarith [nNN_piece_1 (s := s) (by linarith) (by linarith)]
  · exfalso
    rw [h] at hN
    norm_num [nNN, zeval] at hN
  · refine ⟨h, ?_⟩
    by_contra hb
    have hb : (1427 / 3113 : ℝ) ≤ s := not_lt.mp hb
    linarith [nNN_piece_2 (s := s) (by linarith) (by linarith)]

/-- **The path has a Bautin point in `(1157/2524, 1427/3113)`** (intermediate value theorem). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem exists_root_upper :
    ∃ s, (1157 / 2524 : ℝ) < s ∧ s < (1427 / 3113 : ℝ) ∧ bautinSurfNum s 2 = 0 := by
  have hc : ContinuousOn (fun s => bautinSurfNum s 2)
      (Set.Icc (1157 / 2524 : ℝ) (1427 / 3113 : ℝ)) := by
    unfold bautinSurfNum; fun_prop
  have ha : bautinSurfNum (1157 / 2524 : ℝ) 2 > 0 := by norm_num [bautinSurfNum]
  have hb : bautinSurfNum (1427 / 3113 : ℝ) 2 < 0 := by norm_num [bautinSurfNum]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' (by norm_num) hc ⟨hb, ha⟩
  exact ⟨c, hc1.1, hc1.2, hc2⟩

/-- **`l₂(J)` near the upper Bautin point**: on `(1157/2524, 1427/3113)` the numerator of `l₂(J)` is
positive, its denominator positive. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L2V_upper {s : ℝ}
    (h1 : (1157 / 2524 : ℝ) < s) (h2 : s < (1427 / 3113 : ℝ)) :
    0 < L2V s := by
  have hs : 0 < s := by linarith
  rw [L2V]
  exact div_pos (nL2V_sign_0 (s := s) (by linarith) h2) (bval_pos (zeval_bases_pos hs) _)

@[tmio M, powerlib_domain] private theorem nNN_piece_3 {s : ℝ}
    (h1 : (2 : ℝ) ≤ s) (h2 : s < (9378 / 2207 : ℝ)) :
    zeval nNN s < 0 := by
  have h :=
    zeval_pos_of_zmob_Ico (A := 4414) (B := 9378) (C := 2207)
    (p := (zscale (-1) nNN)) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  rw [zeval_zscale] at h
  push_cast at h
  linarith

@[tmio M, powerlib_domain] private theorem nNN_piece_4 {s : ℝ}
    (h1 : (9395 / 2211 : ℝ) ≤ s) :
    0 < zeval nNN s := by
  have h :=
    zeval_pos_of_zmob_Ici (A := 9395) (C := 2211)
    (p := nNN) (s := s) (by norm_num)
    (by decide +kernel) (by push_cast; linarith)
  exact h

/-- **Localisation of the lower root of the path polynomial**: every zero with `s > 2` lies in
`(9378/2207, 9395/2211)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem root_lower {s : ℝ} (hw : (2 : ℝ) < s)
    (hN : bautinSurfNum s 2 = 0) : (9378 / 2207 : ℝ) < s ∧ s < (9395 / 2211 : ℝ) := by
  rw [← zeval_nNN] at hN
  rcases lt_trichotomy s (9378 / 2207 : ℝ) with h | h | h
  · exfalso
    linarith [nNN_piece_3 (s := s) (by linarith) (by linarith)]
  · exfalso
    rw [h] at hN
    norm_num [nNN, zeval] at hN
  · refine ⟨h, ?_⟩
    by_contra hb
    have hb : (9395 / 2211 : ℝ) ≤ s := not_lt.mp hb
    linarith [nNN_piece_4 (s := s) (by linarith)]

/-- **The path has a Bautin point in `(9378/2207, 9395/2211)`** (intermediate value theorem). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem exists_root_lower :
    ∃ s, (9378 / 2207 : ℝ) < s ∧ s < (9395 / 2211 : ℝ) ∧ bautinSurfNum s 2 = 0 := by
  have hc : ContinuousOn (fun s => bautinSurfNum s 2)
      (Set.Icc (9378 / 2207 : ℝ) (9395 / 2211 : ℝ)) := by
    unfold bautinSurfNum; fun_prop
  have ha : bautinSurfNum (9378 / 2207 : ℝ) 2 < 0 := by norm_num [bautinSurfNum]
  have hb : bautinSurfNum (9395 / 2211 : ℝ) 2 > 0 := by norm_num [bautinSurfNum]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo (by norm_num) hc ⟨ha, hb⟩
  exact ⟨c, hc1.1, hc1.2, hc2⟩

/-- **`l₂(J)` near the lower Bautin point**: on `(9378/2207, 9395/2211)` the numerator of `l₂(J)` is
positive, its denominator positive. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L2V_lower {s : ℝ}
    (h1 : (9378 / 2207 : ℝ) < s) (h2 : s < (9395 / 2211 : ℝ)) :
    0 < L2V s := by
  have hs : 0 < s := by linarith
  rw [L2V]
  exact div_pos (nL2V_sign_1 (s := s) (by linarith) h2) (bval_pos (zeval_bases_pos hs) _)


end BautinW2
end VSM
end powerlib.GFM.Line
