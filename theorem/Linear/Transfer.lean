import theorem.Linear.Certificate

/-! # Frequency domain: poles, transfer functions and coordinate changes

The transfer function `C (sI - A)⁻¹ B + D` of a plant is an observation of the plant, not a
representation of it: plants with hidden modes share a transfer function with plants of
different stability (`transfer_not_determines_stability`). A coordinate change of the state is
a representation change: it preserves the transfer function and the spectrum, hence every
behavioural sentence. Pole stability is read through the characteristic matrix and agrees with
LeanForControl's Hurwitz predicate.

Scope.
* Generic: linear plants `Plant n p` (`theorem/Linear/Plant.lean`) and real square matrices on
  arbitrary finite state indices, continuous time; invertible state coordinate changes. No model.

Source: LeanForControl's `IsHurwitz`; Mathlib's characteristic polynomial
(`Matrix.eval_charpoly`) and block matrices; the plants of `theorem/Linear/Plant.lean` and the
stability hub of `theorem/Linear/Stability.lean` (`unstable_of_eigenvalue`).

Results.
* Poles: `complexify`, `characteristicMatrix`, `SpectrallyStable`,
  `det_characteristicMatrix_eq_eval`, `spectrallyStable_reindex`,
  `det_characteristicMatrix_eq_zero_iff_exists_eigenpair` (any finite index: a characteristic
  root is an eigenvalue), `spectrallyStable_iff_isHurwitz` (pole stability is LeanForControl's
  Hurwitz predicate), `isHurwitz_neg_one` (`−I` is Hurwitz), `exists_eigenvector_of_root`,
  `unstable_of_root`; an extra real pole, `det (sI − B) = det (sI − A) (s + a)`:
  `spectrallyStable_iff_of_extra_pole`, `exists_root_re_pos_of_extra_pole`.
* Transfer functions: `transfer`, `transferOf` (any finite state index, as produced by block
  constructions), `transfer_eq_transferOf`, `transferOf_eq_adjugate` (`G(s)` through the
  adjugate), `characteristicMatrix_reindex`, `transferOf_reindex`;
  complexification of matrix operations (`complexify_mul`, `complexify_neg`, `complexify_sub`,
  `complexify_smul`, `complexify_zero`, `complexify_fromRows`, `complexify_fromCols`,
  `complexify_fromBlocks`, `complexify_mul_eq_one`, `inv_conj`); complexified real vectors
  (`star_ofReal_comp`; `ofReal_form`: `x̂ᵀ M̂ ŷ = xᵀ M y`; `star_ofReal_dot`: a real unit vector
  is a complex unit vector); `complexify_mulVec_re`, `complexify_mulVec_im` (a real matrix
  commutes with the real and imaginary parts of a complex vector).
* Coordinate changes: `Plant.changeCoordinates` (`x' = T x`, `x = S x'`),
  `characteristicMatrix_conj`, `isHurwitz_conj`, `transfer_changeCoordinates`. Behaviour under
  linear conjugation is the transport law of `theorem/Dynamics/Transport.lean`, which reads every
  behavioural sentence at the origin of a linear field in matrix coordinates (`holds_conj`) and of
  similar plants (`Similar.holds_iff`).
* Similarity: `Similar`, `Plant.changeCoordinates_changeCoordinates`,
  `Plant.changeCoordinates_one`, `Similar.refl`, `Similar.symm`, `Similar.trans`,
  `Similar.transfer_eq`, `Similar.isHurwitz_iff`, and the equivalence of plants
  `Plant.similarity`.
* Hidden modes: `hiddenMode`, `quietMode`, `transfer_not_determines_stability`.
-/

noncomputable section

namespace powerlib.Linear

open Matrix LinearSystems

variable {n p : ℕ}

/-- Entrywise complexification of a real matrix. -/
abbrev complexify {a b : Type*} (M : Matrix a b ℝ) : Matrix a b ℂ := M.map (algebraMap ℝ ℂ)

/-- The characteristic matrix `s I - A`. -/
def characteristicMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (s : ℂ) :
    Matrix ι ι ℂ :=
  s • (1 : Matrix ι ι ℂ) - complexify A

/-- All roots of the characteristic polynomial lie in the open left half plane. -/
def SpectrallyStable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ s : ℂ, (characteristicMatrix A s).det = 0 → s.re < 0

/-- The characteristic determinant is the characteristic polynomial of the complexified matrix,
on any finite index. -/
@[tmio T, powerlib_foundation] theorem det_characteristicMatrix_eq_eval {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (s : ℂ) :
    (characteristicMatrix A s).det = (complexify A).charpoly.eval s := by
  rw [Matrix.eval_charpoly, characteristicMatrix, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- A root of the characteristic polynomial is exactly an eigenvalue of the complexified matrix,
on any finite index. -/
@[tmio T, powerlib_foundation] theorem det_characteristicMatrix_eq_zero_iff_exists_eigenpair
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (s : ℂ) :
    (characteristicMatrix A s).det = 0 ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ complexify A *ᵥ v = s • v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm]

/-- Pole stability is LeanForControl's Hurwitz predicate. -/
@[tmio T, powerlib_foundation] theorem spectrallyStable_iff_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) :
    SpectrallyStable A ↔ IsHurwitz A := by
  refine ⟨fun h μ v hv heig => ?_, fun h μ hdet => ?_⟩
  · simpa only [neg_zero] using
      h μ ((det_characteristicMatrix_eq_zero_iff_exists_eigenpair A μ).mpr ⟨v, hv, heig⟩)
  · obtain ⟨v, hv, heig⟩ := (det_characteristicMatrix_eq_zero_iff_exists_eigenpair A μ).mp hdet
    simpa only [neg_zero] using h μ v hv heig

/-- `−I` is Hurwitz: its only eigenvalue is `−1`. -/
@[tmio T, powerlib_foundation] theorem isHurwitz_neg_one :
    IsHurwitz (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro μ v hv h
  rw [Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.neg_mulVec, Matrix.one_mulVec] at h
  have h0 : (μ + 1) • v = 0 := by rw [add_smul, one_smul, ← h, neg_add_cancel]
  rcases smul_eq_zero.mp h0 with h1 | h1
  · rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · exact absurd h1 hv

/-- **An extra real pole.** If `det (sI − B) = det (sI − A) (s + a)` for every `s` (a block
triangular loop with one extra first-order state), the spectrum of `B` is that of `A` together
with `−a`: `B` is pole-stable exactly when `A` is and `0 < a`. -/
@[tmio T, powerlib_foundation] theorem spectrallyStable_iff_of_extra_pole {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    {B : Matrix κ κ ℝ} {a : ℝ}
    (h : ∀ s : ℂ, (characteristicMatrix B s).det = (characteristicMatrix A s).det * (s + a)) :
    SpectrallyStable B ↔ SpectrallyStable A ∧ 0 < a := by
  have hroot : ∀ s : ℂ, (characteristicMatrix B s).det = 0 ↔
      (characteristicMatrix A s).det = 0 ∨ s = -a := fun s => by
    rw [h, mul_eq_zero, add_eq_zero_iff_eq_neg]
  simp only [SpectrallyStable, hroot]
  constructor
  · intro hB
    exact ⟨fun s hs => hB s (Or.inl hs), by simpa using hB _ (Or.inr rfl)⟩
  · rintro ⟨hA, ha⟩ s (hs | rfl)
    · exact hA s hs
    · simpa using ha

/-- With an extra real pole (`det (sI − B) = det (sI − A) (s + a)`), a right-half-plane root of
`A`, or `a < 0`, is a right-half-plane root of `B`. -/
@[tmio T, powerlib_foundation] theorem exists_root_re_pos_of_extra_pole {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    {B : Matrix κ κ ℝ} {a : ℝ}
    (h : ∀ s : ℂ, (characteristicMatrix B s).det = (characteristicMatrix A s).det * (s + a))
    (hu : (∃ s : ℂ, (characteristicMatrix A s).det = 0 ∧ 0 < s.re) ∨ a < 0) :
    ∃ s : ℂ, (characteristicMatrix B s).det = 0 ∧ 0 < s.re := by
  rcases hu with ⟨s, hs, hre⟩ | ha
  · exact ⟨s, by rw [h, hs, zero_mul], hre⟩
  · exact ⟨-a, by rw [h]; simp, by simpa using ha⟩

/-- A root of the characteristic polynomial is an eigenvalue. -/
@[tmio T, powerlib_foundation] theorem exists_eigenvector_of_root {A : Matrix (Fin n) (Fin n) ℝ} {s : ℂ}
    (h : (characteristicMatrix A s).det = 0) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = s • v :=
  (det_characteristicMatrix_eq_zero_iff_exists_eigenpair A s).mp h

/-- A root of the characteristic polynomial in the open right half plane gives instability. -/
@[tmio T, powerlib_foundation] theorem unstable_of_root {A : Matrix (Fin n) (Fin n) ℝ}
    (e : EuclideanSpace ℝ (Fin n)) {s : ℂ} (h : (characteristicMatrix A s).det = 0)
    (hs : 0 < s.re) : Unstable (affineLinearVectorField A e) e := by
  obtain ⟨v, hv, heig⟩ := exists_eigenvector_of_root h
  exact unstable_of_eigenvalue e hv heig hs

/-- The transfer function from port input to port output. -/
def transfer (M : Plant n p) (s : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  complexify M.C * (characteristicMatrix M.A s)⁻¹ * complexify M.B + complexify M.D

/-- The same formula for state-space matrices on an arbitrary finite state index, as produced by
block constructions. -/
def transferOf {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B : Matrix ι (Fin p) ℝ) (C : Matrix (Fin p) ι ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (s : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  complexify C * (characteristicMatrix A s)⁻¹ * complexify B + complexify D

@[tmio T, powerlib_foundation] theorem transfer_eq_transferOf (M : Plant n p) (s : ℂ) :
    transfer M s = transferOf M.A M.B M.C M.D s := rfl

/-- The transfer matrix through the adjugate: `G(s) = det(sI − A)⁻¹ C adj(sI − A) B + D`, on an
arbitrary finite state index. -/
@[tmio T, powerlib_foundation] theorem transferOf_eq_adjugate {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix ι (Fin p) ℝ) (C : Matrix (Fin p) ι ℝ)
    (D : Matrix (Fin p) (Fin p) ℝ) (s : ℂ) :
    transferOf A B C D s = ((characteristicMatrix A s).det)⁻¹ •
      (complexify C * (characteristicMatrix A s).adjugate * complexify B) + complexify D := by
  rw [transferOf, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul]

@[tmio T, powerlib_foundation] theorem characteristicMatrix_reindex {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) (s : ℂ) :
    characteristicMatrix (A.reindex e e) s = (characteristicMatrix A s).reindex e e := by
  ext i j
  simp [characteristicMatrix, Matrix.one_apply]

/-- Pole stability does not depend on the labelling of the states. -/
@[tmio T, powerlib_foundation] theorem spectrallyStable_reindex {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) :
    SpectrallyStable (A.reindex e e) ↔ SpectrallyStable A := by
  simp only [SpectrallyStable, characteristicMatrix_reindex, Matrix.det_reindex_self]

/-- Relabelling the states does not change the transfer function. -/
@[tmio T, powerlib_foundation] theorem transferOf_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) (B : Matrix ι (Fin p) ℝ)
    (C : Matrix (Fin p) ι ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (s : ℂ) :
    transferOf (A.reindex e e) (B.reindex e (Equiv.refl _)) (C.reindex (Equiv.refl _) e) D s =
      transferOf A B C D s := by
  unfold transferOf
  rw [characteristicMatrix_reindex, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply, complexify, ← Matrix.submatrix_map]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp

/-! ## Coordinate changes -/

@[tmio T, powerlib_foundation] theorem complexify_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℝ)
    (N : Matrix b c ℝ) : complexify (M * N) = complexify M * complexify N :=
  Matrix.map_mul

@[tmio T, powerlib_foundation] theorem complexify_neg {a b : Type*} (M : Matrix a b ℝ) :
    complexify (-M) = -complexify M :=
  Matrix.map_neg _ (fun x => map_neg _ x) M

@[tmio T, powerlib_foundation] theorem complexify_sub {a b : Type*} (M N : Matrix a b ℝ) :
    complexify (M - N) = complexify M - complexify N :=
  Matrix.map_sub _ (fun x y => map_sub _ x y) M N

@[tmio T, powerlib_foundation] theorem complexify_smul {a b : Type*} (s : ℝ) (M : Matrix a b ℝ) :
    complexify (s • M) = (s : ℂ) • complexify M := by
  ext i j; simp

@[tmio T, simp, powerlib_foundation] theorem complexify_zero {a b : Type*} :
    complexify (0 : Matrix a b ℝ) = 0 :=
  Matrix.map_zero _ (map_zero _)

@[tmio T, powerlib_foundation] theorem complexify_fromRows {a b c : Type*} (M₁ : Matrix a c ℝ)
    (M₂ : Matrix b c ℝ) : complexify (fromRows M₁ M₂) = fromRows (complexify M₁) (complexify M₂) :=
  fromRows_map _ _ _

@[tmio T, powerlib_foundation] theorem complexify_fromCols {a b c : Type*} (M₁ : Matrix c a ℝ)
    (M₂ : Matrix c b ℝ) : complexify (fromCols M₁ M₂) = fromCols (complexify M₁) (complexify M₂) :=
  fromCols_map _ _ _

@[tmio T, powerlib_foundation] theorem complexify_fromBlocks {a b c d : Type*} (A : Matrix c a ℝ)
    (B : Matrix c b ℝ) (C : Matrix d a ℝ) (D : Matrix d b ℝ) :
    complexify (fromBlocks A B C D) =
      fromBlocks (complexify A) (complexify B) (complexify C) (complexify D) :=
  Matrix.fromBlocks_map _ _ _ _ _

@[tmio T, powerlib_foundation] theorem complexify_mul_eq_one {a b : Type*} [Fintype b] [DecidableEq a]
    {T : Matrix a b ℝ} {S : Matrix b a ℝ} (h : T * S = 1) : complexify T * complexify S = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- A real matrix commutes with the real part of a complex vector. -/
@[tmio T, powerlib_foundation] theorem complexify_mulVec_re {a b : Type*} [Fintype b]
    (M : Matrix a b ℝ) (v : b → ℂ) :
    (fun i => ((complexify M *ᵥ v) i).re) = M *ᵥ fun i => (v i).re := by
  funext i
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

/-- A real matrix commutes with the imaginary part of a complex vector. -/
@[tmio T, powerlib_foundation] theorem complexify_mulVec_im {a b : Type*} [Fintype b]
    (M : Matrix a b ℝ) (v : b → ℂ) :
    (fun i => ((complexify M *ᵥ v) i).im) = M *ᵥ fun i => (v i).im := by
  funext i
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

/-- A real vector is fixed by `star` after complexification. -/
@[tmio T, powerlib_foundation] theorem star_ofReal_comp {a : Type*} (x : a → ℝ) :
    star (Complex.ofReal ∘ x) = Complex.ofReal ∘ x := by
  funext i
  simp

/-- The complexified real form `xᵀ M y`. -/
@[tmio T, powerlib_foundation] theorem ofReal_form {a : Type*} [Fintype a] (M : Matrix a a ℝ)
    (x y : a → ℝ) :
    (Complex.ofReal ∘ x) ⬝ᵥ (complexify M *ᵥ (Complex.ofReal ∘ y)) =
      ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
  rw [show ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) = Complex.ofRealHom (x ⬝ᵥ (M *ᵥ y)) from rfl,
    RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec Complex.ofRealHom M y i).symm

/-- A real unit vector is a complex unit vector. -/
@[tmio T, powerlib_foundation] theorem star_ofReal_dot {a : Type*} [Fintype a] {x : a → ℝ}
    (hx : x ⬝ᵥ x = 1) : star (Complex.ofReal ∘ x) ⬝ᵥ (Complex.ofReal ∘ x) = 1 := by
  rw [star_ofReal_comp, show (Complex.ofReal ∘ x) ⬝ᵥ (Complex.ofReal ∘ x) =
    Complex.ofRealHom (x ⬝ᵥ x) from (RingHom.map_dotProduct Complex.ofRealHom x x).symm, hx,
    map_one]

@[tmio T, powerlib_foundation] theorem inv_conj {n' : ℕ} {T : Matrix (Fin n') (Fin n) ℂ}
    {S : Matrix (Fin n) (Fin n') ℂ} (hTS : T * S = 1) (hST : S * T = 1)
    (N : Matrix (Fin n) (Fin n) ℂ) : (T * N * S)⁻¹ = T * N⁻¹ * S := by
  by_cases h : IsUnit N.det
  · apply Matrix.inv_eq_right_inv
    calc T * N * S * (T * N⁻¹ * S) = T * (N * (S * T) * N⁻¹) * S := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hST, Matrix.mul_one, Matrix.mul_nonsing_inv _ h, Matrix.mul_one, hTS]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [Matrix.det_conj_of_mul_eq_one hTS hST]),
      Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero, Matrix.zero_mul]

/-- A coordinate change `T A S` with `T S = 1` conjugates the characteristic matrix, on any finite
state indices (`T` and `S` may be rectangular). -/
@[tmio T, powerlib_foundation] theorem characteristicMatrix_conj {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {T : Matrix κ ι ℝ} {S : Matrix ι κ ℝ}
    (hTS : T * S = 1) (A : Matrix ι ι ℝ) (s : ℂ) :
    characteristicMatrix (T * A * S) s =
      complexify T * characteristicMatrix A s * complexify S := by
  simp only [characteristicMatrix, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, complexify_mul_eq_one hTS]

/-- The state coordinate change `x' = T x`, with inverse `x = S x'`. -/
def Plant.changeCoordinates {n' : ℕ} (T : Matrix (Fin n') (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n') ℝ) (M : Plant n p) : Plant n' p :=
  ⟨T * M.A * S, T * M.B, M.C * S, M.D⟩

/-- A coordinate change preserves the spectrum. -/
@[tmio T, powerlib_foundation] theorem isHurwitz_conj {n' : ℕ} {T : Matrix (Fin n') (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n') ℝ} (hTS : T * S = 1) (hST : S * T = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : IsHurwitz (T * A * S) ↔ IsHurwitz A := by
  rw [← spectrallyStable_iff_isHurwitz, ← spectrallyStable_iff_isHurwitz]
  simp only [SpectrallyStable, characteristicMatrix_conj hTS,
    Matrix.det_conj_of_mul_eq_one (complexify_mul_eq_one hTS) (complexify_mul_eq_one hST)]

/-- A coordinate change preserves the transfer function. -/
@[tmio T, powerlib_foundation] theorem transfer_changeCoordinates {n' : ℕ}
    {T : Matrix (Fin n') (Fin n) ℝ} {S : Matrix (Fin n) (Fin n') ℝ} (hTS : T * S = 1)
    (hST : S * T = 1) (M : Plant n p) (s : ℂ) :
    transfer (M.changeCoordinates T S) s = transfer M s := by
  simp only [transfer, Plant.changeCoordinates]
  rw [characteristicMatrix_conj hTS,
    inv_conj (complexify_mul_eq_one hTS) (complexify_mul_eq_one hST), complexify_mul,
    complexify_mul]
  congr 1
  calc complexify M.C * complexify S * (complexify T * (characteristicMatrix M.A s)⁻¹ *
        complexify S) * (complexify T * complexify M.B)
      = complexify M.C * (complexify S * complexify T) * (characteristicMatrix M.A s)⁻¹ *
          (complexify S * complexify T) * complexify M.B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [complexify_mul_eq_one hST, Matrix.mul_one, Matrix.mul_one]

/-! ## Similar plants -/

/-- Two plants are similar when a state coordinate change carries one into the other. -/
def Similar {n' : ℕ} (m : Plant n p) (m' : Plant n' p) : Prop :=
  ∃ (T : Matrix (Fin n') (Fin n) ℝ) (S : Matrix (Fin n) (Fin n') ℝ), T * S = 1 ∧ S * T = 1 ∧
    m' = m.changeCoordinates T S

@[tmio T, powerlib_foundation] theorem Plant.changeCoordinates_changeCoordinates {n' n'' : ℕ}
    (M : Plant n p) (T : Matrix (Fin n') (Fin n) ℝ) (S : Matrix (Fin n) (Fin n') ℝ)
    (T' : Matrix (Fin n'') (Fin n') ℝ) (S' : Matrix (Fin n') (Fin n'') ℝ) :
    (M.changeCoordinates T S).changeCoordinates T' S' = M.changeCoordinates (T' * T) (S * S') := by
  ext : 1 <;> simp only [Plant.changeCoordinates, Matrix.mul_assoc]

@[tmio T, powerlib_foundation] theorem Plant.changeCoordinates_one (M : Plant n p) :
    M.changeCoordinates 1 1 = M := by
  ext : 1 <;> simp [Plant.changeCoordinates]

@[tmio T, powerlib_foundation] theorem Similar.refl (m : Plant n p) : Similar m m :=
  ⟨1, 1, Matrix.mul_one 1, Matrix.mul_one 1, m.changeCoordinates_one.symm⟩

@[tmio T, powerlib_foundation] theorem Similar.symm {n' : ℕ} {m : Plant n p} {m' : Plant n' p}
    (h : Similar m m') : Similar m' m := by
  obtain ⟨T, S, hTS, hST, rfl⟩ := h
  exact ⟨S, T, hST, hTS, by rw [Plant.changeCoordinates_changeCoordinates, hST,
    Plant.changeCoordinates_one]⟩

@[tmio T, powerlib_foundation] theorem Similar.trans {n' n'' : ℕ} {m : Plant n p} {m' : Plant n' p}
    {m'' : Plant n'' p} (h : Similar m m') (h' : Similar m' m'') : Similar m m'' := by
  obtain ⟨T, S, hTS, hST, rfl⟩ := h
  obtain ⟨T', S', hTS', hST', rfl⟩ := h'
  refine ⟨T' * T, S * S', ?_, ?_, Plant.changeCoordinates_changeCoordinates _ _ _ _ _⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hTS, Matrix.one_mul, hTS']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S', hST', Matrix.one_mul, hST]

@[tmio T, powerlib_foundation] theorem Similar.transfer_eq {n' : ℕ} {m : Plant n p} {m' : Plant n' p}
    (h : Similar m m') (s : ℂ) : transfer m' s = transfer m s := by
  obtain ⟨T, S, hTS, hST, rfl⟩ := h
  exact transfer_changeCoordinates hTS hST m s

/-- Similar plants have the same spectrum. -/
@[tmio T, powerlib_foundation] theorem Similar.isHurwitz_iff {n' : ℕ} {m : Plant n p} {m' : Plant n' p}
    (h : Similar m m') : IsHurwitz m'.A ↔ IsHurwitz m.A := by
  obtain ⟨T, S, hTS, hST, rfl⟩ := h
  exact isHurwitz_conj hTS hST m.A

/-- A coordinate change, as an equivalence of plants. -/
def Plant.similarity (T S : Matrix (Fin n) (Fin n) ℝ) (hTS : T * S = 1) (hST : S * T = 1) :
    Plant n p ≃ Plant n p where
  toFun := Plant.changeCoordinates T S
  invFun := Plant.changeCoordinates S T
  left_inv M := by
    ext : 1
    · show S * (T * M.A * S) * T = M.A
      calc S * (T * M.A * S) * T = (S * T) * M.A * (S * T) := by simp only [Matrix.mul_assoc]
        _ = M.A := by rw [hST, Matrix.one_mul, Matrix.mul_one]
    · show S * (T * M.B) = M.B
      rw [← Matrix.mul_assoc, hST, Matrix.one_mul]
    · show M.C * S * T = M.C
      rw [Matrix.mul_assoc, hST, Matrix.mul_one]
    · rfl
  right_inv M := by
    ext : 1
    · show T * (S * M.A * T) * S = M.A
      calc T * (S * M.A * T) * S = (T * S) * M.A * (T * S) := by simp only [Matrix.mul_assoc]
        _ = M.A := by rw [hTS, Matrix.one_mul, Matrix.mul_one]
    · show T * (S * M.B) = M.B
      rw [← Matrix.mul_assoc, hTS, Matrix.one_mul]
    · show M.C * T * S = M.C
      rw [Matrix.mul_assoc, hTS, Matrix.mul_one]
    · rfl

/-! ## The transfer function is an observation -/

/-- An unstable hidden mode. -/
def hiddenMode : Plant 1 1 := ⟨!![1], 0, 0, 0⟩

/-- A stable mode with the same (zero) transfer function. -/
def quietMode : Plant 1 1 := ⟨!![-1], 0, 0, 0⟩

/-- The transfer function does not determine stability. -/
@[tmio T, powerlib_foundation] theorem transfer_not_determines_stability :
    transfer hiddenMode = transfer quietMode ∧ IsHurwitz quietMode.A ∧
      ¬ IsHurwitz hiddenMode.A := by
  refine ⟨by funext s; simp [transfer, hiddenMode, quietMode], ?_, ?_⟩
  · rw [← spectrallyStable_iff_isHurwitz]
    intro s hs
    simp [characteristicMatrix, quietMode, Matrix.det_unique] at hs
    have : s = -1 := by linear_combination hs
    rw [this]
    norm_num
  · rw [← spectrallyStable_iff_isHurwitz]
    intro h
    have := h 1 (by simp [characteristicMatrix, hiddenMode, Matrix.det_unique])
    norm_num at this

end powerlib.Linear
