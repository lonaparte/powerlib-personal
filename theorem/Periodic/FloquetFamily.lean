import theorem.Map.LinearReading
import theorem.LTI.ExactSampling
import theorem.Periodic.Floquet
import theorem.Periodic.LTI
import theorem.Spectral.Local

/-! # Periodic linear systems as a model family: the Floquet reading (foundation)

A periodic linear system `ẋ = A(t) x` with period `T` is read stroboscopically, at the instants
`t = kT`: as the discrete system `x_{k+1} = M x_k` of its monodromy matrix `M = Φ(T, 0)`
(`Periodic.monodromy`) with step length `T` — the reading of the switched systems of
`theorem/Averaging/SwitchedFamily.lean` through their period maps, and of exact sampling
(`theorem/LTI/ExactSampling.lean`) through `e^{TA}`. The map semantics of `theorem/Map/Defs.lean`
decides every sentence; no other notion of behaviour is introduced. The attractive sentences and
sampled contraction denote the members whose monodromy matrix is Schur stable, whatever the period
(`Family.IsAutonomousMap.den_schurStable`); a Floquet multiplier outside the unit circle gives
instability (`Map.unstable_op_of_eigenvalue`). The requirement language is that of
`Spectral.Requirement`: `stable` is Schur stability of the monodromy matrix (every Floquet
multiplier inside the unit circle), `unstable` a Floquet multiplier outside it
(`Periodic.FloquetUnstable`).

Scope.
* Generic: an arbitrary type `X` of complete systems, a matrix-valued function `A x : ℝ → ℝⁿˣⁿ`
  and a period `T x` for each; no continuity or periodicity is assumed by the reading (a model
  family supplies them for its own Floquet statements: for continuous `T`-periodic `A`, a Schur
  monodromy gives uniform exponential decay of `Φ(t, s)`,
  `Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one`). Discrete time, step length
  `T x`, no ports; the behaviour between the instants `kT` is not read.
* A member with a constant state matrix `B` and period `T > 0` is the exact sampling of the
  continuous model `ẋ = Bx` with period `T` (`floquetFamily_system_eq_sampled`), so it satisfies
  a sentence exactly when the linear flow of `B` does (`LTI.sampled_reading`).

Source: the map semantics (`theorem/Map/Defs.lean`), `theorem/Map/LinearReading.lean`
(`Family.IsAutonomousMap.den_schurStable`, `Map.unstable_op_of_eigenvalue`), Floquet theory
(`theorem/Periodic/Floquet.lean`, `theorem/Periodic/Transition.lean`: the monodromy matrix and
its multipliers; `theorem/Periodic/LTI.lean`: `Periodic.monodromy_const`), the translation table
`Spectral.table` (`theorem/Spectral/Local.lean`); work-sync `theory/T-harmonic-linearization.md`
§1.6 (`|ρᵢ| < 1` as the stability criterion of a periodic linear system).

Results.
* `floquetTranslate`, `floquetFamily`, `floquetFamily_isAutonomousMap`.
* `not_schurStable_of_floquetUnstable` — a multiplier outside the unit circle excludes Schur
  stability; `floquetFamily_system_eq_sampled` — a constant state matrix is exact sampling.

Family and connection conclusions.
* `Periodic.floquetFamily A T : Family X Spectral.Requirement n 0`: every complete system read as
  the map of its monodromy matrix with step length its period. The translation: Lyapunov
  stability, the attractive sentences and sampled contraction to `stable`, instability to
  `unstable`, passivity and the envelope sentences to nothing (a map without ports is passive and
  is read without an envelope), decay rates and conservation to the whole (inconsistent)
  language: unavailable coverage.
* `floquet_den` (the attractive sentences and sampled contraction denote the Schur members),
  `floquet_mem_den_unstable`, `floquet_not_mem_den_of_floquetUnstable`;
  `floquet_chain_le_semantics` (every translation is sound), `floquet_exact` (the attractive
  sentences and sampled contraction are translated exactly), `floquet_exact_passive`,
  `floquet_exact_envelope`. Lyapunov stability and instability are translated soundly only:
  multipliers on the unit circle are not decided by the two requirements; the semantics itself is
  decided by the multipliers (`Periodic.floquet_den_lyapunovStable`,
  `Periodic.floquet_den_unstable` in `theorem/Periodic/FloquetLyapunov.lean`).
-/

noncomputable section

namespace powerlib.Periodic

open Matrix TMIO

variable {X : Type*} {n : ℕ}

/-- The translation of a Floquet family (`Spectral.table`): Lyapunov stability, the attractive
sentences and sampled contraction to `stable`, instability to `unstable`, passivity and the
envelope sentences to nothing, decay rates and conservation to the whole language. -/
def floquetTranslate : Sentence → Set Spectral.Requirement :=
  Spectral.table {.stable} {.stable} {.stable} {.unstable} Set.univ ∅ (fun _ => Set.univ) ∅

/-- A Floquet family: every complete system `x` is the periodic linear system `ẋ = A x t x` with
period `T x`, read as the map of its monodromy matrix `Φ(T x, 0)` with step length `T x`;
`stable` is a Schur monodromy matrix, `unstable` a Floquet multiplier outside the unit circle. -/
def floquetFamily (A : X → ℝ → Matrix (Fin n) (Fin n) ℝ) (T : X → ℝ) :
    Family X Spectral.Requirement n 0 :=
  ⟨fun x => .discrete (Map.System.autonomous (T x) (Linear.op (monodromy (A x) (T x) 0))),
    Spectral.Meets (fun x => LTI.SchurStable (monodromy (A x) (T x) 0))
      (fun x => FloquetUnstable (A x) (T x)),
    floquetTranslate⟩

@[tmio M, powerlib_foundation] theorem floquetFamily_isAutonomousMap
    (A : X → ℝ → Matrix (Fin n) (Fin n) ℝ) (T : X → ℝ) :
    (floquetFamily A T).IsAutonomousMap T fun x => Linear.op (monodromy (A x) (T x) 0) :=
  fun _ => rfl

/-- A Floquet multiplier outside the unit circle excludes Schur stability: it is an eigenvalue of
the complexified monodromy matrix. -/
@[tmio T, powerlib_foundation] theorem not_schurStable_of_floquetUnstable
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} (h : FloquetUnstable B τ) :
    ¬ LTI.SchurStable (monodromy B τ 0) := by
  intro hs
  obtain ⟨ρ, hρ, h1⟩ := h
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hρ
  exact absurd (hs ρ v hv hMv) (not_lt.mpr h1.le)

/-- A member with the constant state matrix `B` and a positive period is the exact sampling of the
continuous model `ẋ = Bx` with that period: its monodromy matrix is `e^{TB}`
(`Periodic.monodromy_const`). -/
@[tmio M, powerlib_foundation] theorem floquetFamily_system_eq_sampled
    (A : X → ℝ → Matrix (Fin n) (Fin n) ℝ) (T : X → ℝ) {x : X} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A x = fun _ => B) (hT : 0 < T x) :
    (floquetFamily A T).system x = LTI.sampledFamily.system ⟨⟨B⟩, T x, hT⟩ := by
  change Behaviour.discrete (Map.System.autonomous (T x) (Linear.op (monodromy (A x) (T x) 0))) =
    .discrete (Map.System.autonomous (T x) (Linear.op (NormedSpace.exp (T x • B))))
  rw [hA, monodromy_const B hT.le]

variable {A : X → ℝ → Matrix (Fin n) (Fin n) ℝ} {T : X → ℝ}

/-- **The attractive sentences of a Floquet family.** Every attractive sentence and sampled
contraction denotes the members whose monodromy matrix is Schur stable, whatever their periods. -/
@[tmio TM, powerlib_foundation] theorem floquet_den {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% ((floquetFamily A T).den (.flow P) =
      {x | LTI.SchurStable (monodromy (A x) (T x) 0)}) :=
  (floquetFamily_isAutonomousMap A T).den_schurStable (Φ := fun x => monodromy (A x) (T x) 0) hP

/-- A Floquet multiplier outside the unit circle makes a member unstable. -/
@[tmio TM, powerlib_foundation] theorem floquet_mem_den_unstable {x : X}
    (h : FloquetUnstable (A x) (T x)) :
    connection% (x ∈ (floquetFamily A T).den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨ρ, hρ, h1⟩ := h
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hρ
  exact (connection_proof% (floquetFamily_isAutonomousMap A T).mem_den_flow).mpr
    (Map.unstable_op_of_eigenvalue hv hMv h1)

/-- A Floquet multiplier outside the unit circle excludes every attractive sentence and sampled
contraction. -/
@[tmio TM, powerlib_foundation] theorem floquet_not_mem_den_of_floquetUnstable {x : X}
    (h : FloquetUnstable (A x) (T x)) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (x ∉ (floquetFamily A T).den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% floquet_den (A := A) (T := T) hP)]
  exact not_schurStable_of_floquetUnstable h

/-- The two requirements exclude each other: the whole language is inconsistent. -/
@[tmio T, powerlib_foundation] private theorem realize_univ :
    realize (floquetFamily A T).meets Set.univ = ∅ :=
  Spectral.realize_univ_eq_empty_of .stable .unstable fun _ h1 h2 =>
    not_schurStable_of_floquetUnstable h2 h1

/-- `stable` gives global exponential stability of the monodromy map. -/
@[tmio TM, powerlib_foundation] private theorem realize_stable_subset :
    realize (floquetFamily A T).meets {.stable} ⊆
      (floquetFamily A T).den (.flow .globallyExponentiallyStable) := by
  intro x hx
  rw [(connection_proof% floquet_den (A := A) (T := T) (P := .globallyExponentiallyStable)
    (Or.inl trivial))]
  exact (Spectral.mem_realize_singleton (meets := (floquetFamily A T).meets)).mp hx

/-- **Every translation of a Floquet family is sound.** A Schur monodromy matrix gives Lyapunov
stability, the attractive sentences and sampled contraction of the monodromy map; a Floquet
multiplier outside the unit circle gives instability; a map without ports is passive and is read
without an envelope; decay rates and conservation are translated into the inconsistent whole
language. -/
@[tmio TM, powerlib_foundation] theorem floquet_chain_le_semantics :
    connection% (∀ P, (floquetFamily A T).chain P ≤ (floquetFamily A T).semantics P) := by
  unfold powerlib.TMIO.Statement
  have hF := floquetFamily_isAutonomousMap A T
  have hu := Spectral.realize_univ_subset_of_eq_empty (realize_univ (A := A) (T := T))
  refine Spectral.chain_le_semantics_of_table (fun _ => rfl)
    (fun x hx => Spectral.den_locallyExponentiallyStable_subset_lyapunovStable
      (Spectral.den_globallyExponentiallyStable_subset_les (realize_stable_subset hx)))
    (fun x hx => Spectral.den_globallyExponentiallyStable_subset_les (realize_stable_subset hx))
    realize_stable_subset (fun _ => hu _)
    (fun x hx => floquet_mem_den_unstable
      ((Spectral.mem_realize_singleton (meets := (floquetFamily A T).meets)).mp hx))
    (hu _) (fun x _ => ?_) (fun E x _ => ?_)
  · rw [(connection_proof% hF.den_passive)]
    trivial
  · rw [(connection_proof% hF.den_envelope E)]
    trivial

/-- **The attractive sentences and sampled contraction are translated exactly**: into a Schur
stable monodromy matrix. -/
@[tmio TM, powerlib_foundation] theorem floquet_exact {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% ((floquetFamily A T).Exact (.flow P)) := by
  unfold powerlib.TMIO.Statement
  have ht : (floquetFamily A T).translate (.flow P) = {.stable} := by
    rcases hP with hP | rfl
    · cases P <;> first | rfl | exact absurd hP id
    · rfl
  change realize (floquetFamily A T).meets ((floquetFamily A T).translate (.flow P)) = _
  rw [ht, (connection_proof% floquet_den (A := A) (T := T) hP)]
  ext x
  exact Spectral.mem_realize_singleton (meets := (floquetFamily A T).meets)

/-- Passivity is translated exactly, into no requirement: every member is passive. -/
@[tmio TM, powerlib_foundation] theorem floquet_exact_passive :
    connection% ((floquetFamily A T).Exact .passive) :=
  Family.exact_of_translate_eq_empty rfl (floquetFamily_isAutonomousMap A T).den_passive

/-- The envelope sentences are translated exactly, into no requirement: every member satisfies
them. -/
@[tmio TM, powerlib_foundation] theorem floquet_exact_envelope (E : Envelope.Property) :
    connection% ((floquetFamily A T).Exact (.envelope E)) :=
  Family.exact_of_translate_eq_empty rfl ((floquetFamily_isAutonomousMap A T).den_envelope E)

end powerlib.Periodic
