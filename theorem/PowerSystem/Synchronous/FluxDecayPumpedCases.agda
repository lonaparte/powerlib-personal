{-# OPTIONS --cubical --safe --guardedness #-}
module theorem.PowerSystem.Synchronous.FluxDecayPumpedCases where
-- Lean modules: theorem.PowerSystem.Synchronous.FluxDecayPumpedCases

-- Scaffold of the connection of the pumped flux-decay machine with the flux-decay family at
-- negative first-order damping (`Synchronous.FluxDecayPumped.family` of
-- `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` and `Synchronous.FluxDecay.family` of
-- `theorem/PowerSystem/Synchronous/FluxDecay.lean`; Lean
-- `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean`). The connection of
-- `theorem/PowerSystem/Synchronous/FluxDecayPumped.agda` compares the levels with positive
-- first-order damping, where they disagree exactly inside the 2:1 tongue. With negative
-- first-order damping they agree: a distinguished limit of the data models whose first-order
-- damping is negative is unstable at every level, for every pump depth. The pumped member at
-- small `ε` has a Floquet multiplier outside the unit circle (`floquet-unstable`: the first-order
-- shift of the swing pair has positive real part, so the averaged slow flow has positive trace),
-- which places it in instability (`floquet-sound`); the unpumped (averaged) member and the frozen
-- members at every time have a negative Routh quantity (`routh-unpumped`, `routh-frozen`), which
-- places them in instability (`routh-sound`). Hence the three levels are unstable together
-- (`levels`).
-- Lean: `floquet-unstable` is `Synchronous.FluxDecayPumpedCases.weak_floquetUnstable_of_damping`,
-- `Synchronous.FluxDecayPumpedCases.driven_floquetUnstable_of_damping`,
-- `Synchronous.FluxDecayPumpedCases.converse_floquetUnstable_of_damping` (from
-- `NegativeDamping.physical_unstable_damping`); `floquet-sound` is
-- `Synchronous.FluxDecayPumped.mem_den_unstable`; `routh-unpumped` is a step of the proofs below
-- through `Synchronous.FluxDecay.weak_routhQuantity`, `Synchronous.FluxDecay.driven_routhQuantity`,
-- `Synchronous.FluxDecay.converse_routhQuantity`; `routh-frozen` is a step of the same proofs;
-- `routh-sound` is `Synchronous.FluxDecay.mem_den_unstable`; `levels` is
-- `Synchronous.FluxDecayPumpedCases.weak_negDamping_mem_den_unstable`,
-- `Synchronous.FluxDecayPumpedCases.driven_negDamping_mem_den_unstable`,
-- `Synchronous.FluxDecayPumpedCases.converse_negDamping_mem_den_unstable`. The statements of the
-- pumped family alone (the verdicts for every nonzero damping, the inexact instability
-- translation at the free rotor) involve one family and take no part here. Nothing here is
-- exported.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import theorem.Family.FamilyReading
open import theorem.Flow.FlowSemantics using (Scalars)

module _ (Sc : Scalars) where
  open Scalars Sc

  module AntiDamping (S : Semantics)
    -- Pumped machines and flux-decay machines.
    (Pumped FluxMachine : Type)
    where
    open Semantics S
    open Readings S

    module _
      -- The monodromy map of a pumped machine, the plant of a flux-decay machine.
      (pumpedSystem : Pumped → System) (fluxSystem : FluxMachine → System)
      -- The requirement languages (they take no part here).
      (Req FluxReq : Type) (meets : Pumped → Req → Type) (translate : Sentence → Req → Type)
      (fluxMeets : FluxMachine → FluxReq → Type) (fluxTranslate : Sentence → FluxReq → Type)
      where

      pumped flux : Family
      pumped = record
        { Model = Pumped ; Req = Req ; system = pumpedSystem ; meets = meets
        ; translate = translate }
      flux = record
        { Model = FluxMachine ; Req = FluxReq ; system = fluxSystem ; meets = fluxMeets
        ; translate = fluxTranslate }

      module Levels
        -- A distinguished limit of the existing data models: its pumped member at `ε`, its
        -- unpumped (averaged) member at `ε`, its frozen member at `ε` and time `t`.
        (Data Time : Type)
        (pumpedAt : Data → ℝ → Pumped) (unpumpedAt : Data → ℝ → FluxMachine)
        (frozenAt : Data → ℝ → Time → FluxMachine)
        -- "For all sufficiently small `ε > 0`", closed under conjunction and implication.
        (Small : (ℝ → Type) → Type)
        (small-both : {P Q : ℝ → Type} → Small P → Small Q → Small (λ ε → P ε × Q ε))
        (small-map : {P Q : ℝ → Type} → ((ε : ℝ) → P ε → Q ε) → Small P → Small Q)
        -- Instability.
        (unstable : Sentence)
        -- Negative first-order damping, a Floquet multiplier outside the unit circle, a negative
        -- Routh quantity.
        (AntiDamped : Data → Type) (FloquetUnstable : Pumped → Type)
        (RouthNegative : FluxMachine → Type)
        where

        -- What Lean proves of the distinguished limit.
        record Obligations : Type where
          field
            floquet-unstable : (f : Data) → AntiDamped f →
              Small (λ ε → FloquetUnstable (pumpedAt f ε))
            floquet-sound : (x : Pumped) → FloquetUnstable x → den pumped unstable x
            routh-unpumped : (f : Data) → AntiDamped f →
              Small (λ ε → RouthNegative (unpumpedAt f ε))
            routh-frozen : (f : Data) → AntiDamped f →
              Small (λ ε → (t : Time) → RouthNegative (frozenAt f ε t))
            routh-sound : (y : FluxMachine) → RouthNegative y → den flux unstable y

        module _ (ob : Obligations) where
          open Obligations ob

          -- The three levels at one `ε`, combined.
          UnstableAt : Data → ℝ → Type
          UnstableAt f ε = den pumped unstable (pumpedAt f ε)
            × (den flux unstable (unpumpedAt f ε)
              × ((t : Time) → den flux unstable (frozenAt f ε t)))

          levels-step : (f : Data) (ε : ℝ) →
            FloquetUnstable (pumpedAt f ε) × (RouthNegative (unpumpedAt f ε)
              × ((t : Time) → RouthNegative (frozenAt f ε t))) →
            UnstableAt f ε
          levels-step f ε (p , (u , r)) =
            floquet-sound (pumpedAt f ε) p
              , (routh-sound (unpumpedAt f ε) u , λ t → routh-sound (frozenAt f ε t) (r t))

          -- Negative first-order damping: every level is unstable.
          levels : (f : Data) → AntiDamped f → Small (UnstableAt f)
          levels f a =
            small-map (levels-step f)
              (small-both (floquet-unstable f a)
                (small-both (routh-unpumped f a) (routh-frozen f a)))
