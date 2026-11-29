{-# OPTIONS --cubical --safe --guardedness #-}
module theorem.PowerSystem.Synchronous.FluxDecayPumped where
-- Lean modules: theorem.PowerSystem.Synchronous.FluxDecayPumped

-- Scaffold of the connection of the pumped flux-decay machine with the flux-decay family
-- (`Synchronous.FluxDecayPumped.family` of `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean`
-- and `Synchronous.FluxDecay.family` of `theorem/PowerSystem/Synchronous/FluxDecay.lean`). A pumped
-- machine is a flux-decay machine whose synchronizing coefficient is pumped,
-- `K₁(t) = K₁ + κ cos Ωt`; the pumped family reads it through its monodromy matrix over one pump
-- period (`Periodic.floquetFamily`: the map of `Φ(2π/Ω, 0)` with step length `2π/Ω`), the
-- flux-decay family reads a machine through its constant state matrix. The two families are not a
-- reading of one another: their systems are of different kinds (discrete and continuous), and
-- their sentences agree only where the pump does not act or where the parametric threshold says
-- so. The connection has three parts.
-- (1) Without pump (`κ = 0`) the monodromy matrix is `e^{(2π/Ω)A}`, the exact sampling of the
-- unpumped plant over one period, so a pumped machine satisfies every sentence exactly when its
-- unpumped machine does (`sampling`; at `ε = 0` the members of the three distinguished limits
-- have no pump and their unpumped machine is the frozen machine, `zero-reading`).
-- (2) For the distinguished limits of the existing data models (weak coupling, driven field,
-- converse limit), with positive first-order damping and away from the doubly degenerate point,
-- the pumped member at small `ε` satisfies the attractive sentences exactly on the stable side of
-- the 2:1 threshold decided at first, second and third order (`pumped-verdict`), and is unstable
-- on its unstable side (`pumped-unstable`), while the unpumped (averaged) member and the frozen
-- members at every time satisfy them (`unpumped-verdict`, `frozen-verdict`). The unpumped member
-- is the averaged one: the average of the pumped state matrix over one period is the unpumped
-- state matrix (`Synchronous.FluxDecayPumped.Model.average_stateMatrix`).
-- (3) Hence agreement of the pumped verdict with the unpumped and with the frozen verdict is
-- exactly the stable side of the threshold (`agreement`), and on the unstable side the small-signal
-- verdicts of the frozen and the averaged machine are attractive while the pumped machine is
-- unstable (`tongue`).
-- Lean: `sampling` is `Synchronous.FluxDecayPumped.mem_den_iff_unpumped` (from
-- `Periodic.floquetFamily_system_eq_sampled` and `LTI.sampled_reading`); `zero-reading` is
-- `Synchronous.FluxDecayPumped.weakPumped_zero_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.drivenPumped_zero_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.conversePumped_zero_mem_den_iff` (`zero-unpumped`, `zero-frozen`
-- are steps of their proofs); `pumped-verdict` is `Synchronous.FluxDecayPumped.weak_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.driven_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.converse_mem_den_iff` (from
-- `FluxDecayParametric.Weak.firstOrder_stable`, `FluxDecayParametric.Weak.secondOrder_boundary`,
-- `FluxDecayThirdOrder.weak_thirdOrder_boundary` and their driven and converse counterparts,
-- through `Periodic.floquet_den`); `pumped-unstable` is
-- `Synchronous.FluxDecayPumped.weak_mem_den_unstable`,
-- `Synchronous.FluxDecayPumped.driven_mem_den_unstable`,
-- `Synchronous.FluxDecayPumped.converse_mem_den_unstable` (through
-- `Periodic.floquet_mem_den_unstable`); `unpumped-verdict` is
-- `Synchronous.FluxDecay.weakUnpumped_mem_den_iff`,
-- `Synchronous.FluxDecay.drivenUnpumped_mem_den_iff`,
-- `Synchronous.FluxDecay.converseUnpumped_mem_den_iff`; `frozen-verdict` is
-- `Synchronous.FluxDecayPumped.weak_frozen_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.driven_frozen_mem_den_iff`,
-- `Synchronous.FluxDecayPumped.converse_frozen_mem_den_iff`; `agreement` is
-- `Synchronous.FluxDecayPumped.weak_agrees_iff`, `Synchronous.FluxDecayPumped.driven_agrees_iff`,
-- `Synchronous.FluxDecayPumped.converse_agrees_iff`; `tongue` is
-- `Synchronous.FluxDecayPumped.weak_tongue`, `Synchronous.FluxDecayPumped.driven_tongue`,
-- `Synchronous.FluxDecayPumped.converse_tongue`. The laws of the pumped family alone (soundness
-- `Synchronous.FluxDecayPumped.chain_le_semantics`, exactness of the attractive sentences
-- `Synchronous.FluxDecayPumped.exact_attractive`) are instances of the generic Floquet family
-- laws and take no part here. Nothing here is exported.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import theorem.Family.FamilyReading
open import theorem.Flow.FlowSemantics using (Scalars)

module _ (Sc : Scalars) where
  open Scalars Sc

  module Pumping (S : Semantics)
    -- Pumped machines and flux-decay machines.
    (Pumped FluxMachine : Type)
    -- The unpumped machine of a pumped machine, and its pump amplitude `κ`.
    (unpumped : Pumped → FluxMachine) (amplitude : Pumped → ℝ)
    where
    open Semantics S
    open Readings S

    module _
      -- The monodromy map of a pumped machine, the plant of a flux-decay machine.
      (pumpedSystem : Pumped → System) (fluxSystem : FluxMachine → System)
      -- The requirement languages: Schur stability and a Floquet multiplier outside the unit
      -- circle; the Routh–Hurwitz conditions, their strict violation and a spectral margin.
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

      -- What Lean proves of the machines without pump: exact sampling over one pump period.
      record Sampling : Type where
        field
          sampling : (x : Pumped) → amplitude x ≡ 0r → (s : Sentence) →
            den pumped s x ↔ den flux s (unpumped x)

      module Levels (sm : Sampling)
        -- A distinguished limit of the existing data models: its pumped member at `ε`, its
        -- unpumped (averaged) member at `ε`, its frozen member at `ε` and time `t`.
        (Data Time : Type)
        (pumpedAt : Data → ℝ → Pumped) (unpumpedAt : Data → ℝ → FluxMachine)
        (frozenAt : Data → ℝ → Time → FluxMachine)
        -- "For all sufficiently small `ε > 0`", closed under conjunction and implication.
        (Small : (ℝ → Type) → Type)
        (small-both : {P Q : ℝ → Type} → Small P → Small Q → Small (λ ε → P ε × Q ε))
        (small-map : {P Q : ℝ → Type} → ((ε : ℝ) → P ε → Q ε) → Small P → Small Q)
        -- An attractive sentence, and instability.
        (attractive unstable : Sentence)
        -- Positive first-order damping, the exclusion of the doubly degenerate point, the stable
        -- and the unstable side of the 2:1 threshold (first, second and third order).
        (Damped Nondegenerate StableSide UnstableSide : Data → Type)
        where
        open Sampling sm

        -- What Lean proves of the distinguished limit.
        record Obligations : Type where
          field
            zero-unpumped : (f : Data) → amplitude (pumpedAt f 0r) ≡ 0r
            zero-frozen : (f : Data) (t : Time) → unpumped (pumpedAt f 0r) ≡ frozenAt f 0r t
            pumped-verdict : (f : Data) → Damped f → Nondegenerate f →
              Small (λ ε → den pumped attractive (pumpedAt f ε) ↔ StableSide f)
            pumped-unstable : (f : Data) → UnstableSide f →
              Small (λ ε → den pumped unstable (pumpedAt f ε))
            unpumped-verdict : (f : Data) → Damped f →
              Small (λ ε → den flux attractive (unpumpedAt f ε))
            frozen-verdict : (f : Data) → Damped f →
              Small (λ ε → (t : Time) → den flux attractive (frozenAt f ε t))

        module _ (ob : Obligations) where
          open Obligations ob

          -- At `ε = 0` the pumped member reads as the frozen member, on every sentence.
          zero-reading : (f : Data) (t : Time) (s : Sentence) →
            den pumped s (pumpedAt f 0r) ↔ den flux s (frozenAt f 0r t)
          zero-reading f t s =
            subst (λ y → den pumped s (pumpedAt f 0r) ↔ den flux s y) (zero-frozen f t)
              (sampling (pumpedAt f 0r) (zero-unpumped f) s)

          -- The three verdicts at one `ε`, combined.
          AgreeAt : Data → ℝ → Type
          AgreeAt f ε =
            ((den pumped attractive (pumpedAt f ε) ↔ den flux attractive (unpumpedAt f ε))
              ↔ StableSide f)
            × ((t : Time) →
              (den pumped attractive (pumpedAt f ε) ↔ den flux attractive (frozenAt f ε t))
                ↔ StableSide f)

          agree-step : (f : Data) (ε : ℝ) →
            (den pumped attractive (pumpedAt f ε) ↔ StableSide f)
              × (den flux attractive (unpumpedAt f ε)
                × ((t : Time) → den flux attractive (frozenAt f ε t))) →
            AgreeAt f ε
          agree-step f ε (pv , (uv , fv)) =
            ((λ ab → fst pv (snd ab uv)) , (λ c → (λ _ → uv) , (λ _ → snd pv c)))
            , λ t → (λ ab → fst pv (snd ab (fv t))) , (λ c → (λ _ → fv t) , (λ _ → snd pv c))

          -- Agreement of the pumped verdict with the averaged and the frozen ones is the stable
          -- side of the threshold.
          agreement : (f : Data) → Damped f → Nondegenerate f → Small (AgreeAt f)
          agreement f d n =
            small-map (agree-step f)
              (small-both (pumped-verdict f d n)
                (small-both (unpumped-verdict f d) (frozen-verdict f d)))

          -- On the unstable side the small-signal verdicts miss the parametric instability.
          tongue : (f : Data) → Damped f → UnstableSide f →
            Small (λ ε → den pumped unstable (pumpedAt f ε)
              × (den flux attractive (unpumpedAt f ε)
                × ((t : Time) → den flux attractive (frozenAt f ε t))))
          tongue f d u =
            small-both (pumped-unstable f u)
              (small-both (unpumped-verdict f d) (frozen-verdict f d))
