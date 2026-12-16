import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas3
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProjectiveVarietiesCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.CommuteCondition
import Mathlib

open Module
namespace ThetaConstants.JzImpl

structure LtImpl {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end ThetaConstants.JzImpl
