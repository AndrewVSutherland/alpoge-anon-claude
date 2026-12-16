module
public import P.EffectiveHeightBounds.KappaConstants.FinitePlaceNumberField

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem injectiveEquiv : NumberFieldCondition_21 := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end Arithmetic.Roth.Subspace
