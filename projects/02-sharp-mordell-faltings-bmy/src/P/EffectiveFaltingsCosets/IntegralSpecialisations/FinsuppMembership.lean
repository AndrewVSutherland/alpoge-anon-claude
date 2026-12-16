module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition

def finsuppMembership {k E C : Type} [Field k] [Field E] [Field C] [Algebra k C] [Algebra E C] {p q N r : ℕ} (θ : k)
    (lam : Fin p × Fin q → E) (y : Fin N × Fin (r + 1) → C) :
    Option ((Fin p × Fin q) ⊕ (Fin N × Fin (r + 1))) → C :=
  fun i => i.elim (algebraMap k C θ) (Sum.elim (fun i => algebraMap E C (lam i)) y)

end Corollaries.LogCotangent.GPointConditionCondition
