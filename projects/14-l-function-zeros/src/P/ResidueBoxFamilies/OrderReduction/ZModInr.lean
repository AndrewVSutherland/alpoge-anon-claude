module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory

variable {σ : Type}

def zMod_192 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def zMod_174 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

end ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory
