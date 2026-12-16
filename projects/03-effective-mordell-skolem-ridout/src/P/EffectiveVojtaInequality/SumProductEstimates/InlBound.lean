module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SumNbijMemProductTheory
open Finset
open scoped Classical

variable {Ω₁ Ω₂ carrierInProof_26 γ : Type}

def inlBound_2 (x : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26)) : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem inlBoundEqX (x : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26)) : inlBound_2 (inlBound_2 x) = x := rfl

theorem matrixIdentity_608 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierInProof_26) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × carrierInProof_26) × (Ω₁ × Ω₂ × carrierInProof_26) → Prop) :
    ((matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1)).arithmeticOrder (fun x => E (inlBound_2 x)) =
      ((matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).mvPolynomialIffAeval_2 fun ω => W (ω.1, ω.2.1)).arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
  refine sum_nbij' inlBound_2 inlBound_2 ?_ ?_ (fun x _ => inlBoundEqX x) (fun x _ => inlBoundEqX x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, matrixInProof_18.iocLeB, inlBound_2] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, matrixInProof_18.iocLeB, inlBound_2] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [inlBound_2, matrixInProof_18.iocLeB, hx.1.2]

end Corollaries.SumProduct.SumNbijMemProductTheory
