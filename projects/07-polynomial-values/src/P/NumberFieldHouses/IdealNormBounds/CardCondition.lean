module
public import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open Arithmetic

def CardCondition_11 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q

theorem cardCondition_43 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) : CardCondition_11 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Impl
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Impl
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end Arithmetic.WittVectorMethod.Core
