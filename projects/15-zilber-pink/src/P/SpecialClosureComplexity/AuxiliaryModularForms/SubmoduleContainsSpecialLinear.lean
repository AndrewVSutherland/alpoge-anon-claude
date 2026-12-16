import P.SpecialClosureComplexity.AuxiliaryModularForms.SubmoduleContainsSpecialLinear2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory ReplaceNormAddLeOfLeTheory Matrix
variable (S : EvenAevalIdentityValuationData)
structure MoreCondition {D D' : Dt} (𝒰 : Set (CoeffConstantZeroCondition D'.n)) (R : ℕ) (α : SpecialClosureComplexity.submoduleInProof_31 D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.SubmoduleForAllDataCondition D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.MatrixSubmoduleCondition U₀ N) ∧ ∀ γ ∈ D'.subMembership 3,
    D'.Sub (U₀.map (algebraMapIffMul γ).mulVecLin) → AdelicGaloisAction.SubmoduleSpanCondition (U₀.map (algebraMapIffMul γ).mulVecLin) (R * R ^ 2) → U₀.map (algebraMapIffMul γ).mulVecLin ∈ 𝒰
  totalDegreeEqElim : SizedSubringUnivDescPochhammerClass D' R ∧ SubgroupZModMemPtsCondition D' R
  ht : IsUltrametricDistFderivIdentity R (subalgebraInProof_118 S D D' α) ∧ IsUltrametricDistFderivIdentity R (evalGtSubmoduleCondition S D')
def SubmoduleContainsSpecialLinear_5 : Prop := ∀ (D : Dt) R R' (ι : Type) [Fintype ι] (E : ι → Dt) (α : ∀ j, SpecialClosureComplexity.submoduleInProof_31 D (E j)) (β : ∀ j, SpecialClosureComplexity.submoduleInProof_31 (E j) D) (𝒰 : ∀ j, Set (CoeffConstantZeroCondition (E j).n)),
  ContainsSpecialLinearImpl R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, MoreCondition S (𝒰 j) R (α j) ∧ subalgebraInProof_3 R (β j) ∧ ∀ W ∈ 𝒰 j, IsUltrametricDistFderivIdentity R' (IntermediateFieldAdjoinCondition_10 S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    IsUltrametricDistFderivIdentity R' (submoduleSubalgebra S (E j) (E j') W W')) → (∀ U y, PureShimura.E.PushLamCondition D U y → Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → IsUltrametricDistFderivIdentity (A 99 R') (subalgebraInProof_47 S D)
end PureShimuraBounds.NumberFieldFullCondition
