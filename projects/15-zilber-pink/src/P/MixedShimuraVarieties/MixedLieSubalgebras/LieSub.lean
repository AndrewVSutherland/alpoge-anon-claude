import P.MixedShimuraVarieties.CutOutByForms.ElimRed

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
open PureShimuraBounds (ContainsSpecialLinearImpl IsAlgebraicSubringCondition ElimCardValuationSubringCondition mvPowerSeries_3)
open SiegelModularVarieties (IdealIndRenameBindData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubgroupZModSubringCondition : Prop := ∀ (D D' : Dt) R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → ∃ (E : Dt) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), AdelicGaloisAction.SubgroupZModCondition_2 e ∧ mvPowerSeries_3 E (F R)
def SubringFilterCondition : Prop := subringInProof_3 S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, IsAlgebraicSubringCondition (F R) z → σ z = z) → ∀ x x', SiegelModularVarieties.F.ClosedConditionDimCondition_2 (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).SrcTgtCoreConditionToRData σ (a.B.filterInProof_4 x) (a.B.filterInProof_4 x') u
def ContainsSpecialLinearLieCondition_5 : Prop := ∀ g r R, ContainsSpecialLinearImpl R → g + r ≤ R → ∀ (𝔮 𝔫 lieInProof_139 : SiegelModularVarieties.Lie (g + r)) (𝔲 subInProof_23 : OptimalSubvarieties.Sub r) T T', OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 → OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition subInProof_23 →
  OptimalSubvarieties.LieSubNormalizerClsData 𝔮 𝔫 lieInProof_139 subInProof_23 → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ 𝔫 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → OptimalSubvarieties.SubSubmoduleCondition 𝔫 T → T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔫 T → OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 T' → OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.lieInProof_2 𝔲 T) T →
  OptimalSubvarieties.TotalDegreeCondition 𝔫 R → OptimalSubvarieties.ThetaGaloisOrbits.SubValuationSubringCondition subInProof_23 R T' →
    ∃ 𝔪, OptimalSubvarieties.SubSubmoduleCondition 𝔪 T ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ 𝔪 ∧ OptimalSubvarieties.submoduleSubmodule 𝔪 T ⊆ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.lieInProof_2 𝔲 T) T ∧ OptimalSubvarieties.minpolyIdentity 𝔫 T < OptimalSubvarieties.minpolyIdentity 𝔪 T ∧ OptimalSubvarieties.TotalDegreeCondition 𝔪 (F R)
def SubgroupZModCondition_4 : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → ∀ (U V : CoeffConstantZeroCondition D.n) y, D.SubSubmoduleCondition U y → D.SubSubmoduleCondition V y → D.SubSubmoduleCondition (U ⊔ V) y →
  (∃ n ≤ R, D.MatrixSubmoduleCondition U n) → (∃ n ≤ R, D.MatrixSubmoduleCondition V n) → ∃ n ≤ F R, D.MatrixSubmoduleCondition (U ⊔ V) n
structure Sc {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {E' E₂ : Dt} {e' : Fin B.DsImpl.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 lieInProof_139 : SiegelModularVarieties.Lie (g + r)) (subInProof_23 : OptimalSubvarieties.Sub r) (t : MatrixMvPolynomialCondition B.E.n ℤ) (b : ℕ) : Prop where
  sl : OptimalSubvarieties.LieSubNormalizerClsData 𝔮 l.1 lieInProof_139 subInProof_23
  fullEqSingle : ∀ y, B.E.SubSubmoduleCondition l.2 y → ∃ y' ∈ B.E.submoduleSubmodule l.2 y, AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData B.E l.2 t y'
  sz : TotalDegreeCondition l b
  two : ∃ 𝔥 G, OptimalSubvarieties.TotalDegreeCondition 𝔥 b ∧ (∃ n ≤ b, E₂.MatrixSubmoduleCondition G n) ∧ (∀ Y, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 Y ↔ ∃ T T', Y = OptimalSubvarieties.boundedDegreeMembership T T' ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T ∧ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 T' ∧ T' ∈ OptimalSubvarieties.submoduleSubmodule l.1 T) ∧
    ∀ z z', KeepKeepData B (B.up h) e₂ 𝔥 G z z' ↔ OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 z.1 ∧ submoduleInProof_25 l lieInProof_139 t z z'
def SubringSubgroupZModCondition_2 : Prop := subringInProof_3 S 6 fun g M a _ R => ∀ (E' E₂ : Dt) e' (h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e') e₂, AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → mvPowerSeries_3 E' R → mvPowerSeries_3 E₂ R →
  ∀ (l : a.B.L a.r) x, SubSubmoduleCondition l x → OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ l.1 → TotalDegreeCondition l R → ∃ 𝔟 𝔮 lieInProof_139 subInProof_23, ∃ (ptrInProof : OptimalSubvarieties.distLeAdd g a.r M subInProof_23), ∃ t, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ 𝔟 ∧
    OptimalSubvarieties.submoduleSubmodule 𝔟 x.1 = OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ MixedSiegelBounds.MatrixPosCardBitsData ptrInProof (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 lieInProof_139 subInProof_23 t (F R)
def ContainsSpecialLinearCharZero_2 : Prop := subringInProof_3 S 9 fun g M a f R => ∀ subInProof_188 (onBaseInProof : OptimalSubvarieties.distLeAdd g a.r M subInProof_188) (B' : SubmoduleFinAttributeCandData g) (E₂ : Dt) e₂ 𝔥 (G : CoeffConstantZeroCondition E₂.n), repEqTop ⟨a.r, subInProof_188, onBaseInProof, B'⟩ R →
  AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → mvPowerSeries_3 E₂ R → OptimalSubvarieties.TotalDegreeCondition 𝔥 R → (∃ n ≤ R, E₂.MatrixSubmoduleCondition G n) → (∀ X, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 X → ∃ T T', X = OptimalSubvarieties.boundedDegreeMembership T T') →
  ElimCardValuationSubringCondition (F R) fun w : (f.aevalIdentity_2.κ → ℂ) × (Fin onBaseInProof.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', KeepKeepData a.B B' e₂ 𝔥 G z z' ∧
    IdealIndRenameBindData (a.θ S z) w.1 ∧ IdealIndRenameBindData (toLexInProof.θ S ⟨a.r, subInProof_188, onBaseInProof, B'⟩ z') w.2
def LieCondition_5 : Prop := RelationTransGenCondition (fun F S => SubgroupZModSubringCondition F ∧ SubringSubmoduleSubmoduleCondition F S) ContainsSpecialLinearCharZero_2
def LieCondition_6 : Prop := PureShimuraBounds.K.CardAlgOfSizeCondition → RelationTransGenCondition (fun F S => SubgroupZModSubringCondition F ∧ SubringFilterCondition F S ∧ ContainsSpecialLinearLieCondition_5 F ∧ SubgroupZModCondition_4 F ∧ SubringSubgroupZModCondition_2 F S ∧ ContainsSpecialLinearCharZero_2 F S ∧ ForAllDataIdealCondition F S ∧ SubringConditionMvPolynomial F S) SubringAevalIdentityCondition_2
end MixedShimuraBounds
