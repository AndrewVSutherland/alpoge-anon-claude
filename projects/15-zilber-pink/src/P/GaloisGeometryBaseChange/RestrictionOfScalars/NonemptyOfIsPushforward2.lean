module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.Rel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

structure AlgebraicClosureCondition (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry) where
  M : FiniteMassSubmoduleSystem.{0} L
  mass : M.mass = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  hCardIdentity : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteMassSubmoduleSystem.rank (e κ S) = Fintype.card D * FiniteMassSubmoduleSystem.rank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (idealMemAdjoin b t)
  matrixSub : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.comap t) = (e κ' S).comap (idealMemAdjoin b t)
  matrixBound_17 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), DerivationIntermediateFieldCondition b A (e κ S)
  hSIdentity : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), DerivationIntermediateFieldCondition b A S → ∃ S', e κ S' = S

theorem AlgebraicClosureCondition.nonempty_of_isPushforward (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry) : Nonempty (AlgebraicClosureCondition L b A) := by
  exact ⟨⟨BasisRestrictScalarsLatticeHomTheory.relInProof_4 b A, BasisRestrictScalarsLatticeHomTheory.oneIdentity_64,
    fun κ _ => BasisRestrictScalarsLatticeHomTheory.boundedLatticeHomSub_3 κ, fun _ _ => BasisRestrictScalarsLatticeHomTheory.injectiveInProof_67,
    fun S => BasisRestrictScalarsLatticeHomTheory.cardIdentity_40 S, fun t S => BasisRestrictScalarsLatticeHomTheory.subtypeSubmoduleIdentityEq t S,
    fun t S => BasisRestrictScalarsLatticeHomTheory.comapSubmoduleIdentity_21 t S, fun S => BasisRestrictScalarsLatticeHomTheory.mapMem_2 S,
    fun S h => ⟨BasisRestrictScalarsLatticeHomTheory.submoduleSystemSub_8 S h, BasisRestrictScalarsLatticeHomTheory.sIdentity_20 S h⟩⟩⟩

end ZeroFreeHalfPlane.Field
