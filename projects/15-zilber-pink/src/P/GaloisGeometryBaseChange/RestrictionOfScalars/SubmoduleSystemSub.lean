module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.Submodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace BasisRestrictScalarsLatticeHomTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : ArithmeticGaussianGeometry)

def idealInclusion (κ : Type) : Set (Submodule L (κ → MvPolynomialNumberFieldCondition b A.M.W)) := {S | submoduleInProof_197 b S ∈ A.M.D (κ × D)}

theorem idealInclusion_5 : SubmoduleBotMemInfMemBotMemData L (MvPolynomialNumberFieldCondition b A.M.W) (idealInclusion b A) where
  bot_mem κ _ := by
    show submoduleInProof_197 b ⊥ ∈ A.M.D (κ × D)
    rw [botIdentity_14]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show submoduleInProof_197 b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [submoduleIdentity_33]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show submoduleInProof_197 b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [submoduleIdentity_39]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show submoduleInProof_197 b (S.map (arithmeticAction (MvPolynomialNumberFieldCondition b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [submoduleIdentity_43]; exact A.M.map_mem _ hS
  aMemComap := by
    intro κ κ' _ _ t S hS
    show submoduleInProof_197 b (S.comap (arithmeticAction (MvPolynomialNumberFieldCondition b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [submoduleIdentity_38]; exact A.M.comap_mem _ hS

def submoduleSystem_9 : SubmoduleSystem.{0} L := SubmoduleSystem.subringLinearMap (MvPolynomialNumberFieldCondition b A.M.W) (idealInclusion b A) (idealInclusion_5 b A)

def subInProof_108 {κ : Type} (S : (submoduleSystem_9 b A).Sub κ) : A.M.Sub (κ × D) := ⟨submoduleInProof_197 b S.1, S.2⟩

variable {b A}

theorem iffSubmoduleIff {κ : Type} [Fintype κ] {S T : (submoduleSystem_9 b A).Sub κ} : subInProof_108 b A S ≤ subInProof_108 b A T ↔ S ≤ T :=
  submoduleIff_19 b

theorem injectiveInProof_67 {κ : Type} [Fintype κ] : Function.Injective (subInProof_108 b A (κ := κ)) := fun _ _ h =>
  le_antisymm (iffSubmoduleIff.1 h.le) (iffSubmoduleIff.1 h.ge)

theorem subtypeSubmoduleIdentityEq_4 {κ : Type} [Fintype κ] (S T : (submoduleSystem_9 b A).Sub κ) :
    subInProof_108 b A (S ⊓ T) = subInProof_108 b A S ⊓ subInProof_108 b A T := Subtype.ext (submoduleIdentity_33 b S.1 T.1)

theorem subtypeSubmoduleIdentityEq_5 {κ : Type} [Fintype κ] (S T : (submoduleSystem_9 b A).Sub κ) :
    subInProof_108 b A (S ⊔ T) = subInProof_108 b A S ⊔ subInProof_108 b A T := Subtype.ext (submoduleIdentity_39 b S.1 T.1)

theorem submoduleSystemEqBot_2 {κ : Type} [Fintype κ] : subInProof_108 b A (⊥ : (submoduleSystem_9 b A).Sub κ) = ⊥ :=
  Subtype.ext (botIdentity_14 b)

theorem submoduleSystemEqTop {κ : Type} [Fintype κ] : subInProof_108 b A (⊤ : (submoduleSystem_9 b A).Sub κ) = ⊤ :=
  Subtype.ext (topIdentity_16 b)

theorem subtypeSubmoduleIdentityEq {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (submoduleSystem_9 b A).Sub κ) :
    subInProof_108 b A (S.map t) = (subInProof_108 b A S).map (idealMemAdjoin b t) := Subtype.ext (submoduleIdentity_43 b t S.1)

theorem comapSubmoduleIdentity_21 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (submoduleSystem_9 b A).Sub κ') :
    subInProof_108 b A (S.comap t) = (subInProof_108 b A S).comap (idealMemAdjoin b t) := Subtype.ext (submoduleIdentity_38 b t S.1)

theorem arithmeticActionLeS {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → MvPolynomialNumberFieldCondition b W)) :
    S.map (arithmeticAction (MvPolynomialNumberFieldCondition b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_63]
  exact S.smul_mem a hx

theorem matrixLeV {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (submoduleSystem_9 b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  arithmeticActionLeS a S.1

theorem mapMem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (S : (submoduleSystem_9 b A).Sub κ) :
    DerivationIntermediateFieldCondition b A (subInProof_108 b A S) := fun a => by
  rw [← subtypeSubmoduleIdentityEq]
  exact iffSubmoduleIff.2 (matrixLeV a S)

theorem arithmeticActionBound_3 {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : DerivationIntermediateFieldCondition b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (arithmeticAction A.M.W (idealMemAdjoin b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def submoduleSystemSub_8 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : DerivationIntermediateFieldCondition b A S) :
    (submoduleSystem_9 b A).Sub κ :=
  ⟨submoduleInProof_264 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (arithmeticActionBound_3 h),
    (congrArg (· ∈ A.M.D (κ × D)) (submoduleEqS b (S.1 : Submodule ℚ (κ × D → A.M.W)) (arithmeticActionBound_3 h))).mpr
      S.2⟩

theorem sIdentity_20 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : DerivationIntermediateFieldCondition b A S) :
    subInProof_108 b A (submoduleSystemSub_8 S h) = S :=
  Subtype.ext (submoduleEqS b (S.1 : Submodule ℚ (κ × D → A.M.W)) (arithmeticActionBound_3 h))

variable (b A)

end BasisRestrictScalarsLatticeHomTheory

end ZeroFreeHalfPlane.Field
