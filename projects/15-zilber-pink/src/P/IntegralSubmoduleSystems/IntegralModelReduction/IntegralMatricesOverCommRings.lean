module
public import P.GaloisGaussianGeometry.BaseGeometryExistence.Pair

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toidealMvPowerSeries {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure PairCondition (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : FiniteMassSubmoduleSystem.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  matrixIdentity_7 : M.mass = 1
  T : ClosedSubmoduleSystem
  isoInProof : MeasuredSubmoduleSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], isoInProof.toSubmoduleSystem.Sub κ ≃o T.Sub κ
  hRelIdentity_4 : ∀ {κ : Type} [Fintype κ] (A B : isoInProof.toSubmoduleSystem.Sub κ), T.rel (iso κ A) (iso κ B) = isoInProof.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : isoInProof.toSubmoduleSystem.Sub κ),
    iso κ' (A.map (toidealMvPowerSeries t)) = (iso κ A).map t
  matrixSub_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso κ (B.comap (toidealMvPowerSeries t)) = (iso κ' B).comap t
  subInProof_101 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : isoInProof.toSubmoduleSystem.Sub κ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso (κ ⊕ κ') (A.directSum B) = (iso κ A).directSum (iso κ' B)
  matrixInProof_159 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  matrixInProof_308 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').comap t) ∈ T.C κ
  powMembership_5 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.scale r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.scale r S)).map t)
  matrixInProof_312 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.scale r (S ⊓ iso κ (((iso κ').symm S').comap t)) =
      T.scale r S ⊓ iso κ (((iso κ').symm (T.scale r S')).comap t)
  matrixInProof_271 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  algebraMapInProof_8 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  hOneIdentity_6 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.scale (val a : ℝ) S
  grpOver : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  hGrpOverIdentity : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.IsPure (grpOver S) ∧ T.localRank (grpOver S) = FiniteMassSubmoduleSystem.rank S
  subInProof_17 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    grpOver (S.directSum S' : M.Sub (κ ⊕ κ')) = (grpOver S).directSum (grpOver S')
  grpOverIdentity : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    grpOver (S ⊓ S'.comap (toF t)) = grpOver S ⊓ iso κ (((iso κ').symm (grpOver S')).comap t)
  toLinearMapIdentity : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (grpOver S)).map t) ≤ grpOver (S.map (toF t))

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def optionEquivLeftEqAeval_3 (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def isRelPrimeBind (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).comap t)

def surjectiveIffValuation : GeometryPlace (M.Sub Unit) :=
  GeometryPlace.placeInProof_4 B.T B.matrixIdentity_7 B.grpOver (fun S => (B.hGrpOverIdentity S).1) (fun S => (B.hGrpOverIdentity S).2)

def rankLeMinpoly (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.grpOver (S.map (toF t))) (B.optionEquivLeftEqAeval_3 t (B.grpOver S))

def relGrpOver_2 (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.grpOver (S ⊔ S')) (B.grpOver S ⊔ B.grpOver S')

end PairCondition

structure DepSubalgebraEndDegreeDepData {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteMassSubmoduleSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) (ι : O →+* AlgebraicClosureZMod P)
    (R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)) where
  ker : RingHom.ker ι = 𝔓
  hOneIdentity_5 : R.mass = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubmoduleSystem.Sub κ
  finrankBoundPolynomialIdentity : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteMassSubmoduleSystem.rank (M := R) (red S) = FiniteMassSubmoduleSystem.rank S
  redEqTop : red (⊤ : M.Sub Unit) = ⊤
  polynomialIdentityIdentity_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.directSum S' : M.Sub (κ ⊕ κ')) = (red S).directSum (red S')
  polynomialIdentityBound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  matrixSub_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.rankLeMinpoly t S
  matrixSub_9 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    FiniteMassSubmoduleSystem.rank (M := R) ((red S).map (t.map ι)) = B.T.localRank (B.optionEquivLeftEqAeval_3 t (B.grpOver S))

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

def resInProof (y : M.F) : R.F := L2Filtration.mapRankPreserving (Z.red (κ := Unit)) (fun S => Z.finrankBoundPolynomialIdentity S) Z.redEqTop y

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
