module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivationSubalgebraOpens
public import P.ThetaIntegralModels.ThetaConstants.Preimage
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivationFractionRing
public import P.ThetaIntegralModels.ThetaFunctionCharts.AlgebraMapToAlgebra
public import P.ThetaIntegralModels.ThetaFunctionCharts.IteratedPreimage

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

abbrev SubalgebraOpensCarrier (g : ℕ) : Type := FractionRingCarrier_2 (subalgebraOpens_11 g)

instance : Algebra ℂ (SubalgebraOpensCarrier g) := FractionRingCarrier_2.algebraMapToAlgebra_6 ℂ (subalgebraOpens_11 g)

instance : IsScalarTower ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (SubalgebraOpensCarrier g) := charZero_of_injective_algebraMap (algebraMap ℂ (SubalgebraOpensCarrier g)).injective

def subalgebraOpens_7 (g : ℕ) : subalgebraOpens g →ₐ[ℂ] SubalgebraOpensCarrier g :=
  (IsScalarTower.toAlgHom ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)).comp (subalgebraOpens_12 g)

theorem injectiveSubalgebraOpens : Function.Injective (subalgebraOpens_7 g) :=
  (IsFractionRing.injective (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)).comp injectiveSubalgebraOpens_2

def fractionRingSubalgebraOpens (g : ℕ) : FractionRing (subalgebraOpens g) →+* SubalgebraOpensCarrier g :=
  IsFractionRing.lift (g := (subalgebraOpens_7 g).toRingHom) injectiveSubalgebraOpens

def algebraMapSubalgebraOpens (M : ℕ) (c : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_2 M c)

theorem valueNeZero_47 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : algebraMapSubalgebraOpens M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (subalgebraOpensNeZero_4 M c)

def derivationInProof_9 (j : Fin g) : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
  (algebraMapIdentity_106 (nonZeroDivisors (subalgebraOpens_11 g)) (derivationSubalgebraOpens j)).choose

@[simp]
theorem algebraMapIdentity_59 (j : Fin g) (F : subalgebraOpens_11 g) :
    derivationInProof_9 j (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (derivationSubalgebraOpens j F) :=
  (algebraMapIdentity_106 (nonZeroDivisors (subalgebraOpens_11 g)) (derivationSubalgebraOpens j)).choose_spec F

def subalgebraOpens_13 (M : ℕ) (e : CharZeroDerivationRankGermData g M) (j : Fin g) : SubalgebraOpensCarrier g :=
  subalgebraOpens_7 g (subalgebraOpens_8 g * subalgebraOpens_9 {j} M e)

def subalgebraOpens_14 (g c : ℕ) : SubalgebraOpensCarrier g := c * subalgebraOpens_7 g (subalgebraOpens_8 g ^ 2)

structure InjectiveInjectiveAlgebraMapMinor (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] where
  injective : Function.Injective (algebraMap B (SubalgebraOpensCarrier g))
  mem_range : ∀ b : B, algebraMap B (SubalgebraOpensCarrier g) b ∈ (fractionRingSubalgebraOpens g).range
  isUnitInProof_5 : IsUnit (2 : B)
  root : B
  hAlgebraMapIdentity_3 : algebraMap B (SubalgebraOpensCarrier g) root = algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M)
  null : CharZeroDerivationRankGermData g M → B
  hAlgebraMapEqSubalgebraOpens : ∀ a, algebraMap B (SubalgebraOpensCarrier g) (null a) = subalgebraOpens_7 g (expInProof_5 M a)
  minor : (Fin g → CharZeroDerivationRankGermData g M) → B
  hAlgebraMapEqVolume : ∀ E, algebraMap B (SubalgebraOpensCarrier g) (minor E) = c * subalgebraOpens_7 g (subalgebraOpens_4 M E)
  hIdealEqTop : Ideal.span (Set.range minor) = ⊤
  hIdealEqTop_2 : ∀ s, Ideal.span (null '' {a | ArithmeticAbelianHeightsCondition_16 a s}) = ⊤

end Arithmetic.AbelianHeights
