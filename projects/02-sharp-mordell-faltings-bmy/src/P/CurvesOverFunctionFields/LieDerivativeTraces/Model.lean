import P.CurvesOverFunctionFields.PlacesAndReductionData.FrameLinearIndependent

noncomputable section

namespace Arithmetic.ModuliHeights.ArithmeticActionCondition

open FunctionFieldCurves LieDerivativeTraces Height FieldOfModuli IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def DerivationPderivDivisibility : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, pderivDivisibility (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * pderivDivisibility D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, pderivDivisibility D (fun l => ∑ m, a l m • e m) = a.det • pderivDivisibility D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → pderivDivisibility D' (j ∘ e) = j (pderivDivisibility D e)

def DerivationSubmoduleCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), LinearIndependentSubmoduleCondition k e W → LinearIndependentSubmoduleCondition k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ pderivDivisibility D e' = c • pderivDivisibility D e

def PlaceValuationIdentityCondition_18 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (y : PlaceImpl k F) (z : F), y.valuationIdentity z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.valuationIdentity (e l)) →
    pderivDivisibility ((z / X.D z) • X.D) e ≠ 0 ∧ y.valuationIdentity (pderivDivisibility ((z / X.D z) • X.D) e) = ∑ l, y.valuationIdentity (e l)

def GenusPderivDivisibilityCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => 2 ≤ genusImpl k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependentSubmoduleCondition k e (X.R n 0) → r = (2 * n - 1) * (genusImpl k F - 1) ∧ pderivDivisibility X.D e ≠ 0 ∧ pderivDivisibility X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : PlaceImpl k F, y.valuationIdentity (pderivDivisibility X.D e) + wt n r * X.K y ≤ r * genusImpl k F

def IsClosedIsOpenCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => 2 ≤ genusImpl k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (formallySmoothIsLocalRing X n).Finite ∧ m ≤ (formallySmoothIsLocalRing X n).ncard

def FrameCondition_18 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IrreducibleSubmoduleCondition k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  AlgebraMapSubmoduleCondition i j → ∃ π u, SrcSubMembershipConstSrcData X X' i j π u

def GenusCondition_14 : Prop := NumberFieldSmoothCurveCondition_12 fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ genusImpl k F → ∀ n : ℕ, 2 ≤ n →
  formallySmoothIsLocalRing X' n = π '' formallySmoothIsLocalRing X n

def ArithmeticCondition_685 : Prop := NumberFieldSmoothCurveCondition_12 fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, mvPolynomialGtBit X' (π '' S) = i '' mvPolynomialGtBit X S

def PlaceCondition_10 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ S : Set (PlaceImpl k F), S.Finite → (mvPolynomialGtBit X S).Finite

def GenusConditionPderivDivisibility : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (pderivDivisibility C.X.D e) ≤ integralIdentity Ω (C.ν n b) e

def GenusConditionGenusCondition_6 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, ArithmeticHeightCondition C y h → AevalNormCondition C.X c y s → (2 * genusImpl Ω F - 2) * arithmeticInProof_9 (C.ν c) s + h ≤ c * C.isNonarchimedeanFactorial

def GenusConditionGenusCondition_5 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ formallySmoothIsLocalRing C.X n,
  ∀ h, ArithmeticHeightCondition C y h → h ≤ wt n ((2 * n - 1) * (genusImpl Ω F - 1)) * C.isNonarchimedeanFactorial

def GenusConditionPlaceCondition_2 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (PlaceImpl Ω F)),
  (∀ y ∈ T, ∀ h, ArithmeticHeightCondition C y h → h ≤ η) → -(3 * T.card * η) ≤ ringHomEqSupport C 3 (pts T)

def GenusConditionPlaceCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (PlaceImpl Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, ArithmeticHeightCondition C y h → h ≤ η) → ∀ c ∈ mvPolynomialGtBit C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def ArithmeticCondition_681 : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def PlaceGenusCondition_8 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ S : Set (PlaceImpl k F), 6 * genusImpl k F < S.ncard →
  Submodule.span k (normLePadicAlgCl X S) = X.R 3 0

def FlatComapBoundMemSpanData : Prop := AlgebraMapCondition fun k F _ _ _ _ X => 2 ≤ genusImpl k F → ∀ S : Set (PlaceImpl k F),
  200 * genusImpl k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : EqnLocallyOpensToBaseData k F) (Y : Finset (PlaceImpl k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.asIdealEqP ≤ (6 * genusImpl k F : ℕ) ∧ 4 * (6 * genusImpl k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ pImpl k E ∧ ∀ y ∈ Y, y.val u ∈ mvPolynomialGtBit X S

def PlaceValuationIdentityCondition_11 : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IrreducibleSubmoduleCondition k F] (E : EqnLocallyOpensToBaseData k F) (e : ℕ) (Y : Finset (PlaceImpl k F)) (u v : F), 0 < e → 0 ≤ E →
  E.asIdealEqP ≤ e → 4 * e ^ 2 < Y.card → u ∈ pImpl k E → v ∈ pImpl k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IrreducibleSubmoduleCondition k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → SubmoduleSystemBasisSubmoduleRetData k₀ k F

def FamCardCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (SubmoduleSystemBasisSubmoduleRetData k₀ k F → FieldOfModuli.Flat F d)

def DistCondition : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j → AlgebraMapSubmoduleCondition e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (intermediateFieldInProof_59 k Ω F) c

def ModelInProof : Prop := AlgebraMapCondition fun k F _ _ _ _ X => 2 ≤ genusImpl k F → ∃ n : ℕ, 2 ≤ n ∧ (formallySmoothIsLocalRing X n).Finite ∧
  (mvPolynomialGtBit X (formallySmoothIsLocalRing X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    mvPolynomialGtBit X (formallySmoothIsLocalRing X n) ⊆ Set.range (algebraMap k₀ k) → SubmoduleSystemBasisSubmoduleRetData k₀ k F

def NodeConditionFrameConditionCondition_2 : Prop := DerivationPderivDivisibility
def NodeConditionFrameConditionCondition : Prop := DerivationPderivDivisibility → DerivationSubmoduleCondition_3
def NodeConditionFrameConditionCondition_5 : Prop := NodeCondition → PlaceValuationIdentityCondition_18
def NodeConditionFrameConditionCondition_3 : Prop := NodeCondition → DerivationPderivDivisibility → DerivationSubmoduleCondition_3 → PlaceValuationIdentityCondition_18 → GenusPderivDivisibilityCondition
def FilterConditionFullCondition : Prop := NodeCondition → DerivationSubmoduleCondition_3 → GenusPderivDivisibilityCondition → IsClosedIsOpenCondition
def NodeConditionFrameConditionCondition_4 : Prop := NodeCondition → FrameCondition_18
def NodeConditionGenusConditionCondition : Prop := NodeCondition → DerivationPderivDivisibility → DerivationSubmoduleCondition_3 → GenusPderivDivisibilityCondition → GenusCondition_14
def NodeConditionPlaceConditionCondition : Prop := NodeCondition → ArithmeticCondition_685
def NodeConditionPlaceConditionCondition_2 : Prop := NodeCondition → PlaceCondition_10
def NodeConditionCondition : Prop := NodeCondition → DerivationPderivDivisibility → GenusConditionPderivDivisibility
def NodeConditionCondition_3 : Prop := NodeCondition → GenusConditionGenusCondition_6
def NodeConditionCondition_2 : Prop := NodeCondition → GenusPderivDivisibilityCondition → GenusConditionPderivDivisibility → GenusConditionGenusCondition_6 → GenusConditionGenusCondition_5
def NodeConditionSubCondition_2 : Prop := NodeCondition → GenusConditionPlaceCondition_2
def NodeConditionSubCondition_3 : Prop := NodeCondition → GenusConditionPlaceCondition_2 → GenusConditionPlaceCondition
def NodeConditionSubCondition : Prop := NodeCondition → ArithmeticCondition_681
def NodeConditionSubCondition_4 : Prop := NodeCondition → PlaceGenusCondition_8
def GroundAvoidsCentersCondition_4 : Prop := NodeCondition → PlaceGenusCondition_8 → FlatComapBoundMemSpanData
def ArithmeticCondition_162 : Prop := NodeCondition → PlaceValuationIdentityCondition_11
def ArithmeticAllDegreesFormCondition_2 : Prop := Sub
def LiftEtaleCoordinatesCondition : Prop := NodeCondition → FamCardCondition
def DistConditionCondition_3 : Prop := DistCondition
def RegularModelCondition : Prop := IsClosedIsOpenCondition → PlaceCondition_10 → FlatComapBoundMemSpanData → PlaceValuationIdentityCondition_11 → Sub → ModelInProof
def ContainsSpecialLinearCondition_6 : Prop := NodeCondition → ModelInProof → FamCardCondition → FrameCondition_18 → GenusCondition_14 → ArithmeticCondition_685 → GenusConditionGenusCondition_5 → GenusConditionPlaceCondition →
  ArithmeticCondition_681 → ContainsSpecialLinearImpl
def AbcRelativeFixedDegreeCondition : Prop := NodeCondition → ModelInProof → DistCondition → FrameCondition_18 → GenusCondition_14 → ArithmeticCondition_685 → PrimeCharPCondition

end Arithmetic.ModuliHeights.ArithmeticActionCondition
