import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldFinrankCondition
import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldMvPolynomialCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
import P.NumberFieldHouses.EffectiveCurveHeights.PreAtom
import P.NumberFieldHouses.EffectiveCurveHeights.MaxSubmodule
import P.NumberFieldHouses.EffectiveCurveHeights.ComparisonConstant
import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialTotalDegreeCondition
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic4
import P.NumberFieldHouses.IntegralPointsAllDegrees.Arithmetic
import P.NumberFieldHouses.IdealNormBounds.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic3
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticAbelianHeights

namespace Arithmetic.EffectiveCurveHeights
open D E

def constantTupleConstantFamily (r n M : ℕ) : ℕ := ConstantTuple.arithmeticConstantTuple_4 n (r * M)
def constantFamilyComparisonConstant_6 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def constantFamilyComparisonConstant_5 (b n k : ℕ) : ℕ := 2 * k * ConstantFamily.comparisonConstant b n (20 * k ^ 4)
def arithmeticArithmetic (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def arithmeticLiftCondition_3 (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def factorialInProof_39 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def factorialBlockSize : ℕ → ℕ → ℕ → ℕ :=
  arithmeticInProof_8 (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_39) arithmeticInProof_37)
    (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_39) arithmeticInProof_31) (arithmeticAbelianHeights_9 factorialInProof_39)
def blockSizeMax (a N d : ℕ) : ℕ := blockSize (primeWittVector a N d)
def maxInProof_4 (a N d : ℕ) : ℕ := arithmeticLiftCondition_3 (24 * d + 28) (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d))
def maxValuationIdentity (a N d : ℕ) : ℕ := constantFamilyComparisonConstant_5 (24 * d + 28) 2 (maxInProof_4 a N d)
def arithmeticCurveHeights (a N d : ℕ) : ℕ := (arithmeticArithmetic (maxValuationIdentity a N d) + 1) * maxInProof_4 a N d
def valuationIdentity_5 (a N d : ℕ) : ℕ := factorialBlockSize a N d * ((arithmeticCurveHeights a N d + 1 + 1) * blockSizeMax a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (RuleSystemTransfer.maxSubmodule_2 2 (maxValuationIdentity a N d)) (arithmeticCurveHeights a N d))
  ((10 ^ 4 * blockSizeMax a N d ^ 8 * (arithmeticCurveHeights a N d + 1)) ^ 2)

end Arithmetic.EffectiveCurveHeights

noncomputable section
namespace Arithmetic.EffectiveCurveHeights
open E ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Calculus
open MvPolynomial ConstantTuple

def MvPolynomialTotalDegreeCondition_15 : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], constantTupleConstantFamily r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ constantTupleConstantFamily r n M) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → Q = 0

def ArithmeticCondition_683 : Prop := MvPolynomialTotalDegreeCondition_15 → WittCoordinateVanishing.PrimeIsAlgClosedCondition constantTupleConstantFamily

def CardMaxSubmoduleCondition : Prop := ∀ (T : FinDecDepRulesData) (b : ℕ), T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  PrimeZMODConditionCondition T (RuleSystemTransfer.maxSubmodule_2 T.n (constantFamilyComparisonConstant_5 b T.n T.k)) (arithmeticArithmetic (constantFamilyComparisonConstant_5 b T.n T.k))

structure SignIdentityWittVectorCondition (r b n s k R : ℕ) : Prop where
  factorialBound : 100 * k ^ 3 + 24 ≤ R
  count : arithmeticConstantTuple k s s / R < (intermediateFieldInProof_2 k s / 2) ^ b
  theta : 3 ≤ intermediateFieldInProof_2 k s * R
  normLePow : constantTupleConstantFamily r n (intermediateFieldInProof_7 k s) < R
  log : (k + 1 : ℝ) * Real.log ((gBImpl r n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * R
  uniformMordellCountSharpEqRoot : (k + 2) ^ s * ((1 + (constantTupleConstantFamily r n (intermediateFieldInProof_7 k s) + 1) ^ r) + 4) ≤ R

def CardCondition_73 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    constantFamilyComparisonConstant_6 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → SignIdentityWittVectorCondition (Fintype.card ι) b n s k R →
    (∀ T : FinDecDepRulesData, T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → PrimeZMODConditionCondition T J₀ Q) →
    PairwiseIsCoprimeCondition ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def CardConditionCondition_38 : Prop := WittCoordinateVanishing.PrimeIsAlgClosedCondition constantTupleConstantFamily → CardCondition_73

def ArithmeticCondition_617 : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → SignIdentityWittVectorCondition r b 2 1 k (arithmeticLiftCondition_3 b k)

def CardMaxCondition : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    PairwiseIsCoprimeCondition (ConstantHAbcStatementCondition.ArithmeticCarrier ι φ s) (ConstantHAbcStatementCondition.ArithmeticCarrier_3 κ φ s) φ n s (ConstantHAbcStatementCondition.traceEqMul k) J₀ Q →
    IntegerPrimeVanishingCriterion ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def ShiftCondition_5 : Prop := ∀ a N d : ℕ,
  NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (D.primeWittVector a N d) (shift a N d) ((arithmeticCurveHeights a N d + 1 + 1) * blockSizeMax a N d)

def CardConditionBlockSizeCondition : Prop := CardMaxSubmoduleCondition → CardCondition_73 → ArithmeticCondition_617 → CardMaxCondition → BlockSizeCardCondition blockSize → ShiftCondition_5
end Calculus

section Field
open NumberField Polynomial D
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def NumberFieldFinrankCondition_130 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam < AbcStatement.ht t → (J₀ : ℝ) ≤ AbcStatement.ht t →
    ∃ (J : ℝ) (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (realInProof_74 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ realInProof_74 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ realInProof_74 * wt a l * J ∧ realInProof_74 * wt a l ≤ 1 / 5) ∧
      (∀ i, (matrixZMod matrixSubmoduleZMod m0 i).totalDegree ≤ primeWittVector a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((matrixZMod matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (matrixZMod matrixSubmoduleZMod m0 i) = 0) ∧
      intLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * algebraMapNeZero a N * realInProof_74 : ℝ) + 1 / primeWittVector a N d ≤ (algebraMapNeZero a N + 1 : ℕ) * (intLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ intLogHeight M ≤ primeWittVector a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → primeWittVector a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (mvPolynomialInProof_1020 : subringInProof_4 (PrimeFieldClosure p)), MvPolynomialMonicMonicWittVectorData a N (matrixSubmoduleZMod.map (MvPolynomial.map σ)) ∧
          SubringLamFormWittVectorData a N ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)) α' β' mvPolynomialInProof_1020 ∧
          MvPolynomial.eval ![0, 1] (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal))
            (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)))) ≠ 0 ∧
          MvPolynomial.eval ![isReducedIdeal (σ (z 0)), isReducedIdeal (σ (z 2))]
            (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal))
              (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)))) ≠ 0 ∧
          isReducedIdeal (σ (z 0)) ≠ 0 ∧ isReducedIdeal (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (matrixZMod (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0

def FactorialCondition_20 : Prop := NumberFieldFinrankCondition_35 factorialInProof_39 → NumberFieldFinrankCondition_70 arithmeticInProof_37 → NumberFieldFinrankCondition_130 factorialBlockSize

def ShiftConditionValuationIdentity : Prop := NumberFieldFinrankCondition_130 factorialBlockSize → PrimeMvPolynomialCondition_2 → PrimeWittVectorCondition_17 → ShiftCondition_5 →
  ∀ a N d, NumberFieldFinrankCondition_94 a N d (valuationIdentity_5 a N d) (shift a N d)
end Field

section NumberFieldLogHeightCondition
def SizeDepthCondition : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → blockSizeMax a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d) ∧ 2 * ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d) + 2 ≤ (15 * a * N * d) ^ 288
def MaxSubmoduleValuationIdentity : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → constantFamilyComparisonConstant_5 b 2 R ≤ R ^ (602 * b ^ 2)
def MaxSubmoduleValuationIdentity_2 : Prop := 200 * maxSubmodule 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def ValuationIdentityShiftCondition : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → factorialBlockSize a N d ≤ (15 * a * N * d) ^ 40
def ValuationIdentityShiftCondition_3 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  valuationIdentity_5 a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def ArithmeticCondition_639 : Prop := SizeDepthCondition → MaxSubmoduleValuationIdentity → MaxSubmoduleValuationIdentity_2 → ValuationIdentityShiftCondition → ValuationIdentityShiftCondition_3
end NumberFieldLogHeightCondition

def ValuationIdentityShiftCondition_2 : Prop :=
  (∀ a N d, NumberFieldFinrankCondition_94 a N d (valuationIdentity_5 a N d) (shift a N d)) → ValuationIdentityShiftCondition_3 → ArithmeticCondition_176
def ArithmeticConditionCondition_123 : Prop := D.NumberFieldSquarefreeCondition_2 (fun _ m => m + 2) → ArithmeticCondition_176 → SuperellipticConditionNumberField
def ArithmeticConditionCondition_122 : Prop := D.NumberFieldMvPolynomialCondition_58 (fun N => 100 * (N + 1) ^ 6) → ArithmeticCondition_176 → NumberFieldFinrankCondition_233

end Arithmetic.EffectiveCurveHeights
