module
public import P.FixedDegreeWittMethod.BlowupSubstitution.CoverSuccLeSucc
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix2
public import P.AbcRelativeForms.MinimalPolynomialModels.Factorial
public import P.AbcRelativeForms.MinimalPolynomialModels.UnivFilterSupLe
public import P.AbcRelativeForms.MinimalPolynomialModels.AdjoinRoot
public import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomial2
public import P.AbcRelativeForms.MinimalPolynomialModels.Submodule
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticExplicitInequalities
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.AbcRelativeForms.MinimalPolynomialModels.PowNonnegIntegralClosure
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix4
public import P.AbcRelativeForms.MinimalPolynomialModels.NatDegree
public import P.AbcRelativeForms.MinimalPolynomialModels.AevalDerivation
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix3
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix5
public import P.EffectiveVojtaInequality.HeightBounds.MvPolynomialInductionOn
public import P.AbcRelativeForms.MinimalPolynomialModels.RenameInr
public import P.AbcRelativeForms.MinimalPolynomialModels.ToOverAdditive
public import P.AbcRelativeForms.MinimalPolynomialModels.CharZeroCharZeroOfInjectiveAlgebra
public import P.AbcRelativeForms.MinimalPolynomialModels.ExistsPrimitiveElementMinpoly
public import P.AbcRelativeForms.MinimalPolynomialModels.SubringCondition
public import P.AbcRelativeForms.MinimalPolynomialModels.FactorialFactorialNeZero
public import P.AbcRelativeForms.MinimalPolynomialModels.MatrixDetRowAlternating
public import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomialSmallAevalIsLeftDataMono
public import P.AbcRelativeForms.MinimalPolynomialModels.RangeIdentityPerm
public import P.AbcRelativeForms.EtaleCharts.RangeIdentity

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

def HermiteCondition (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def submoduleFactorial : ℕ → ℕ := submoduleInProof_457 FractionDerivTheory.factorialInProof_93 logInProof_15

def fieldExchange (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + adjoinRoot_3 coords b + submoduleFactorial b + SelfMemRangeSuccConsValTwoTheory.arithmeticExplicitInequalities_17 FractionDerivTheory.factorialInProof_93 submoduleFactorial b

def towerInProof_5 (algebraicIndependentGtIdeal height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (algebraicIndependentGtIdeal i + arithmeticSubmoduleMatrix_4 i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem aevalDerivation_3 : DerivationTotalDegreeCondition := aevalDerivation arithmeticSubmoduleMatrix_10

theorem aevalDerivation_2 : IntermediateFieldFiniteDimensional_5 := arithmeticSubmoduleMatrix_28 finrankBoundFinrankNonneg aevalDerivation_3

theorem factorialInProof_168 : IntermediateFieldFiniteDimensional_6 FractionDerivTheory.factorialInProof_93 := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨FractionDerivTheory.invZeroHf hX hf, fun i => ?_⟩, fun v hvImpl => ?_, fun ι _ v P hι hvImpl hP => ?_⟩
  · exact FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX
      (FractionDerivTheory.hzSubtype finrankBoundFinrankNonneg powLePowRightTotalDegreeNeg aevalDerivation_2 mvPolynomialInductionOn_4 hX 𝒟 i hs hK hf)
      (by unfold FractionDerivTheory.factorialInProof_93; omega)
  · exact FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX
      (FractionDerivTheory.factorialDet_2 finrankBoundFinrankNonneg powLePowRightTotalDegreeNeg aevalDerivation_2 mvPolynomialInductionOn_4 hX 𝒟 hs hK v hvImpl)
      (by unfold FractionDerivTheory.factorialInProof_93; omega)
  · exact FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX (FractionDerivTheory.aevalInProof_29 finrankBoundFinrankNonneg hX v P hι hvImpl hP)
      (by unfold FractionDerivTheory.factorialInProof_93; omega)

theorem logInProof_125 : MvPolynomialAevalCondition_19 logInProof_15 := fun d b =>
  ⟨mvPolynomialInProof_513 b, mvPolynomialInProof_513 b ^ d.factorial, logMvPolynomial_2 b, logMvPolynomial_3 b, fun K _ ζ x =>
    ⟨aevalIdentity_252 ζ x b, by rw [map_pow, aevalIdentity_252]; rfl⟩⟩

theorem submoduleFactorialConjCondition : HermiteCondition submoduleFactorial ConjCondition := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone logInProof_15 := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := submoduleConj finrankBoundFinrankNonneg arithmeticSubmoduleMatrix_56 factorialInProof_168 logInProof_125 mono
    𝔽 hX hb₀ hs hd a
  exact ⟨FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX (unfoldInProof_10 hX h₂) (hG b),
    FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX (unfoldInProof_10 hX h₁) (hG b)⟩

theorem factorialSubmoduleFactorial : HermiteCondition (SelfMemRangeSuccConsValTwoTheory.arithmeticExplicitInequalities_17 FractionDerivTheory.factorialInProof_93 submoduleFactorial) IntermediateFieldFrameCondition := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := SelfMemRangeSuccConsValTwoTheory.finsuppMembershipDistinct powLePowRightTotalDegreeNeg finrankBoundFinrankNonneg factorialInProof_168
    (submoduleFactorialConjCondition _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, FuncCoordsTheory.familyInProof finrankBoundFinrankNonneg hX h₁ (hG b)⟩

theorem fieldExchangeField {field exchange coords : ℕ → ℕ} (hF : HermiteCondition field NumberFieldLmulCharpolyCondition)
    (hE : HermiteCondition exchange MinpolyNatDegreeCondition_2) (hC : MinpolyNatDegreeCondition_3 coords) :
    HermiteCondition (arithmeticSubmoduleMatrix_27 (fieldExchange field exchange coords)) NumberFieldLmulCharpolyCondition_3 := fun _ hG =>
  equivFinOfCardEqAlgHom_2 finrankBoundFinrankNonneg powLePowRightTotalDegreeNeg (hF _ fun b => by unfold fieldExchange; omega) arithmeticSubmoduleMatrix_56
    (univFilter_47 _ mvPolynomialInductionOn_4 (hE _ fun b => by unfold fieldExchange; omega))
    (hGInt finrankBoundFinrankNonneg natDegreeInProof aevalDerivation_3 aevalDerivation_2 hC fun b => by unfold fieldExchange; omega)
    (submoduleFactorialConjCondition _ fun b => by unfold fieldExchange; omega)
    (factorialSubmoduleFactorial _ fun b => by unfold fieldExchange; omega) renameInr (toOverAdditive existsPrimitiveElementMinpoly)
    (charZeroCharZeroOfInjectiveAlgebra_19 mvPolynomialInductionOn_4 subringCondition_17 factorialFactorialNeZero matrixDetRowAlternating) hG

theorem transLeLog : HermiteCondition arithmeticSubmoduleMatrix_4 NumberFieldFinrankCondition_28 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (abcStatementLtLog X b d F x₀ hd hX hb S).trans_le ?_
  have differentiableOnEqExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) differentiableOnEqExp

theorem abcStatementGtFinrankBound {zilberPinkHeightsIdentity algebraicIndependentGtIdeal height data : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hV : ModelCardCondition zilberPinkHeightsIdentity finrankBound_3)
    (hD : HermiteCondition algebraicIndependentGtIdeal ArithmeticSubmoduleMatrixCondition_2) (hH : HermiteCondition height NumberFieldLmulCharpolyCondition_2) (hA : HermiteCondition data NumberFieldLmulCharpolyCondition_3) (hP : NumberFieldIsGaloisCondition_2)
    (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_6 (towerInProof_5 algebraicIndependentGtIdeal height data fun b => zilberPinkHeightsIdentity (submoduleExtInl b))
      (fun b m => 2 * finrankBoundSize submoduleExtInl finrankBound_3 b m) d n) := by
  have hle : ∀ b, algebraicIndependentGtIdeal b + arithmeticSubmoduleMatrix_4 b + height b + data b + zilberPinkHeightsIdentity (submoduleExtInl b) + 100 * (b + 1) ^ 5 ≤
      towerInProof_5 algebraicIndependentGtIdeal height data (fun b => zilberPinkHeightsIdentity (submoduleExtInl b)) b := fun b =>
    Finset.single_le_sum (f := fun i => algebraicIndependentGtIdeal i + arithmeticSubmoduleMatrix_4 i + height i + data i + zilberPinkHeightsIdentity (submoduleExtInl i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (towerInProof_5 algebraicIndependentGtIdeal height data fun b => zilberPinkHeightsIdentity (submoduleExtInl b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, algebraicIndependentGtIdeal b + arithmeticSubmoduleMatrix_4 b + height b + data b + zilberPinkHeightsIdentity (submoduleExtInl b) ≤
      towerInProof_5 algebraicIndependentGtIdeal height data (fun b => zilberPinkHeightsIdentity (submoduleExtInl b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact abcStatementGtSize hV liftCondition_9 finrankBoundNotLe hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (transLeLog _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP rangeIdentityPerm monoInProof_8 d n

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
