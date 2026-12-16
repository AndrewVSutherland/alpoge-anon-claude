module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5
public import P.FaltingsHeightBounds.SiegelReductionConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

theorem arithmeticAbelianHeights_310 {c : ℕ → ℝ} (h : MatrixPosDefCondition_13 c) :
    MatrixPosDefCondition_6 := fun g => ⟨c g, h g⟩

theorem arithmeticAbelianHeights_278 {c : ℕ → ℝ} (h : ArithmeticAbelianHeightsCondition_26 c) : MatrixSiegelCondition_8 :=
  fun g => ⟨c g, h g⟩

theorem arithmeticAbelianHeights_307 {M₁ : ℕ → ℝ → ℕ}
    (h : MatrixSiegelCondition_181 M₁) : MatrixSiegelCondition_89 :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem arithmeticAbelianHeights_261 {L : ℕ → ℕ} (h : MatrixSiegelCondition_143 L) :
    MatrixSiegelCondition_16 := fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_343 {M₁ : ℕ → ℝ → ℕ} (h : MatrixSiegelCondition_179 M₁) :
    MatrixSiegelCondition_55 := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem arithmeticAbelianHeights_309 {L : ℕ → ℕ} (h : ClosureMatrixSiegelCondition L) :
    ClosureMatrixSiegelCondition_2 := fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_347 {L : ℕ → ℕ} (h : ZeroLocusEvalCondition_5 L) : ZeroLocusEvalCondition_2 :=
  fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_290 {L : ℕ → ℕ} (h : ClosureEvalCondition L) :
    ClosureFrameCondition := fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_288 {L : ℕ → ℕ} (h : ZeroLocusEvalCondition_6 L) :
    ZeroLocusEvalCondition_4 := fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_286 {L : ℕ → ℕ} (h : MvPolynomialFrameCondition_8 L) :
    MvPolynomialFrameCondition_2 := fun g => ⟨L g, h g⟩

theorem arithmeticAbelianHeights_320 {K : ℕ → ℝ → ℝ} (h : MatrixSiegelCondition_129 K) :
    MatrixSiegelCondition_110 := fun g c hc => ⟨K g c, h g c hc⟩

theorem arithmeticAbelianHeights_356 {N₀ : ℕ → ℝ → ℕ} (h : MatrixSiegelCondition_173 N₀) :
    MatrixSiegelCondition_182 := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem arithmeticAbelianHeights_272 {N₀ : ℕ → ℕ} (h : MatrixSiegelCondition_131 N₀) :
    MatrixSiegelCondition_111 := fun g => ⟨N₀ g, h g⟩

def minFactorial (g : ℕ) : ℝ :=
  min (factorialInProof_83 arithmeticAbelianHeights_33 g) (1 / 2)

def maxCardExp (g : ℕ) : ℕ :=
  2 * max (cardExp g (minFactorial g)) 1

def maxExp_2 (g : ℕ) : ℕ :=
  2 * max (expInProof_28 g (minFactorial g)) 1

def maxExp_4 (g : ℕ) : ℕ :=
  maxCardExp g * maxExp_2 g

def maxMinFactorial (g : ℕ) : ℕ :=
  max (⌈2 * arithmeticAbelianHeights_219 g (minFactorial g)⌉₊ + 1) 1

theorem minFactorial_3 (hH : ArithmeticAbelianHeightsCondition_122) (hM : FactorialCondition_14)
    (hS : MinCondition_3) : ArithmeticAbelianHeightsCondition_26 minFactorial :=
  hS _ castToBlocks_2 (hM _ hH) eqZeroOrPosOneMem

theorem minFactorialCardExp (hH : ArithmeticAbelianHeightsCondition_122)
    (hM : FactorialCondition_14) (hS : MinCondition_3)
    (hR : CardExpCondition_3) (hF : MaxCondition_36) :
    MatrixSiegelCondition_143 maxCardExp :=
  hF minFactorial cardExp castToBlocks_2
    (minFactorial_3 hH hM hS) hR
    (eqZeroOrPosSubsingleton castToBlocks_2
      (hspanEqZeroOrPos castToBlocks_2 differentiableExpTsumCongr
        haNe lamBoundAlgebraMap) sumBoundCard_2)

theorem maxExp_6 (hH : ArithmeticAbelianHeightsCondition_122)
    (hM : FactorialCondition_14) (hS : MinCondition_3) (hD : ExpCondition_23)
    (hC : MaxCondition_22) : ClosureMatrixSiegelCondition maxExp_2 :=
  hC minFactorial expInProof_28 castToBlocks_2 (minFactorial_3 hH hM hS)
    (hspanEqZeroOrPos castToBlocks_2 differentiableExpTsumCongr
      haNe lamBoundAlgebraMap) sumBoundCard_2 hD

theorem maxExp_3 (argumentInProof : MvPolynomialAevalCondition_12) (hH : ArithmeticAbelianHeightsCondition_122)
    (hM : FactorialCondition_14) (hS : MinCondition_3)
    (hR : CardExpCondition_3) (hF : MaxCondition_36)
    (hD : ExpCondition_23) (hC : MaxCondition_22) (hI : ArithmeticAbelianHeightsCondition_166) :
    ZeroLocusEvalCondition_5 maxExp_4 :=
  hI _ _ (mvPolynomialSubmodule_3 sumBoundCard_2) argumentInProof
    (minFactorialCardExp hH hM hS hR hF) sumBoundCard_2
    (maxExp_6 hH hM hS hD hC) isPrimeGinj
    hliftZeroLocus
    (hconnReplace evalMvPolynomial_2 hdiffHbound)
    hpresHdisc

theorem minFactorial_4 (hH : ArithmeticAbelianHeightsCondition_122) (hM : FactorialCondition_14)
    (hS : MinCondition_3) (hK : ArithmeticAbelianHeightsCondition_328)
    (hP : ArithmeticAbelianHeightsCondition_117) (hT : MaxCondition_26) :
    MatrixSiegelCondition_131 maxMinFactorial :=
  hT minFactorial _ castToBlocks_2 (minFactorial_3 hH hM hS)
    (hP _ differentiableExpTsumCongr haNe tsumMulTsumOfSummableNormToFun hK)
    toBlocksCast_2

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
