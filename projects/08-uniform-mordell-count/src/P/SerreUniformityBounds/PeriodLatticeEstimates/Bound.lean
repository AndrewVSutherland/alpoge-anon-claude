import P.SzpiroConjecture.MinimalDiscriminants.OneBound
import P.SerreUniformityBounds.JInvariantValuations.PowGt
import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem

namespace Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7

open AbcStatement Corollaries Corollaries.WeierstrassCurveBaseChangeTheory Corollaries.EllipticTranscendence

theorem hderivHP_3 : WeierstrassCurvePeriodPairCondition_2 := hderivHP derivWeierstrassPDerivWeierstrass

theorem hevenLatticeHdescHbasis : FInProof_2 :=
  have hn := hevenLattice derivWeierstrassPDerivWeierstrass
  hdescHbasis twoCubicBaseChange
    (baseChangeToAffine_4 algebraicIndepOnAlgebraic) hcardAddSubgroup
    (hcardHprod
      (hLMaxPos cRelationLinearCombination
        (hsurjLattice hderivHP_3 hn periodPairMemLattice)
        corollariesInProof_75 corollariesInProof_34)
      (castNeZeroNeZero_2 cRelationLinearCombination hderivHP_3 hn periodPairPeriodPair))

theorem irredInProof_3 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ ZModMatrixCondition W p) :
    heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80 := by
  simpa [corollariesInProof_10] using corollariesInProof_83 F W p hΔ hp h3 h

def arithmeticInProof_156 (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem relativeInequalityAt_8 (d n : ℕ) : RelativeInequalityAt d (1 / (n + 1)) (arithmeticInProof_156 d n) := Arithmetic.explicitRelativeAbc d n

theorem relativeInequalityAt_36 (d : ℕ) : RelativeInequalityAt d (1 / 100) (arithmeticInProof_156 d 99) := by
  have h := relativeInequalityAt_8 d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := explicitInequalities_3 (10 ^ 700) 120 d (arithmeticInProof_156 d 99) D

theorem boundInProof_4 (hS : RelativeInequalityAtCondition_4) (hI : NumberFieldWeierstrassCurveCondition_26) (hF : NumberFieldWeierstrassCurveCondition_13)
    (hE : CorollariesCondition_34) : NumberFieldWeierstrassCurveCondition_4 bound ∧ WeierstrassCurvePrimeCondition_3 (bound 1 1) :=
  powGt_38 hS hI hF hE _ relativeInequalityAt_36

end Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7
