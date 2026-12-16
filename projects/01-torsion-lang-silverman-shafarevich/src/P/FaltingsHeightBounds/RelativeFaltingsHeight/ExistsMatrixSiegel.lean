module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.TopFormModel
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HcoordHcoeff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapCoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.SubalgebraSup
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapCoord2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HprodHeightOneSpectrum
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapSmul
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.SumIdentityPowNeZero
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HemptyEval
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HeightOneSpectrumEReal
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.LogProdNormNeZeroIff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.LamBoundCexp
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.RingHomMemKer
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EqZeroOrPosIsEmpty
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MvPolynomialEval

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

theorem isPrimeInProof : MatrixSiegelCondition_62 :=
  mvPolynomialEval_20 lamBoundCexp

theorem topFormModel : MatrixSiegelCondition_29 :=
  eqZeroOrPosIsEmpty

theorem topFormModel_2 : MatrixSiegelCondition_34 :=
  ringHomMemKer

theorem existsMvPolynomial_25 {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
      RingHomKerCondition L i τ M F ρ :=
  existsMvPolynomial_14 isPrimeInProof M L i τ hτ

theorem topFormModel_9 : NumberFieldTopFormModelCondition_16 :=
  algebraMapCoord_3 sumIdentityPowNeZero

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem smulEqEReal (hs : NumberFieldTopFormModelCondition_7) (m : TopFormModel L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.eReal_2).Finite)
    (hvalImpl : ∀ w, m.eReal_2 w ≠ ⊤ ∧ m.eReal_2 w ≠ ⊥) (hreg : m.Regular) :
    (m.smul c hc).eReal = m.eReal :=
  smulIdentity_19 heightOneSpectrumEReal logProdNormNeZeroIff
    hprodHeightOneSpectrum algebraMapCoord hs m c hc hfin hvalImpl hreg

theorem eRealIdentity_8 (hc : TopFormModelENNRealCondition) (m m' : TopFormModel L K g)
    (hValuationIff : m.SubringGenCondition_3 m') : m.eReal = m'.eReal :=
  unfoldTopFormModelEq arithmeticAbelianHeights_137 subalgebraSup
    (hcoordHcoeff_4 hemptyEval) hc m m' hValuationIff

end TopFormModel

theorem existsMatrixSiegel_3 (hR : MatrixSiegelCondition_144) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
        ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
          RingHomKerCondition L i τ M F ρ ∧ ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular :=
  existsMatrixSiegel isPrimeInProof hR g

end Arithmetic.AbelianHeights
