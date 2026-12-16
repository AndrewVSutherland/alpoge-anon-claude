module
public import P.SmallPlaneModels.BranchClasses.Small
public import P.SmallPlaneModels.AdmissibleFamilies.InlConditionLamCondition
public import P.SmallPlaneModels.AdmissibleFamilies.UEqZero

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

def BasisBranchData.reductionInProof (s : BasisBranchData) : ℕ := 4 * s.σ.irredInProof ^ 2

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) (A B : s.σ.Γ)

def arithmeticInProof_58 (_C : PairHeightOneSpectrumRangeLaData la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  arithmeticInProof_11 e (la B) j / arithmeticInProof_11 e (la A) 0

def arithmeticInProof_65 : X.K := C.arithmeticInProof_58 A B 0 ^ s.σ.irredInProof * C.existsIsRelPrimePderiv B

abbrev metricStrictBound : X.F[X] := resultantDerivative s.σ.irredInProof (C.G A)

abbrev fieldIdentityInl_2 : X.F[X][Y] := (C.fieldIdentity (.inl A)).rangeMonomial (C.arithmeticInProof_65 A B)

abbrev coeffInProof_15 : X.F := (((C.fieldIdentityInl_2 A B).coeff 0).coeff (s.σ.irredInProof * s.σ.irredInProof))⁻¹

abbrev polynomialCoeff : X.F[X] := Polynomial.C (C.coeffInProof_15 A B) * (C.fieldIdentityInl_2 A B).coeff 0

structure DegreeLtDegreeAevalAevalReduction (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.irredInProof
  eq : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N = u

structure NumDenNEqReductionData (P : ModelMvPolynomialDualIsHomogeneous X.F) : Prop where
  num : C.DegreeLtDegreeAevalAevalReduction A P.num (C.arithmeticInProof_58 A B 1 * C.existsIsRelPrimePderiv A)
  den : C.DegreeLtDegreeAevalAevalReduction A P.den (C.arithmeticInProof_58 A B 0 * C.existsIsRelPrimePderiv A)
  n_eq : P.n = C.metricStrictBound A ^ s.reductionInProof
  nonzero : CoeffCondition_11 P.hNBound_2 P.hSizeLeN_4 P.n
  polar : C.DegreeLtDegreeAevalAevalReduction A P.hSizeLeN_2 (aeval (C.toAffinePoint_4 A) P.n / C.existsIsRelPrimePderiv A ^ s.σ.irredInProof)
  eqn : P.χ = C.fieldIdentityInl_2 A B
  lcInv : P.lcInv = C.coeffInProof_15 A B
  wronskian : C.DegreeLtDegreeAevalAevalReduction A P.hSizeLeN_3 (aeval (C.toAffinePoint_4 A) (P.n * P.lcInvCoeff ^ s.reductionInProof) /
    aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.lcInvCoeff ^ s.reductionInProof).degree
  normIdentity_2 : P.lcInvCoeff ^ s.reductionInProof ∣ 1 - P.a * P.n

structure HeightOneSpectrumMonicPolynomialData {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) (C.polynomialCoeff A B)
  coprime : ∃ m n : (X.place l hl).reduction.valuationSubringInProof_11[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.existsCharZeroIsAlgClosed_2) = (C.polynomialCoeff A B).map (algebraMap X.F X.existsCharZeroIsAlgClosed_2) ∧
    n.map (algebraMap _ X.existsCharZeroIsAlgClosed_2) = (C.metricStrictBound A).map (algebraMap X.F X.existsCharZeroIsAlgClosed_2)
  ratFuncMembership : ∀ j, algebraMap X.K X.L (C.arithmeticInProof_58 A B j) ∈ (X.place l hl).reduction.W
  hPlaceEqOne_2 : (X.place l hl).reduction.valuationValueGroup (algebraMap X.K X.L (C.arithmeticInProof_58 A B 0)) = 1
  redEqWithZero :
    (X.place l hl).reduction.valuationValueGroup (algebraMap X.K X.L (derivationRatFunc X.F (C.toAffinePoint_4 A) (C.toAffinePoint_4 B))) = 1

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
