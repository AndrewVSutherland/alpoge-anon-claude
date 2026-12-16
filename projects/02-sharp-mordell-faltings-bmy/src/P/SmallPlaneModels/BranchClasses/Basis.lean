module
public import P.SmallPlaneModels.BranchClasses.Subfield
public import P.SmallPlaneModels.BranchClasses.ChartAeval
public import P.SmallPlaneModels.BranchClasses.UnionLcInv
public import P.SmallPlaneModels.DifferentialsAndResidues.MonicEqnRangeNumData

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def ModelMvPolynomialDualIsHomogeneous.mapRingHomNum (P : ModelMvPolynomialDualIsHomogeneous A) (b : CoreBranchComputableGtBranchData s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* TruncatedWittVectorCarrier p T) : NumDenMapRingHomData p T where
  G := (b.kerEqIdeal c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (toFunCoeff.comp g)
  m := (P.lcInvCoeff ^ e).map (toFunCoeff.comp g)
  a := P.a.map (toFunCoeff.comp g)
  U := P.hSizeLeN_3.map (mapRingHom (toFunCoeff.comp g))

def ModelMvPolynomialDualIsHomogeneous.basisInProof_2 (P : ModelMvPolynomialDualIsHomogeneous A) (b : CoreBranchComputableGtBranchData s A) (c : s.σ.Γ) (i j : BranchCarrier s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.polynomialMvPolynomial_4 c (s.basis i) %ₘ b.kerEqIdeal c) ^ m * (b.polynomialMvPolynomial_4 c (s.basis j) %ₘ b.kerEqIdeal c) * P.hSizeLeN_2 ^ r

variable {b : CoreBranchComputableGtBranchData s A} {P : ModelMvPolynomialDualIsHomogeneous A} {c c' : s.σ.Γ} {e : ℕ} {x : IsPointWittVectorCondition p A}

private theorem mapRingHomIdentity_37 (x : IsPointWittVectorCondition p A) (Q : A[X][Y]) :
    natDegreeMapLeArithmetic (Q.map (mapRingHom x.matrixInProof_168)) = Q.map (mapRingHom x.existsPresheafStalk) := by
  rw [natDegreeMapLeArithmetic, Polynomial.map_map, mapRingHom_comp, x.matrixIdentity_391]

namespace CoreCommRingAlgebraCoreData

variable (C : CoreCommRingAlgebraCoreData b x) (c : s.σ.Γ)

private theorem redIdentity_25 : C.M.red (C.matrixCore.chartImpl c).x = (b.toFunAdditive x.existsPresheafStalk).toAffinePoint_7 C.aevalEqAlgebraMap c := by
  rw [C.matrixCore.redIdentity_11, CoreCommRingAlgebraCoreData.matrixEqCore, C.specIdentity_5, C.polynomialIdentityIffValuation]

private theorem redIdentity_31 : C.M.red (C.matrixCore.chartImpl c).y = (b.toFunAdditive x.existsPresheafStalk).toAffinePoint_20 C.aevalEqAlgebraMap c := by
  rw [C.matrixCore.redIdentity_12, CoreCommRingAlgebraCoreData.matrixEqCore, C.specIdentity_5, C.polynomialIdentityIffValuation]

private theorem matrixCoreIdentity : natDegreeMapLeArithmetic (C.matrixCore.chartImpl c).G = (b.toFunAdditive x.existsPresheafStalk).kerEqIdeal c := by
  rw [C.matrixCore.chartIdentity_6, DepTauCardDepData.aevalAevalEq, CoreCommRingAlgebraCoreData.matrixEqCore]

end CoreCommRingAlgebraCoreData

private theorem CoreCommRingAlgebraCoreData.isUnitAevalAeval_3 (C : CoreCommRingAlgebraCoreData b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.matrixCore.chartImpl c).x (C.matrixCore.chartImpl c).y ((b.toFunAdditive x.matrixInProof_168).polynomialMvPolynomial_4 c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, hvImpl⟩ := C.matrixCore.aevalAevalEqEvalEval c
  have hu := C.matrixCore.isUnitAevalAeval c'
  rw [show DepTauCardDepData.aevalAevalInProof_3 (b.toFunAdditive x.matrixInProof_168).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (DepTauCardDepData.chartSize_2 (b.toFunAdditive x.matrixInProof_168).core (s.σ.s c' 0)) from rfl, hvImpl] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.matrixMatrixCore (h : P.LeadingDenominatorCondition b c c' e) (he : 0 < e) (C : CoreCommRingAlgebraCoreData b x) :
    (P.mapRingHomNum b c e x.matrixInProof_168).MonicEqnRangeNumData (C.matrixCore.chartImpl c) (C.matrixCore.chartImpl c') := by
  have hn : (P.mapRingHomNum b c e x.matrixInProof_168).n = (P.toFunAdditive x.existsPresheafStalk).n := by
    show P.n.map (toFunCoeff.comp x.matrixInProof_168) = P.n.map x.existsPresheafStalk
    rw [x.matrixIdentity_391]
  have hr := h.map x.existsPresheafStalk
  refine ⟨(CoreBranchComputableGtBranchData.mapRingHomIdentity b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.redIdentity_25, C.redIdentity_31, C.matrixCoreIdentity]
    exact (b.toFunAdditive x.existsPresheafStalk).chartInProof_3 C.aevalEqAlgebraMap c
  · set u := (C.matrixCore.chartImpl c).x
    set v := (C.matrixCore.chartImpl c).y
    obtain ⟨q, hq⟩ := (h.map x.matrixInProof_168).fraction
    have hz : aevalAeval u v ((b.toFunAdditive x.matrixInProof_168).kerEqIdeal c) = 0 := (C.matrixCore.chartImpl c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.matrixCore.chartEqAevalAeval c c'
    refine (C.isUnitAevalAeval_3 c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.toFunAdditive x.matrixInProof_168).den) = _ * aevalAeval u v (P.toFunAdditive x.matrixInProof_168).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.matrixCore.chartImpl c').x]
    exact congrArg (· * _) hx
  · exact (h.matrixDet_4.orderEqLeadingCoeff.pow e).map _
  · rw [hn]
    exact hr.nonzero.lamNeZero
  · simpa [ModelMvPolynomialDualIsHomogeneous.mapRingHomNum] using Polynomial.map_dvd (toFunCoeff.comp x.matrixInProof_168) h.normIdentity_2
  · intro Q hQx hNatDegreeEqLeAntisymm
    rw [C.redIdentity_25] at hQx hNatDegreeEqLeAntisymm
    rw [hn] at hNatDegreeEqLeAntisymm
    unfold MonicMonicAevalEqZeroAevalAevalData.ValuationCondition
    rw [C.redIdentity_25, C.redIdentity_31, C.matrixCoreIdentity]
    exact hr.oneBoundMonic C.aevalEqAlgebraMap hQx hNatDegreeEqLeAntisymm
  · intro Q hQ
    rw [C.redIdentity_25, hn] at hQ
    unfold MonicMonicAevalEqZeroAevalAevalData.ValuationCondition
    rw [C.redIdentity_25, C.redIdentity_31, C.matrixCoreIdentity]
    exact hr.chartAeval C.aevalEqAlgebraMap he hQ
  · rw [C.redIdentity_25, C.redIdentity_31]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.toFunAdditive x.existsPresheafStalk).chartInProof_3 C.aevalEqAlgebraMap c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_7 C.aevalEqAlgebraMap c)
      ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_20 C.aevalEqAlgebraMap c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [ModelMvPolynomialDualIsHomogeneous.mapRingHomNum]
    rw [mapRingHomIdentity_37, mapRingHomIdentity_37, mapRingHomIdentity_37, x.matrixIdentity_391,
      ← CoreBranchComputableGtBranchData.mapRingHomIdentity]
    rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq] at e1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem powEqSubring_4 {K : Type} [Field K] {siImpl sj subringInProof_24 matrixCons d gy u casesZero : K} {wi matrixSingle m r k : ℕ}
    (hd : d ≠ 0) (ha : subringInProof_24 * d ^ wi = siImpl * gy ^ (wi * k)) (hb : matrixCons * d ^ matrixSingle = sj * gy ^ (matrixSingle * k))
    (fMembership : gy ^ k * u = casesZero) (hm : wi * m + matrixSingle = r) :
    siImpl ^ m * sj / d ^ r * casesZero ^ r = subringInProof_24 ^ m * matrixCons * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← fMembership]
  calc siImpl ^ m * sj * (gy ^ k * u) ^ r = (siImpl * gy ^ (wi * k)) ^ m * (sj * gy ^ (matrixSingle * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (subringInProof_24 * d ^ wi) ^ m * (matrixCons * d ^ matrixSingle) * u ^ r := by rw [ha, hb]
    _ = subringInProof_24 ^ m * matrixCons * u ^ r * d ^ r := by rw [← hm]; ring

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.subfieldEqMatrix (h : P.LeadingDenominatorCondition b c c' e) (he : 0 < e) (C : CoreCommRingAlgebraCoreData b x)
    {i j : BranchCarrier s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.subfieldInProof_25 i j m = (P.mapRingHomNum b c e x.matrixInProof_168).valueImpl
      ((P.basisInProof_2 b c i j m (p + 1)).map (mapRingHom x.existsPresheafStalk)) (p + 1) := by
  classical
  have hG : (b.kerEqIdeal c).Monic := DepTauCardDepData.monicInProof b.core c
  have hB : (P.basisInProof_2 b c i j m (p + 1)).map (mapRingHom x.existsPresheafStalk) =
      ((b.toFunAdditive x.existsPresheafStalk).polynomialMvPolynomial_4 c (s.basis i) %ₘ (b.toFunAdditive x.existsPresheafStalk).kerEqIdeal c) ^ m *
        ((b.toFunAdditive x.existsPresheafStalk).polynomialMvPolynomial_4 c (s.basis j) %ₘ (b.toFunAdditive x.existsPresheafStalk).kerEqIdeal c) *
          (P.toFunAdditive x.existsPresheafStalk).hSizeLeN_2 ^ (p + 1) := by
    simp only [ModelMvPolynomialDualIsHomogeneous.basisInProof_2, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      CoreBranchComputableGtBranchData.mapRingHomIdentity_5, CoreBranchComputableGtBranchData.mapRingHomIdentity]
    rfl
  have hn : ∀ t : C.aevalEqAlgebraMap.K, aeval t (P.mapRingHomNum b c e x.matrixInProof_168).n = aeval t (P.toFunAdditive x.existsPresheafStalk).n := by
    intro t
    show aeval t (P.n.map (toFunCoeff.comp x.matrixInProof_168)) = aeval t (P.n.map x.existsPresheafStalk)
    rw [x.matrixIdentity_391]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold CoreCommRingAlgebraCoreData.subfieldInProof_25
  refine C.family.valuationSubringEqValue C.matrixCore.mvPolynomialInProof_17 (h.matrixMatrixCore he C) ?_ (by omega) ?_
  · rw [C.specIdentity_5]
    exact C.bijectiveKerMemSubfield hm
  rw [C.redIdentity_25, C.redIdentity_31, C.specIdentity_5, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.existsPresheafStalk).polar
  have hsep := (b.toFunAdditive x.existsPresheafStalk).chartMonic_2 C.aevalEqAlgebraMap
  have hd := (iffMulIdentityOneIdentity hsep).1 (C.aevalEqAlgebraMap.cardBoundCount.chartImpl c).mvPolynomialInProof_17
  have ha := (b.toFunAdditive x.existsPresheafStalk).aevalAevalIdentity_15 C.aevalEqAlgebraMap c i
  have hb := (b.toFunAdditive x.existsPresheafStalk).aevalAevalIdentity_15 C.aevalEqAlgebraMap c j
  have hz := ((b.toFunAdditive x.existsPresheafStalk).chartInProof_3 C.aevalEqAlgebraMap c).aeval_eq_zero
  have hmodImpl : ∀ N : (ResidueGeometry.PrimeFieldClosure p)[X][Y],
      aevalAeval ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_7 C.aevalEqAlgebraMap c) ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_20 C.aevalEqAlgebraMap c)
        (N %ₘ (b.toFunAdditive x.existsPresheafStalk).kerEqIdeal c) =
      aevalAeval ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_7 C.aevalEqAlgebraMap c) ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_20 C.aevalEqAlgebraMap c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.toFunAdditive x.existsPresheafStalk).kerEqIdeal c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have fMembership := congrArg
    (aevalAeval ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_7 C.aevalEqAlgebraMap c) ((b.toFunAdditive x.existsPresheafStalk).toAffinePoint_20 C.aevalEqAlgebraMap c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at fMembership
  simp only [map_mul, map_pow, hmodImpl]
  exact powEqSubring_4 hd ha hb fMembership hm

end Arithmetic.CurveReduction
