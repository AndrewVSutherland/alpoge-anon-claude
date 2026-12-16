module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow3
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentityChart

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (h : C.ValuationFilterCondition_3 J b)
  {A B : s.σ.Γ} {P : ModelMvPolynomialDualIsHomogeneous X.F} (hP : C.NumDenNEqReductionData A B P)
include hG hs h

theorem ValuationFilterCondition_3.sizeMaxLeJump_11 {f : BranchCarrier s.σ.g → X.K} {t : CoreBranchComputableGtBranchData s X.F} (ht : C.SpecCommRingCatCondition f t)
    (hf : ∀ a, X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) a.1.1 b (f a)) (A : s.σ.Γ) (a : BranchCarrier s.σ.g) :
    (sizeMax X.F J).finsuppEqAdd.size (t.polynomialMvPolynomial_4 A (s.basis a) %ₘ t.kerEqIdeal A) ≤ jump^[4] G b := by
  rw [ht.kerEqIdeal A]
  set N := t.polynomialMvPolynomial_4 A (s.basis a)
  have hu : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N = (C.fieldIdentity (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.polynomialMvPolynomial_4 A a
    obtain ⟨-, hinv⟩ := C.functionFieldDistinct (.inl A)
    change _ = f a * (C.existsIsRelPrimePderiv A ^ s.σ.irredInProof * derivationRatFunc X.F (C.toAffinePoint_4 A) X.x) ^ a.1.1
    change derivationRatFunc X.F (C.toAffinePoint_4 A) X.x * derivationRatFunc X.F X.x (C.toAffinePoint_4 A) = 1 at hinv
    calc aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N
        = aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N *
            (derivationRatFunc X.F (C.toAffinePoint_4 A) X.x * derivationRatFunc X.F X.x (C.toAffinePoint_4 A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N * derivationRatFunc X.F X.x (C.toAffinePoint_4 A) ^ a.1.1) *
            derivationRatFunc X.F (C.toAffinePoint_4 A) X.x ^ a.1.1 := by ring
      _ = f a * C.existsIsRelPrimePderiv A ^ (a.1.1 * s.σ.irredInProof) * derivationRatFunc X.F (C.toAffinePoint_4 A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.irredInProof]; ring
  have hk : a.1.1 ≤ G^[5] b := finsuppBound hG (i := 0) hs.model.genusImpl a.1
  have hBernoulliEqBernoulli'EqZeroOfOdd : b ≤ G^[5] b := hG.bLePow 5 b
  have htrivImpl := ValuationFilterCondition_3.triv hG (hs.mono hBernoulliEqBernoulli'EqZeroOfOdd) (h.mono hBernoulliEqBernoulli'EqZeroOfOdd) A (.inl A) hk ((hf a).mono hBernoulliEqBernoulli'EqZeroOfOdd)
  have hH := hG.valuationConditionEffectiveForm 3
  have h5 : G^[5] b ≤ jump^[3] G b := hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : jump^[3] G (G^[5] b) ≤ (jump^[3] G)^[2] b := by
    exact hH.1 h5
  have finsuppSingle_53 : C.PolyCondition J A ((jump^[3] G)^[2] b) (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N) := by
    rw [hu]
    exact htrivImpl.mono hmono
  have hred := ValuationFilterCondition_3.sizeMaxLeJump_8 hG (h.mono (hH.bLePow 2 b)) (C.aevalAevalInProof_2 A N) finsuppSingle_53
  exact hG.xLeEffectiveForm_3 (n := 3) (by norm_num) (hG.xLeEffectiveForm_4 (k := 1) (by norm_num) hred)

include hP

theorem ValuationFilterCondition_3.sizeMaxLeJump_9 : (sizeMax X.F J).finsuppEqAdd.size P.hSizeLeN_3 ≤ jump^[5] G b := by
  have hH := hG.valuationConditionEffectiveForm 4
  have hn : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.n ≤ (jump^[4] G)^[1] b :=
    hG.xLeEffectiveForm_2 (k := 1) (ValuationFilterCondition_3.sizeMaxLeJump_2 hG hs h hP) (by norm_num)
  have hpn : (sizeMax X.F J).starRingEndEqPadicAlgCl.size (P.lcInvCoeff ^ s.reductionInProof) ≤ (jump^[4] G)^[1] b :=
    ValuationFilterCondition_3.sizeMaxLeJump_5 hG hs h hP
  have hden : (sizeMax X.F J).finsuppEqAdd.size P.den ≤ (jump^[4] G)^[1] b :=
    hG.xLeEffectiveForm_2 (k := 2) (ValuationFilterCondition_3.sizeMaxLeJump_6 hG h hP) (by norm_num)
  have hnum : (sizeMax X.F J).finsuppEqAdd.size P.num ≤ (jump^[4] G)^[1] b :=
    hG.xLeEffectiveForm_2 (k := 2) (ValuationFilterCondition_3.sizeMaxLeJump_3 hG h hP) (by norm_num)
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ (jump^[4] G)^[1] b := hG.xLeEffectiveForm_5 4 (h.kerEqIdeal A)
  have hW := (sizeMax X.F J).sizeLePow_15 hH hE hden hnum
  have hp := (sizeMax X.F J).starRingEndEqPadicAlgCl.mulLeMax hH hn hpn
  have hx : SizeMaxSizeCondition X.F J (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) ((jump^[4] G)^[1 + 1] b) (C.toAffinePoint_4 A) :=
    SizeMaxSizeCondition.left hH
  have ha := SizeMaxSizeCondition.aeval hH hx hp
  have hw : SizeMaxSizeCondition X.F J (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) ((jump^[4] G)^[1 + 20] b)
      (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) P.den P.num)) :=
    SizeMaxSizeCondition.eval hW
  have hd := SizeMaxSizeCondition.evalLePow hH (SizeMaxSizeCondition.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have hred := ValuationFilterCondition_3.sizeMaxLeJump_8 hG (h.mono (hH.bLePow _ b)) hP.wronskian hd
  exact hG.xLeEffectiveForm_3 (n := 1 + 20 + 1 + 1) (by norm_num) (hG.xLeEffectiveForm_4 (k := 1) (by norm_num) hred)

theorem ValuationFilterCondition_3.sizeMaxLeJump_12 (hm : (C.polynomialCoeff A B).Monic) : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.a ≤ jump^[5] G b := by
  have hH := hG.valuationConditionEffectiveForm 4
  have hmonImpl : (P.lcInvCoeff ^ s.reductionInProof).Monic := by
    rw [hP.eqnLcInvEq]
    exact hm.pow _
  have hn : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.n ≤ (jump^[4] G)^[1] b :=
    hG.xLeEffectiveForm_2 (k := 1) (ValuationFilterCondition_3.sizeMaxLeJump_2 hG hs h hP) (by norm_num)
  have hpn : (sizeMax X.F J).starRingEndEqPadicAlgCl.size (P.lcInvCoeff ^ s.reductionInProof) ≤ (jump^[4] G)^[1] b :=
    ValuationFilterCondition_3.sizeMaxLeJump_5 hG hs h hP
  exact hG.xLeEffectiveForm_3 (n := 1 + 16) (by norm_num) (sizeMaxLePow_7 hH hmonImpl hP.degree_lt hP.normIdentity_2 hpn hn)

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
