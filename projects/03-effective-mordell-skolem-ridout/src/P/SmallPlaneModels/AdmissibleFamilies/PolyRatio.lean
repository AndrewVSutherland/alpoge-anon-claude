module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.Subring
public import P.SmallPlaneModels.AdmissibleFamilies.HeightOneSpectrumMonicPolynomialData
public import P.SmallPlaneModels.AdmissibleFamilies.LaL

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) (J : ℝ)

abbrev PolyCondition (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := SizeMaxSizeCondition X.F J (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) n w

structure ValuationFilterCondition_3 (n : ℕ) : Prop where
  kerEqIdeal : ∀ c, (sizeMax X.F J).finsuppEqAdd.size (C.G c) ≤ n
  poly : (sizeMax X.F J).starRingEndEqPadicAlgCl.size C.π ≤ n
  value : ∀ a, (sizeMax X.F J).size (C.a a) ≤ n
  toAffinePoint_4 : ∀ c c', C.PolyCondition J c n (C.toAffinePoint_4 c')
  toAffinePoint_5 : ∀ c c', C.PolyCondition J c n (C.toAffinePoint_5 c')
  ratio : ∀ c c' j, C.PolyCondition J c n (C.arithmeticInProof_58 c c' j)

variable {C J}

theorem ValuationFilterCondition_3.mono {m n : ℕ} (h : C.ValuationFilterCondition_3 J m) (hm : m ≤ n) : C.ValuationFilterCondition_3 J n :=
  ⟨fun c => (h.kerEqIdeal c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.toAffinePoint_4 c c').mono hm, fun c c' => (h.toAffinePoint_5 c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end PairHeightOneSpectrumRangeLaData

theorem SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData.jumpInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : BasisBranchData} {d b : ℕ} {Ω : Type}
    (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b) {V : SizeLeSizeAdmissibleAdmissibleData s d Ω} (hV : V.SizePolyCentreClassesData b) (o : Ω) :
    (V.C o).ValuationFilterCondition_3 (V.J o) (jump^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.lamInProof_2 5 hs.model.genusImpl
  have hdb : d ≤ G^[5] b := hG.lamInProof_2 5 hd
  have hcb : laInProof s.σ.g ≤ G^[5] b := powBoundInProof_242 hG (i := 0) (hG.lamInProof_2 0 hs.model.genusImpl)
  have he := V.admissibleInProof o
  have hJImpl : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump^[5] G b := fun n hn hx =>
    hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ jump^[5] G b := fun hx => hG.xLeEffectiveForm_5 5 hx
  have hE := fun c => (V.C o).rangeInProof c
  refine ⟨fun c => hJImpl (5 + 30) (by norm_num) (BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.boxGt hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.laInProof_2 hG hg hgb hdb hcb he (hE c) hcb (V.normLePow c')).mono
      (hJImpl (5 + 74) (by norm_num) le_rfl)
  · exact (BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.laInProof_3 hG hg hgb hdb hcb he (hE c) hcb (V.normLePow c')).mono
      (hJImpl (5 + 74) (by norm_num) le_rfl)
  · exact (BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.hcardUniv hG hg hgb hdb hcb he (hE c) hcb (V.normLePow c' j)
      (V.normLePow c 0)).mono (hJImpl (5 + 74) (by norm_num) le_rfl)

end Arithmetic.CurveReduction
