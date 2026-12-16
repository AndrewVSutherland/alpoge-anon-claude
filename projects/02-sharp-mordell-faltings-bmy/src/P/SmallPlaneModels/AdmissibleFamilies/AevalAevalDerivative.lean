module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeAevalAeval
public import P.SmallPlaneModels.ChartEquations.SizeLePow2
public import P.SmallPlaneModels.ChartEquations.Isomorphic2
public import P.SmallPlaneModels.ChartEquations.AevalAevalIdentity

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {E : F[X][Y]}
  (hE : TranscendentalTranscendentalMonic x y E) (submoduleSpanInProof_53 : (sizeMax F J).finsuppEqAdd.size E ≤ G^[i] b)
include hG hE submoduleSpanInProof_53

omit hG hE submoduleSpanInProof_53 in
private theorem divZeroAevalIff (d : Derivation F K K) (n : ℕ) :
    SizeMaxSizeCondition F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact SizeMaxSizeCondition.aevalIff
  · rw [div_self h0]
    exact SizeMaxSizeCondition.ackMembership

omit hG hE submoduleSpanInProof_53 [NumberField F] in
private theorem aevalAevalIdentity_24 (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (arithmeticGt_5 R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [aevalAevalIdentity_10, add_div, mul_div_assoc, mul_div_assoc]

omit hE submoduleSpanInProof_53 in
private theorem aevalAevalInProof_6 (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (sizeMax F J).finsuppEqAdd.size R ≤ G^[j] b) (hy : SizeMaxSizeCondition F J x y (G^[j + 18] b) (d y / d x)) :
    SizeMaxSizeCondition F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [aevalAevalIdentity_24]
  have commuteInProof_57 : SizeMaxSizeCondition F J x y (G^[j + 18] b) (aevalAeval x y (arithmeticGt_5 R)) :=
    SizeMaxSizeCondition.eval (hG.up ((sizeMax F J).sizeLePow_27 hG hR) (by omega))
  have hAevalAevalIdentity_4 : SizeMaxSizeCondition F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    SizeMaxSizeCondition.eval (hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG hR) (by omega))
  exact SizeMaxSizeCondition.add hG (SizeMaxSizeCondition.mul hG commuteInProof_57 (divZeroAevalIff d _))
    (SizeMaxSizeCondition.mul hG hAevalAevalIdentity_4 hy)

theorem TranscendentalTranscendentalMonic.aevalAevalDerivative_2 (d : Derivation F K K) {w : K}
    (hw : SizeMaxSizeCondition F J x y (G^[i] b) w) : SizeMaxSizeCondition F J x y (G^[i + 26] b) (d w / d x) := by
  have hSubmoduleDistinct : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.uEqZero (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.natDegreePos.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (arithmeticGt_5 E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := aevalAevalIdentity_10 d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (arithmeticGt_5 E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (arithmeticGt_5 E) := mul_div_cancel₀ _ hSubmoduleDistinct
    have h3 : d y = -(aevalAeval x y (arithmeticGt_5 E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ hSubmoduleDistinct
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have hEX : SizeMaxSizeCondition F J x y (G^[i + 16] b) (aevalAeval x y (arithmeticGt_5 E)) :=
    SizeMaxSizeCondition.eval ((sizeMax F J).sizeLePow_27 hG submoduleSpanInProof_53)
  have hAevalAevalIdentity_10 : SizeMaxSizeCondition F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    SizeMaxSizeCondition.eval (hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG submoduleSpanInProof_53) (by omega))
  have hy : SizeMaxSizeCondition F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact SizeMaxSizeCondition.mul hG (SizeMaxSizeCondition.existsCharZeroIsAlgClosed (SizeMaxSizeCondition.evalLePow hG hEX hAevalAevalIdentity_10))
      (divZeroAevalIff d _)
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hAevalAeval_15⟩ := hw
  have hw' : SizeMaxSizeCondition F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, hAevalGtElim, hAevalAeval_15⟩
  have hdP := aevalAevalInProof_6 hG d hP hy
  have hMvPolynomialIdentity_8 := aevalAevalInProof_6 hG d hQ hy
  have hkeyImpl : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff hAevalGtElim, ← hAevalAeval_15, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hkeyImpl]
  have hsub := SizeMaxSizeCondition.intermediateFieldGt hG (hdP.up hG (j := i + 21) (by omega)) (SizeMaxSizeCondition.mul hG (hw'.up hG (j := i + 20) (by omega)) hMvPolynomialIdentity_8)
  have hQs : SizeMaxSizeCondition F J x y (G^[i] b) (aevalAeval x y Q) := SizeMaxSizeCondition.eval hQ
  exact (SizeMaxSizeCondition.evalLePow hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end Arithmetic.CurveReduction
