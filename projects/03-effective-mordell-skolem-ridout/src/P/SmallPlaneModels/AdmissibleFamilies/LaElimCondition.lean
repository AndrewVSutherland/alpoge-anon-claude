module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsSize2
public import P.SmallPlaneModels.AdmissibleFamilies.BasisEqBase
public import P.SmallPlaneModels.AdmissibleFamilies.SizeLeJump
import P.SmallPlaneModels.AdmissibleFamilies.BoxGt

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem xLeJump_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x : ℕ} (hx : x ≤ jump^[2] G (G^[35] b)) :
    x ≤ jump^[6] G b := by
  have h₁ : G^[35] b ≤ (jump^[2] G)^[1] b :=
    hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (jump^[2] G)^[2] b := hG.xLeEffectiveForm_4 (k := 2) le_rfl (hx.trans ((hG.valuationConditionEffectiveForm 2).1 h₁))
  exact hG.xLeEffectiveForm_2 (hG.xLeEffectiveForm_3 (n := 2) (by norm_num) h₂) (by norm_num)

private theorem xMemSubring_8 {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ subringInProof_31 (fun _ : Unit => F) (fun _ => J) :=
  subringInProof_31.ringHomIffBind.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem BaseRedAlgebraMapOnFunData.laElimCondition {G : ℕ → ℕ} (hG : ValuationCondition G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : BaseRedAlgebraMapOnFunData g d} {J B : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K} (hX : X.AsIdealCondition_2 (laInProof g))
    (hJImpl : X.size ≤ J) (he : X.SubmoduleReductionData J e)
    (h : ∀ s : BasisBranchData, s.LinearIndependentCondition → s.SizePolyCentreClassesData (jump^[6] G b) → ∀ V : SizeLeSizeAdmissibleAdmissibleData s d Unit,
      V.SizePolyCentreClassesData (jump^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).GeneratesIntermediateFieldCondition B) :
    X.GeneratesIntermediateFieldCondition B := by
  classical
  have hcov : ∃ (la la' : TendstoFinsetSumCondition g d) (E₀ E₁ : X.F[X][Y]), X.AlgebraMapMapRingHomCondition e la E₀ ∧ X.AlgebraMapMapRingHomCondition e la' E₁ ∧
      X.ElimCondition_2 e la la' E₀ E₁ ∧
      ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L, P.valuationIdentity (algebraMap X.K X.L (arithmeticInProof_11 e la 0)) + X.singleEqMul_2 P ≤ 1 :=
    BaseRedAlgebraMapOnFunData.laLeOne hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, distInProof_12, hCoeffMemExpBound, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ TendstoFinsetSumCondition g d → TendstoFinsetSumCondition g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.AlgebraMapMapRingHomCondition e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.AlgebraMapMapRingHomCondition e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, distInProof_12⟩
      · exact ⟨_, hCoeffMemExpBound⟩
    · by_cases hga : ∃ E, X.AlgebraMapMapRingHomCondition e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, distInProof_12⟩ : ∃ E, X.AlgebraMapMapRingHomCondition e la E)
  let valuationBound_9 : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (consMatrixCharpoly (2 * (8 * g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, hOneBound_24⟩ := injectiveIdentity_7 fun i j => valuationBound_9 i = valuationBound_9 j
  obtain ⟨hinj, hallImpl⟩ := hOneBound_24 X.F valuationBound_9 fun _ _ => Iff.rfl
  have hr2Impl : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := hallImpl (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := hallImpl (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun hkkImpl => by
      rw [hkkImpl, hk₁] at hk₀
      simp [valuationBound_9] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := mulLePow_19 hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.mulLeMax (hG.subalgebraBound (x := 2) (i := 2) (by norm_num))
      (hG.derivIdealSheafIterate_pow_le hn (hG.subalgebraBound (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.add_memInProof hsq (hG.subalgebraBound (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ TendstoFinsetSumCondition g d) ≤ G^[9] b :=
    hG.cardLePow_16 (hG.cardLePow_4 (hG.subalgebraBound (x := 2) (i := 6) (by norm_num))) (cardLePow_29 hG hg₀ hd₀)
  obtain ⟨mvPowerSeries_2, _, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity, β, basis, hBasisIdentity, hIsRootEqMemRoots, hSqrtBound_3, transcendentalAlgebraMap_9, hsize⟩ :=
    basisEqBase hG (i := 9) hg (Fin 2 ⊕ TendstoFinsetSumCondition g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.factorialLeExp hsq) (by omega))
  let s : BasisBranchData := ⟨⟨g, hg, Fin 2 ⊕ TendstoFinsetSumCondition g d, Sum.inl, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩, β, basis,
    hBasisIdentity⟩
  have hsize' : s.SizePolyCentreClassesData (jump^[6] G b) :=
    hsize.mono (hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, hchart_2, arithmeticSubmoduleMatrix_87⟩ : ∃ C : PairHeightOneSpectrumRangeLaData (s := s) γ X e,
      C.π = matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) E₀)) ∧
        C.a = fun k => valuationBound_9 (first (Fin.cast hIsRootEqMemRoots k)) := by
    refine BaseRedAlgebraMapOnFunData.matrixCharpolyIdentity (s := s) γ hγ distInProof_12 hCoeffMemExpBound hC hS hSqrtBound_3 (hIsRootEqMemRoots ▸ hr2Impl)
      (hinj.comp (Fin.cast_injective hIsRootEqMemRoots)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := hallImpl (Fin.castAdd 2 i)
      refine ⟨Fin.cast hIsRootEqMemRoots.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := BaseRedAlgebraMapOnFunData.existsLaPlace hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have onePoint_33 : (sizeMax X.F J).finsuppEqAdd.size E₀ ≤ G^[5 + 30] b :=
    BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.boxGt hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (powBoundInProof_242 hG hg₀)
      he.toSpanEqSubmoduleSpanReductionData distInProof_12
  obtain ⟨hπ, hvalImpl⟩ := sizeLeJump (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) onePoint_33
  let V : SizeLeSizeAdmissibleAdmissibleData s d Unit :=
    { normLePow := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => hJImpl
      admissible := fun _ => he
      aevalMemValuationSubring := fun _ => xMemSubring_8 J _
      isRightMembership := fun _ => xMemSubring_8 J _ }
  have hV : V.SizePolyCentreClassesData (jump^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (sizeMax X.F J).starRingEndEqPadicAlgCl.size C.π ≤ _
      rw [hchart_2]
      exact xLeJump_2 hG hπ
    · show (sizeMax X.F J).size (C.a k) ≤ _
      rw [arithmeticSubmoduleMatrix_87]
      show (sizeMax X.F J).size (valuationBound_9 (first (Fin.cast hIsRootEqMemRoots k))) ≤ _
      generalize first (Fin.cast hIsRootEqMemRoots k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [valuationBound_9, Fin.append_left]
        exact xLeJump_2 hG (hvalImpl i)
      · have h0 : (sizeMax X.F J).size (valuationBound_9 (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [valuationBound_9]
          · simp [valuationBound_9]
        exact hG.xLeEffectiveForm_5 6 h0
  exact h s transcendentalAlgebraMap_9 hsize' V hV rfl rfl

end Arithmetic.CurveReduction
