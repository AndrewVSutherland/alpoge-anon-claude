module
public import P.SmallPlaneModels.AdmissibleFamilies.MvPolynomialEqAeval
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.DenMinpolyCondition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type} {V : LamLogCardBoundAdmissibleData hT s d Ω}
  {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (InfiniteGoodLinesPivotData s)} {o : Ω}
  {h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o} {D : BaseClassesClassesData s Λ (V.X o).F}

private theorem nEqDet {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem InfiniteGoodLinesPivotData.sizeLePow_40 {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (hG : ValuationCondition G) (t : InfiniteGoodLinesPivotData s)
    {tendstoGt_10 : BranchCarrier s.σ.g → R} {computableGt_4 : R} (ht : ∀ i, ν.size (tendstoGt_10 i) ≤ b) (hq : ν.size computableGt_4 ≤ b) (hA : A ≤ b)
    (c : BranchCarrierCarrier s.σ.g) : ν.size (t.evalIff A tendstoGt_10 computableGt_4 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.sizeLePow_10 hG (ν.sizeLePow_10 hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.derivIdealSheafIterate_pow_le hG (i := 0) hq hA)) (ν.logBound_2 hG)
  · exact ν.sizeLePow_10 hG (ν.logBound_2 hG) (ν.sizeLePow hG)
  · exact ν.logBound_2 hG

theorem PivotHeightOneSpectrumInfiniteData.DenMinpolyCondition.cardLePow (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b) (hV : V.SizePolyCentreClassesData b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.DenMinpolyCondition D) (hΛ : h.onePointInfinite = Λ) :
    D.classes.SizePolyCentreClassesData (sizeSizeZero _) (jump^[7] G b) ∧
      (∀ f, ∀ z ∈ D.cardLeN (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) f,
        (sizeMax (V.X o).F (V.J o)).size z ≤ jump^[7] G b) ∧
      ∀ f, (sizeMax (V.X o).F (V.J o)).size (D.finInf (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) f) ≤ jump^[7] G b := by
  classical
  set ν := sizeMax (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => sizeMaxIdentity x
  have hcJ : c * V.J o ≤ b * max 1 (V.J o) := by
    have hJImpl : 1 ≤ V.J o := (V.X o).oneLeMax.trans (V.size_le o)
    rw [max_eq_right hJImpl]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := sizeMaxLeN (h.logBound_14.trans hcJ)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := sizeMaxLeN (h.logLeB.trans hcJ)
  have hInvLtOneOfOneLtIdentity : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have hscImpl : ∀ l c, ν.size (h.evalIff l c) ≤ G^[1] b := fun l =>
    l.sizeLePow_40 ν hG (fun i => (hinv _).trans_le (sizeMaxIffMax.mpr ((h.hMulBound_12 i).trans hcJ))) hInvLtOneOfOneLtIdentity hA
  have hε : ∀ f, (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot).cardDepLe f).trans hG.logBound_2
  have hH : ValuationCondition (jump^[6] G) := hG.valuationConditionEffectiveForm 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ jump^[l] G b := fun hn hx hl =>
    hG.xLeEffectiveForm_2 (k := 1) (by rw [Function.iterate_one]; exact hG.xLeEffectiveForm hn hx) hl
  have hG1Impl : G^[1] b ≤ (jump^[6] G)^[1] b := by
    rw [Function.iterate_one (f := jump^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (jump^[6] G)^[n] b → x ≤ jump^[7] G b := fun hn hx =>
    hG.xLeEffectiveForm_3 hn hx
  have finiteIndexInProof_17 : ∀ f η, (D.classes.table f η).SizePolyCentreClassesData ν ((jump^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (jump^[6] G)^[1] b := hH.bLePow 1 b
    have := LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.mvPolynomialEqAeval_3 hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (hscImpl f.1 c).trans hG1Impl) (hD.table f η)
    exact ⟨fun c => hG.xLeEffectiveForm_4 le_rfl (this.eqn c), fun γ => hG.xLeEffectiveForm_4 le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => sizeLeN _, fun f η => (finiteIndexInProof_17 f η).transcendentalEqFinrank.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [BaseClassesClassesData.cardLeN, PadicValNatData.cardLeN, NumData.matrixInProof_74, rangeCoeff_4, biUnionSupport, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', ijImpl, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.computableGt_4]
      exact low (n := 2) (by norm_num) (ν.derivIdealSheafIterate_pow_le hG (hG.up (i := 0) hInvLtOneOfOneLtIdentity (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.aevalIdentityLeMax hH (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hH ((finiteIndexInProof_17 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.aevalIdentityLeMax hH ((finiteIndexInProof_17 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) ≤ b :=
        sizeMaxIffMax.mpr ((h.hMulBound_12 _).trans hcJ)
      exact low (n := 4) (by norm_num) (ν.sizeLePow_10 hG (ν.mulLeMax hG (hG.up (i := 0) ht (by norm_num))
        (ν.derivIdealSheafIterate_pow_le hG (hG.up (i := 0) hInvLtOneOfOneLtIdentity (by norm_num)) (hG.subalgebraBound (i := 0) (by norm_num)))) (ν.logBound_2 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).matrixInProof_319 (V.f o) f.1 (h.evalIff f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.onePointInfinite) with ⟨l, hl⟩ | ⟨v, hvImpl⟩
        · obtain ⟨N, hN, -⟩ := (h.pivotInProof_2 l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.infinitePlaceInProof_5 v).inverse
          exact ⟨N, by rw [← hvImpl]; exact hN⟩
      rw [hD.M f N hN j, nEqDet hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).matrixInProof_319 (V.f o) f.1 (h.evalIff f.1) l a) ≤ (jump^[6] G)^[7] b := by
        intro l a
        rw [PairHeightOneSpectrumRangeLaData.matrixInProof_319, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.aevalIdentityLeMax hH ((finiteIndexInProof_17 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (branchInProof s.σ.g 4)) ≤ (jump^[6] G)^[7] b :=
        hH.cardLePow_4 (powBoundInProof_100 hH (hH.lamInProof_2 3 hs.model.genusImpl) (hH.subalgebraBound (i := 1) (by norm_num)))
      have algebraicNumbersInr := ν.mulLeMax hH (by rw [hinv]; exact ν.valuationBound_19 hH hcard hB) (ν.sizeLePow_16 hH hcard hB pivot j)
      have he : f.1.kindInProof ≤ 1 := (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot).cardDepLe f
      have hDifferentiableAtIdentity := ν.mulLeMax hH (hH.lamInProof_2 12 hU)
        (ν.derivIdealSheafIterate_pow_le hH (hH.lamInProof_2 11 hq) (hH.subalgebraBound (x := 8 * f.1.kindInProof) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.mulLeMax hH (ν.mulLeMax hH hDifferentiableAtIdentity (hH.up ((hscImpl _ _).trans hG1Impl) (by norm_num)))
        (hH.up algebraicNumbersInr (by norm_num)))
  · rw [BaseClassesClassesData.finInf, hD.hSizeLeN, hD.computableGt_4]
    exact low (n := 3) (by norm_num) (ν.mulLeMax hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.derivIdealSheafIterate_pow_le hG (hG.up (i := 0) hInvLtOneOfOneLtIdentity (Nat.zero_le 1)) (hε f)))

end Arithmetic.CurveReduction
