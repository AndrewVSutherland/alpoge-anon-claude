module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.KerCongr
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

section Elements
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem directSumSubmodulesIdentity_27 {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.directSum B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, arithmeticActionEqEval]
    refine Submodule.add_mem _ (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx.1, rfl⟩) ?_
    exact (SubmoduleSystem.Sub.iffIffConst.1 hB) hx.2
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro a ha
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [arithmeticActionIdentity_6, arithmeticActionEqEval]
      ext k
      simp

theorem directSumSubmodulesEqBot (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.directSum B ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols G 1) ⊥ ⊓
        SubmoduleSystem.Sub.comap (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, Submodule.mem_bot,
    arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show arithmeticAction A.M.W G 0 + 0 = 0
    simp

theorem directSumSubmodulesBound_3 {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.directSum (S'.map G) ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro a ha
  refine SubmoduleSystem.Sub.specIffTop.2 ⟨Sum.elim a (-(arithmeticAction A.M.W G a)), ?_, ?_⟩
  · simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3,
      Submodule.mem_bot, arithmeticActionIdentity_6, arithmeticActionEqEval]
    refine ⟨⟨(SubmoduleSystem.Sub.iffIffConst.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (SubmoduleSystem.Sub.specIffTop.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero]
    simp

end Elements

theorem degBoundInProof_6 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (hCoeffLeN : StepLogCondition_2 (intMatrixCast ℚ g) N) :
    d.deg S - d.deg S' - (FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank S') * Real.log N -
        3 * lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (ArithmeticGaussianGeometry.rationalImage g S) - d.deg (ArithmeticGaussianGeometry.rationalImage g S') := by
  classical
  set G : Matrix κ ι ℚ := intMatrixCast ℚ g with hGdef
  set B : A.M.Sub κ := ArithmeticGaussianGeometry.rationalImage g S' with hBdefImpl
  set X : A.M.Sub (ι ⊕ κ) := ArithmeticGaussianGeometry.directSumSubspace S B with hAlgebraMapEqEval
  have hB : A.IsStepGenerated B := ArithmeticGaussianGeometry.subInProof_16 _ hS'
  have hX : A.IsStepGenerated X := ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules hS hB
  have hBle : B ≤ S.map G := SubmoduleSystem.Sub.monoIdentity _ hle
  have hFromCols_2 : FiniteMassSubmoduleSystem.rank B = FiniteMassSubmoduleSystem.rank S' := WordSumSumSumCommTheory.evalDistinctIdentity_2 hg S'
  have hLogEqMulZero : FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.rationalImage g S) = FiniteMassSubmoduleSystem.rank S := WordSumSumSumCommTheory.evalDistinctIdentity_2 hg S
  have inlInr : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.matrixIdentity_171 hS hB G (1 : Matrix κ κ ℚ) inlInr
  set matrixGt_3 : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with hNormEqLtOfLeOfLt
  have hnorm : StepLogCondition_2 matrixGt_3 N := by
    intro k j
    cases j with
    | inl i => simpa [hNormEqLtOfLeOfLt] using hCoeffLeN k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [hNormEqLtOfLeOfLt]
      · simp [hNormEqLtOfLeOfLt, Matrix.one_apply_ne hk]
  have hSubmoduleMembership_5 : X.map matrixGt_3 ≤ S.map G := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [hAlgebraMapEqEval, SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, hNormEqLtOfLeOfLt, arithmeticActionIdentity_6, actIdentity, arithmeticActionEqEval]
    refine Submodule.add_mem _ (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (SubmoduleSystem.Sub.iffIffConst.1 hBle) hx.2
  have hSizeIdentity_2 : FiniteMassSubmoduleSystem.rank (X.map matrixGt_3) ≤ FiniteMassSubmoduleSystem.rank S := (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hSubmoduleMembership_5).trans_eq hLogEqMulZero
  have bN := d.logCardLe hX hNpos hnorm
  have wittVector_5 := d.matrixLeCard (X := X ⊓ SubmoduleSystem.Sub.comap matrixGt_3 ⊥)
    (ArithmeticGaussianGeometry.submoduleSystemInf hX (ArithmeticGaussianGeometry.comapSubmoduleSub _ ArithmeticGaussianGeometry.subInProof_21))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with ht1Impl
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have hMatrixIdentity_158 : intMatrixCast ℚ t1 = Matrix.fromCols G 1 := by rw [ht1Impl, MatrixDegreeCalculus.matrixIdentity_118, MatrixDegreeCalculus.oneIdentity_8]
  have hMatrixIdentity_49 : intMatrixCast ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, MatrixDegreeCalculus.matrixIdentity_118, MatrixDegreeCalculus.oneIdentity_8, MatrixDegreeCalculus.matrixEqZero_27]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols G 1) ⊥ with hLogIdentity_4
  have hK : A.IsStepGenerated K := ArithmeticGaussianGeometry.submoduleSystemInf hX (ArithmeticGaussianGeometry.comapSubmoduleSub _ ArithmeticGaussianGeometry.subInProof_21)
  have v1 : d.rationalMapDegreeDefect X (Matrix.fromCols G 1) = d.integralMapDegreeDefect X t1 := by rw [← hMatrixIdentity_158, d.integralIdentityIdentity_4 hX]
  have v2 : d.rationalMapDegreeDefect K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.integralMapDegreeDefect K pr := by
    rw [← hMatrixIdentity_49, d.integralIdentityIdentity_4 hK]
  have himg1 : ArithmeticGaussianGeometry.rationalImage t1 X = ArithmeticGaussianGeometry.rationalImage g S := by
    show X.map (intMatrixCast ℚ t1) = S.map G
    rw [hMatrixIdentity_158]; exact directSumSubmodulesIdentity_27 G hBle
  have hker1 : ArithmeticGaussianGeometry.restrictedKernel t1 X = K := by
    show X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t1) ⊥ = K
    rw [hMatrixIdentity_158]
  have hBotIdentity_4 : ArithmeticGaussianGeometry.restrictedKernel pr K = ⊥ := by
    show K ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ pr) ⊥ = ⊥
    rw [hMatrixIdentity_49]; exact directSumSubmodulesEqBot S B G
  have hLogEqBy_101 : FiniteMassSubmoduleSystem.rank K = FiniteMassSubmoduleSystem.rank S' := by
    have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.fromCols G 1) X
    rw [directSumSubmodulesIdentity_27 G hBle] at h1
    have h2 : FiniteMassSubmoduleSystem.rank X = FiniteMassSubmoduleSystem.rank S + FiniteMassSubmoduleSystem.rank B := FiniteMassSubmoduleSystem.rank_directSum S B
    have h3 : FiniteMassSubmoduleSystem.rank (S.map G) = FiniteMassSubmoduleSystem.rank S := hLogEqMulZero
    rw [hLogIdentity_4]; linarith
  have hEvalDistinctIdentity_3 : ArithmeticGaussianGeometry.rationalImage pr K = S' := by
    have hle' : S' ≤ ArithmeticGaussianGeometry.rationalImage pr K := by
      show S' ≤ K.map (intMatrixCast ℚ pr)
      rw [hMatrixIdentity_49]; exact directSumSubmodulesBound_3 hle G
    have hAckMembershipIdentity_2 : FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.rationalImage pr K) ≤ FiniteMassSubmoduleSystem.rank S' := by
      have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ pr) K
      have h2 : K ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ pr) ⊥ = ⊥ := hBotIdentity_4
      rw [h2, FiniteMassSubmoduleSystem.rank_bot] at h1
      show FiniteMassSubmoduleSystem.rank (K.map (intMatrixCast ℚ pr)) ≤ FiniteMassSubmoduleSystem.rank S'
      linarith
    exact (FiniteMassSubmoduleSystem.aEqB_4 hle' hAckMembershipIdentity_2).symm
  have hDegIdentity_4 : d.deg X = d.deg S + d.deg B := d.directSum S B hS hB
  have hτ1 := WordSumSumSumCommTheory.valueNonneg_29 t1 hX
  have hτ2 := WordSumSumSumCommTheory.valueNonneg_29 pr hK
  have e1 : d.integralMapDegreeDefect X t1 = d.deg S + d.deg B - d.deg K - d.deg (ArithmeticGaussianGeometry.rationalImage g S) + A.globalImageDefect t1 X := by
    unfold ArakelovDegree.integralMapDegreeDefect; rw [hker1, himg1, hDegIdentity_4]
  have e2 : d.integralMapDegreeDefect K pr = d.deg K - d.deg S' + A.globalImageDefect pr K := by
    unfold ArakelovDegree.integralMapDegreeDefect; rw [hBotIdentity_4, hEvalDistinctIdentity_3, MatrixDegreeCalculus.degEqZero d]; ring
  have differentiableOnEqExp : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [SubmoduleSystem.Sub.matrixEqS, hFromCols_2, differentiableOnEqExp, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have hCardIdentity_184 : lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) :=
    monotoneInProof_4 (by omega)
  have hCardIdentity_164 : lamBinEntropy (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [hCardIdentity_164] at bN
  have hLogBound_38 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hMatrixGtIdentity_4 : FiniteMassSubmoduleSystem.rank (X.map matrixGt_3) * Real.log N ≤ FiniteMassSubmoduleSystem.rank S * Real.log N :=
    mul_le_mul_of_nonneg_right hSizeIdentity_2 hLogBound_38
  nlinarith [hτ1, hτ2, bN, wittVector_5, key, hCardIdentity_184, hMatrixGtIdentity_4]

end ZeroFreeHalfPlane
