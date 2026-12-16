import P.PureShimuraVarieties.RootsAndWeights.BasisFunApplyFlip
import P.PureShimuraVarieties.RootsAndWeights.AevalIdentity2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
open PureShimuraBounds.ComplexityBounds (WithTopCondition CardCondition_2 ProConditionCharPCondition MvPolynomialMulIdentityCondition ContainsSpecialLinearSubmodule le1Impl factorialBoundIdentity containsSpecialLinear_2 up b2Impl filterIff_2 algebraMapIff_2 memLiftsLiftsIffCoeffLifts subringMonoSubringCard subringCardSubringMono zeroSubSubringCard prodMembership_2 sumMemMul mulMemNonunits subringMembership_15 subringInProof_73 submoduleIff_6 submoduleMono)
open PureShimuraBounds.ComplexityBounds.LinearCombinationApplySingleCastTheory
open PureShimuraBounds.AckLeAckLtAckRightTheory (subringMono subringCard subringInProof_14 subringFderivIdentity matrixInProof_46)
theorem subfieldSubring_4 {𝔉 𝔊 : ℕ → ℕ} (hg : WithTopCondition 𝔉 𝔊) (ln : CardCondition_2 𝔉) : PureShimuraBounds.ComplexityBounds.MatrixAnalyticOnNhdCondition 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' labOfApply submoduleInProof_681 submoduleInProof_686 U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, matrixMvPolynomial_41, insertSubring, g0Impl⟩ := u
  have l := le1Impl hg.1 N₀
  have := notIsEmptyIffMem R
  obtain ⟨K, γ, α, δ, k⟩ := subfieldInProof_5 M
  obtain ⟨e', (r' : subringInProof_35 β _ e')⟩ := k.f.mulIdentity_172 (diagonalApplyExacts U')
  have q := matrixGt_27 r'
  obtain ⟨e1, e2, -⟩ := k.mulIdentity_351 r'
  obtain ⟨u1, primrecGtUnpair, wittVector, u4⟩ := u.sub
  obtain ⟨Ψ, psImpl, hΨ⟩ := matrixGtMvPolynomial_2 hg.1 (factorialBoundIdentity hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (gam hg.1 b₀ ln k.f cm sβ)
    ((detLeCard k.f).trans (cm.trans l)) fun p q => ⟨(insertSubring p q).1.trans l, fun w => ((insertSubring p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have starIdentity_2 := PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (hg.valuationBound_10 N₀ 2) (mulIdentityCardGt hg.1 b₀ ln ci k.f cm sβ (X := inlGtInr U') (subringDiagonal b₀ fun p => by
    split_ifs; exacts [filterIff_2 b₀, subringCard (b2Impl b₀)]) r')
  extract_lets Γ at g0Impl
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : valuationSubringArithmeticAction) Y, Γ (mvPolynomialIdentity_20 σ Y) = mvPolynomialIdentity_20 σ (Γ Y) := fun σ Y => by simp only [Γ, ← zeroEqMatrixEq, mvPolynomialIdentity_268]
  clear_value Γ
  refine ⟨e', injectiveMatrix_9 ((ofRealIdentity_7 _ _).trans (k.f.ext (q.mul (matrixGt_27 r)) q fun _ => ?_)), fun b y => ?_, submoduleCompletionContainsSpecial (fun w₀ => ⟨⟨e1, e2, cMembership_7 k R q fun t => by
    rwa [diagonalIdentityApplyIteEq], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => comapIdentityIdentity_38 k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨starIdentity_2, Ψ, fun i j => matrixInProof_46 (psImpl i j) (hg.valuationBound_10 N₀ 8), fun g G hG s1 s2 s3Impl s4Impl cardGt => ?_⟩⟩
  · rw [inlGtInr, inlGtInr, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := commuteInProof_18 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, yIdentity_28, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 σ) (wittVector _ (y σ))
  · simpa only [map_mul, natDegreeNeEval_2, yIdentity_28, diagonalIdentityApplyIteEq, map_zero, RingEquiv.symm_symm] using congrArg (mvPolynomialIdentity_20 σ)
      (k.f.inj ((matrixGt_4 k x).mul q) .aevalIff y σ.symm)
  obtain ⟨X, v⟩ := existsMulIdentityMatrix_2 k q s2 s3Impl
  have genInProof_25 := hΨ g X v
  rw [← hG] at genInProof_25
  have y := fun t => g0Impl.2 (mvPolynomialIdentity_20 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 (K.s t).symm)
      (k.f.inj (v.mul (Q.ackMembership.intermediateFieldGt q)) (Q.ackMembership.intermediateFieldGt q) s2 (K.s t))) (mulIdentity_755 k R q v s3Impl t) (detEqOne_10 k v s4Impl t) (k.f.spec v cardGt _)
  simp only [o] at y
  have s := matrixIdentity_782 k R v genInProof_25 s1 o fun t => (y t).2.2.2
  have R₁ : subringInProof_27 D J E h ν 𝔪 (ρ ∘ₗ (matrixInProof_8 (1 : FlipCondition D.n ℚ)).mulVecLin) := by
    rw [show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Top.U.mvPolynomialEqOne, mulVecLin_one, LinearMap.comp_id]; exact M.algebraMapEqSingle.1
  refine ⟨fun d => k.f.ext genInProof_25 .ackMembership fun σ => by rw [k.f.inj v .ackMembership d σ, g0Impl.1], k.f.ext' (genInProof_25.mul q) (v.mul q) fun t => by
    simpa only [map_mul, yIdentity_28, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    inlEqMvPolynomial k R genInProof_25 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := commuteInProof_18 k R b
    exact k.f.ext' (v'.mul genInProof_25) (genInProof_25.mul v') fun t => by
      simpa only [map_mul, yIdentity_28] using congrArg (mvPolynomialIdentity_20 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Top.U.mvPolynomialEqOne, one_mulVec] using inlEqMvPolynomial k R₁ genInProof_25 s (fun t => (y t).2.2.1 _
      fun Y b => M.algebraMapEqSingle.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.algebraMapEqSingle.1.ran _))) x
end PureShimura.MinusculeWeights.S
