import P.SpecialClosureComplexity.AdicCongruenceSubgroups.ConstantCoeffEqAdd
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
open Matrix NumberField genSubgroupEquiv
open L (MvPolynomialIsHomogeneousCondition)
open InvariantKernel (matrixInProof_8)
theorem fderivIdentityNumberField [PureShimuraBounds.T.Sc] (encardLeEncardEncardImageLe : PureShimura.AdicIndexBounds.T.MatrixSubringCondition_13) (idealSpan_3 : ContinuousFderivCondition) : PureShimura.AdicIndexBounds.T.MatrixEncardCondition := by
  intro c c₁
  obtain ⟨K, encardLeEncardEncardImageLe⟩ := encardLeEncardEncardImageLe (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := fderivIdentity_3 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have z := ez s idealSpan_3
  have g : ∀ d ∈ Q κ.D₁, MvPolynomialIsHomogeneousCondition κ.D₁.L (matrixInProof_8 d.1) ∧ κ.b.J * κ.b.J' * matrixInProof_8 d.1 = matrixInProof_8 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 (WeilRestrictionEmbeddings.generalLinearGroupMembership (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : subalgebraInProof_2 κ.D₁.n, matrixInProof_8 (d * d').1 = matrixInProof_8 d.1 * matrixInProof_8 d'.1 := fun d d' => valuationSubringGtMul (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : subalgebraInProof_2 κ.D₁.n, matrixInProof_8 d.1 * matrixInProof_8 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact matrixEqOne_19 (Rat.castHom ℂ)
  refine (logLeFinrank (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (encardLeEncardEncardImageLe _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.rtImpl.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (matrixInProof_8 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [aevalIff_12 s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases finsuppStrictBound : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [finsuppStrictBound, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => finsuppStrictBound (by rw [w, mulVec_zero])
    rw [w] at a a' finsuppStrictBound ⊢
    have n0 : ∀ (d : subalgebraInProof_2 κ.D₁.n) (x : ℂ), matrixInProof_8 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      finsuppStrictBound (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : matrixInProof_8 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • matrixInProof_8 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.rtImpl.2.1.pr k
    obtain ⟨l, hl⟩ := existsSubmoduleMemSpanSingleton s.R' (s.R'.valuationSubringInProof_2 k) (cjImpl ∘ s.R'.z k)
    rw [← show (s.R'.π k).map cjImpl = _ from r.2.2.2.2.1, ← mulVecDotProductEq_7, (s.R'.continuousLinearMapProj k).2.1] at hl
    refine ⟨_, mulEqDiagonal_2 (mulEqDiagonal s) (H := A * B) ((WeilRestrictionEmbeddings.ofRealIdentity_4 (Int.castRingHom ℚ) A B).trans (show SubgroupZModCondition.isAlgebraicIff A * SubgroupZModCondition.isAlgebraicIff B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 finsuppStrictBound
      (fderivIdentity (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun analyticAtInProof => (s.R'.continuousLinearMapProj k).1 (WeilRestrictionEmbeddings.subMemSubmodule_2 cjImpl (by rw [← hl, analyticAtInProof, zero_smul, WeilRestrictionEmbeddings.valueEqZero_36]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [mulVecDotProductEq_7, aIdentity_26 cjImpl κ.b.rat.1 fun z m => (s.fl.1.2 z m cjImpl).2, ← hl, ← aevalIdentity_62 p, ← aevalIdentity_62 p, mulVec_smul, mulVec_smul, zzImpl,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (matrixInProof_8 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((matrixInProof_8 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (matrixInProof_8 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, aevalIdentity_62 p, (g _ (inv_mem m)).1.colIdentity]
    exact mulIdentity_500 s.R' s.detBound.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact ackBound ((card s.R').trans (κ.b.toAffinePoint.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
