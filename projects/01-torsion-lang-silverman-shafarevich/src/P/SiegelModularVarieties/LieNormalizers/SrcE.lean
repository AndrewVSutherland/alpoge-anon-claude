import P.SiegelModularVarieties.LieNormalizers.HNDvd
import P.SiegelModularVarieties.LieNormalizers.Term
set_option autoImplicit false

namespace TorsionPoints.P.SubmatrixMapSubmatrixMulVecEquivTheory
open Matrix SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction Sum
section
variable {ι κ μ ι' κ' μ' ι'' realInProof_77 μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ realInProof_77 ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def fromBlocksIdentity : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem castIdentity_5 {f : R → R'} (h : f 0 = 0) : (fromBlocksIdentity e e' A B).map f = fromBlocksIdentity e e' (A.map f) (B.map f) := by
  rw [fromBlocksIdentity, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, fromBlocksIdentity]
theorem transposeSubmatrixFromBlocksEq : (fromBlocksIdentity e e' A B)ᵀ = fromBlocksIdentity e' e Aᵀ Bᵀ := by rw [fromBlocksIdentity, transpose_submatrix, fromBlocks_transpose]; rfl
theorem addIdentity_495 : fromBlocksIdentity e e' A B + fromBlocksIdentity e e' A' B' = fromBlocksIdentity e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem submatrixFromBlocksSmulEq (c : R) : c • fromBlocksIdentity e e' A B = fromBlocksIdentity e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem matrixSubApplyEq : -fromBlocksIdentity e e' A B = fromBlocksIdentity e e' (-A) (-B) := by simpa using submatrixFromBlocksSmulEq e e' A B (-1)
theorem matrixEqZero_24 : fromBlocksIdentity e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [fromBlocksIdentity]
theorem nDvdSub {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (fromBlocksIdentity e e' A B - fromBlocksIdentity e e' A' B') i j := by
  rw [Matrix.sub_apply, fromBlocksIdentity, fromBlocksIdentity, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem eIdentity_5 (C : Matrix ι' ι'' R) (D : Matrix κ' realInProof_77 R) : fromBlocksIdentity e e' A B * fromBlocksIdentity e' e'' C D = fromBlocksIdentity e e'' (A * C) (B * D) := by
  simp [fromBlocksIdentity, fromBlocks_multiply]
theorem inlIdentity_2 (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem inlIdentity (y : μ' → R) : (fromBlocksIdentity e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (fromBlocksIdentity e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [fromBlocksIdentity, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem matrixEqOne_26 : fromBlocksIdentity e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [fromBlocksIdentity]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : Pt g} {τ' : Pt g'}
def eeImpl : idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g' ≃ idealMvPowerSeries_2 G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem fromBlocksIdentity_35 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    fromBlocksIdentity (eeImpl ε) (eeImpl ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (fromBlocksIdentity ε ε a a') (fromBlocksIdentity ε ε b b') (fromBlocksIdentity ε ε c c') (fromBlocksIdentity ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [fromBlocksIdentity, eeImpl]
theorem castIdentityZeroImEq (R : Type) [CommRing R] : J (Fin G) R = fromBlocksIdentity (eeImpl ε) (eeImpl ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, fromBlocksIdentity_35, ← matrixSubApplyEq, matrixEqOne_26, matrixEqZero_24]
variable (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g')
include h h'
theorem mvPolynomialPolynomial_3 : fromBlocksIdentity ε ε τ τ' ∈ pNeEval G := by
  refine ⟨(transposeSubmatrixFromBlocksEq _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [castIdentity_5 _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((transposeSubmatrixFromBlocksEq _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [inlIdentity_2 ε, (inlIdentity _ _ _ _ _).1, (inlIdentity _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem invEqRightInvEIdentityEq : ofRealIdentity (fromBlocksIdentity ε ε τ τ') = fromBlocksIdentity (eeImpl ε) (eeImpl ε) (ofRealIdentity τ) (ofRealIdentity τ') := by
  have : (fromBlocksIdentity ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = fromBlocksIdentity ε ε _ _ := inv_eq_right_inv (by
    rw [eIdentity_5, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, matrixEqOne_26])
  simp only [ofRealIdentity, fromBlocksIdentity_35, castIdentity_5 _ _ _ _ Complex.zero_im, castIdentity_5 _ _ _ _ Complex.zero_re, this, eIdentity_5, addIdentity_495, matrixSubApplyEq]
theorem inlIdentity_10 (y : idealMvPowerSeries_2 G → ℚ) : polynomialMvPolynomial (fromBlocksIdentity ε ε τ τ') y = polynomialMvPolynomial τ (y ∘ eeImpl ε ∘ inl) * polynomialMvPolynomial τ' (y ∘ eeImpl ε ∘ inr) := by
  rw [inrIdentity_2, inrIdentity_2, inrIdentity_2, intermediateFieldInProof_2, intermediateFieldInProof_2, intermediateFieldInProof_2, tsum_mul_tsum_of_summable_norm (summableGtTerm h _) (summableGtTerm h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (addEqMul _ _)
  rw [inlIdentity_2 ε, inlIdentity_2 ε (_ - _), inlIdentity_2 ε (_ ∘ inr), (inlIdentity _ _ _ _ _).1, (inlIdentity _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem logLeLogHeight {σ : ℂ ≃+* ℂ} {u : ℕ → matrixSymplecticGroup g ℤ} {u' : ℕ → matrixSymplecticGroup g' ℤ} (m : SrcTgtCoreConditionToRData σ τ τ u) (m' : SrcTgtCoreConditionToRData σ τ' τ' u') :
    SrcTgtCoreConditionToRData σ (fromBlocksIdentity ε ε τ τ') (fromBlocksIdentity ε ε τ τ') fun N => fromBlocksIdentity (eeImpl ε) (eeImpl ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', hValueNonneg_32, v'⟩ := And.intro m.val m'.val
  refine ⟨mvPolynomialPolynomial_3 ε m.src m'.src, mvPolynomialPolynomial_3 ε m.src m'.src, fun N N' a b => nDvdSub _ _ _ _ _ _ (m.zModIdentity N N' a b) (m'.zModIdentity N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 hValueNonneg_32, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [castIdentityZeroImEq ε, transposeSubmatrixFromBlocksEq, eIdentity_5, eIdentity_5, submatrixFromBlocksSmulEq]
    refine nDvdSub _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (zModEqB a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [inlIdentity_10 ε m.src m'.src, inlIdentity_10 ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ eeImpl ε ∘ inl)).trans (by rw [← (inlIdentity (eeImpl ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ eeImpl ε ∘ inr)).trans (by rw [← (inlIdentity (eeImpl ε) _ (u N') _ y).2]; rfl))
end TorsionPoints.P.SubmatrixMapSubmatrixMulVecEquivTheory
