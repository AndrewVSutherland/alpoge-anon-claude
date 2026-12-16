import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
open Matrix PureShimura.Dt

theorem idealEqLog (addBound_3 : F.LieSubmoduleCondition) {D : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (hn : D.SubSubmoduleCondition U y) {w : MatrixMvPolynomialCondition D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.cenImpl U := by
  obtain ⟨N, p, k⟩ := (addBound_3 D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := existsElimInl w w
  obtain ⟨b, b1Impl, b2Impl⟩ := k A
  rw [← iffSmulMemIffCastNeZero q, ← iffSmulMemIffCastNeZero p, ← e, ← add_sub_cancel (zeroLocusGt b) (_ • _)]
  refine Submodule.add_mem_sup b1Impl (L.cenIff.2 fun s a => TorCondition.wEqZero hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ b1Impl)
  rw [L.vecMulTransposeDotProductMulVecEq, b2Impl _ (hn.2.1 s a t c), neg_zero]

theorem ofNatCond_2 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (m0 : modelInProof_2) : matrixLeSubmodule := by
  intro D T σ x' x u U U' B m ht hg hx' finrankBound_4 ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ mvPolynomialBound_2 (U ⊔ D.cenImpl U), ad D.L AdImpl (mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a) *ᵥ y ∈ mvPolynomialBound_2 U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.singleIdentity_3 w.i, matrixEqIdealSpan, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.subMembership 3, arithmeticAction β x ∈ D.submoduleSubmodule U x ∧ (0 < N → expSym N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (TorCondition.arithmeticActionEqEval x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := finrankBound_4 N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => expSym_2 (expSym_5 (isSymmInProof r) expSym_3) (s N p)⟩
    choose β b1Impl b2Impl b3Impl using this
    have e := mapMatrixEqMul b3Impl
    rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, idealSpanEqOne, mul_sub, mul_one, sub_mul, algebraMapIffMul, e,
      mul_assoc, w.i, mul_one, ← submonoidDepCondition, ← subIdentity_53]
    refine (mvPolynomialBound_2 U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← matrixIdentity_435, ← mulMemMapMul]
    refine injectiveMatrixCastMem fun N => ?_
    obtain ⟨s, s1, z, z1Impl, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (b1Impl N) ht (hg.2 _ (b1Impl N) (b2Impl N))
    rw [show zeroLocusGt (((β N).1 - 1) *ᵥ a) = algebraMapIffMul (β N) *ᵥ zeroLocusGt a - zeroLocusGt a by
      rw [sub_mulVec, one_mulVec, algebraMapIffMul, ← castInProof]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z z1Impl,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine torZModMapMul w.c (((dimInProof_2 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((mvPolynomialBound_2 U).comap (mvPolynomialIsHomogeneous_2 u).mulVecLin).restrictScalars ℚ).comap matrixInProof_10))
  rintro _ ⟨a, k, b, l, rfl⟩
  show mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 _ ∈ mvPolynomialBound_2 U
  rw [← idealSpanEqMatrix, ← matrixEqIdealSpan, w.h.colIdentity]
  refine key a k _ fun φ => idealEqLog addBound_3 ht.1 fun s c => ?_
  rw [← idealSpanIdentity_7, ← matrixEqIdealSpan, L.mulVecDotProductEq]
  exact neg_mem (key b l _ (matrixIff_10.2 (Submodule.mem_sup_left c))) φ

end PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
