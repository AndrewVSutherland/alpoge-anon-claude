import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Module PureShimura.L

theorem matrixEqAlgebraMap_7 (D : Dt) (a b : MatrixMvPolynomialCondition D.n ℚ) : lamNeZero_2 D (matrixInProof_10 a) (matrixInProof_10 b) = algebraMap ℚ AdImpl (lamNeZero_2 D a b) := by
  rw [lamNeZero_2, lamNeZero_2, idealSpanIdentity_6, idealSpanEqMatrix]; exact ((algebraMap ℚ AdImpl).map_dotProduct _ _).symm
theorem matrixSumApplyEq_5 (D : Dt) (φ : AdImpl →ₗ[ℚ] ℚ) (y : MatrixMvPolynomialCondition D.n AdImpl) : ad D.L ℚ (φ ∘ y) = (ad D.L AdImpl y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem gEqIdealSpan {m n : ℕ} {g : PrimrecConstCondition m n AdImpl} (h : ∀ x, ∃ b, g *ᵥ matrixInProof_10 x = matrixInProof_10 b) : ∃ β, g = idealSpan_2 β := by
  choose b e using fun j => h (zeroLocusGt (Pi.single j 1))
  simp only [matrixEqSingle, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem prodEqZero : SubgroupZModCondition := fun D u u' w => by
  simp only [matrixIff_6 w.c, matrixIff_6 w.symm.c, idealSpanIff w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.lieLeNorm], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← idealSpanEqMatrix, ← idealSpanEqMatrix, ← matrixEqIdealSpan, ← matrixEqIdealSpan, w.h.colIdentity, h, h'],
      (algebraMap ℚ AdImpl).injective (by rw [← matrixEqAlgebraMap_7, ← matrixEqAlgebraMap_7, ← h, ← h', w.k]), fun e => matrixIdentity_52 (by rw [← h, ← h', e])⟩,
    fun U U' c p => matrixIff_10.1 (h ▸ (iffMulLeExacts w.c).1 c _ (matrixIff_10.2 p)), by rw [← matrixEqIdealSpan, ← matrixEqIdealSpan, w.h, h], fun A e => ?_⟩,
    fun U U' h => torZModMapMul w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := bIdentity_14 w.c h
    exact ⟨B, rfl, (subIffMatrix w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ matrixIff_10.2 q
  · obtain ⟨φ, p⟩ := expBound_6
    have e : ad D.L AdImpl (mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a) = idealSpan_2 B := by rw [w.h.singleIdentity_3 w.i, matrixEqIdealSpan, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a)) := by rw [matrixSumApplyEq_5, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, totalDegreeEqAeval_2 fun ψ => injectiveLieAlgebra D.mem (by rw [matrixSumApplyEq_5, matrixSumApplyEq_5 D ψ, matrixEqIdealSpan, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, idealSpanEqOne, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, idealSpanIdentity, idealSpanIdentity,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem traceDivisibility_2 : RankMulVecLinCondition := fun D D' u u' v v' α w w' => by
  simp only [matrixIff_6 w.c, matrixIff_6 w'.c, idealSpanIff w.c w'.c, idealSpanIff_2 w.c w'.c, iffMulLeExacts w.c, iffMulLeExacts w.symm.c]
  have t : ∀ U U' (β : PrimrecConstCondition D'.n D.n ℚ), (∀ y ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 v *ᵥ idealSpan_2 α *ᵥ y = idealSpan_2 β *ᵥ mvPolynomialIsHomogeneous_2 u *ᵥ y) → (∀ y ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 u *ᵥ y ∈ mvPolynomialBound_2 U') →
      (∀ y ∈ mvPolynomialBound_2 U', mvPolynomialIsHomogeneous_2 u' *ᵥ y ∈ mvPolynomialBound_2 U) → SupportMonomialCondition v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        SupportMonomialCondition v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨torZModMapMul w'.c ?_, torZModMapMul w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← idealSpanEqMatrix]
    · rw [h _ (matrixIff_10.2 p)]; exact idealSpanMembership (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (matrixIff_10.2 p))
    · rw [← w.lieLeNorm (matrixInProof_10 x), ← h _ (c' _ (matrixIff_10.2 p)), w'.symm.lieLeNorm]
      exact idealSpanMembership (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (matrixIff_10.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => injectiveIdealSpan ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => yMemTop _) fun _ _ => yMemTop _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : idealSpan_2 β = mvPolynomialIsHomogeneous_2 v * (idealSpan_2 α * mvPolynomialIsHomogeneous_2 u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := aevalInProof_4 (L := D.L) (L' := D'.L) (g :=                 idealSpan_2 α) fun a => by rw [idealSpanEqMatrix, matrixEqIdealSpan, matrixEqIdealSpan, ← idealSpanIdentity, ← idealSpanIdentity, l]
    rw [idealSpanIdentity, idealSpanIdentity, ← matrixEqIdealSpan, ← matrixEqIdealSpan, ← idealSpanEqMatrix,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (idealSpan_2 α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (mvPolynomialIsHomogeneous_2 v), w'.h, Matrix.mul_assoc]
  · have c' := (pNeNatDegree_2 w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (mvPolynomialIsHomogeneous_2 v * idealSpan_2 α * mvPolynomialIsHomogeneous_2 u') *ᵥ matrixInProof_10 a = matrixInProof_10 (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (matrixIff_10.2 p)), w.lieLeNorm, idealSpanEqMatrix]
    obtain ⟨β₁, f⟩ := gEqIdealSpan (g := mvPolynomialIsHomogeneous_2 v * idealSpan_2 α * mvPolynomialIsHomogeneous_2 u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.lieLeNorm, ← mulVec_mulVec, idealSpanEqMatrix, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => matrixIdentity_52 (by rw [← idealSpanEqMatrix, ← f, e a p])⟩

end PureShimura.AdelicGaloisAction
