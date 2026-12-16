import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Module PureShimura.L
variable {D : Dt} {U U' V W : CoeffConstantZeroCondition D.n} {u u' : ℕ → FlipCondition D.n ℤ}

theorem negMemCenMem (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : MatrixMvPolynomialCondition D.n AdImpl} (a : y ∈ mvPolynomialBound_2 U) (b : z ∈ mvPolynomialBound_2 V) :
    ad D.L AdImpl y *ᵥ z ∈ mvPolynomialBound_2 W := by
  rw [mulVecDotProductEq]
  refine neg_mem (mulLeMax (fun x c => ?_) y a)
  rw [mulVecDotProductEq, matrixEqIdealSpan]
  exact neg_mem (idealSpanMembership (h x c) b)
theorem cenIff_8 {y : MatrixMvPolynomialCondition D.n AdImpl} : y ∈ mvPolynomialBound_2 (D.cenImpl U) ↔ ∀ x ∈ mvPolynomialBound_2 U, ad D.L AdImpl x *ᵥ y = 0 :=
  ⟨fun h _ a => yEqZero_23 (negMemCenMem (fun x b _ c => cenIff.1 c x b) a h),
    fun h φ => cenIff.2 fun x a => valueEqZero_524 (by rw [← matrixEqIdealSpan]; exact h _ (matrixIff_10.2 a)) φ⟩
def matrixInProof_78 (D : Dt) (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (isKillingDistinct D.L ℚ *ᵥ x)).mulVecLin
theorem matrixIff_16 {z : MatrixMvPolynomialCondition D.n ℚ} : z ∈ matrixInProof_78 D U ↔ ∀ x ∈ U, lamNeZero_2 D z x = 0 := by
  simp only [matrixInProof_78, Submodule.mem_iInf, LinearMap.mem_ker, lamNeZero_2, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem matrixIdentity_965 (φ : AdImpl →ₗ[ℚ] ℚ) (y : MatrixMvPolynomialCondition D.n AdImpl) (x : MatrixMvPolynomialCondition D.n ℚ) : φ (lamNeZero_2 D y (matrixInProof_10 x)) = lamNeZero_2 D (φ ∘ y) x := by
  rw [lamNeZero_2, lamNeZero_2, idealSpanIdentity_6, idealSpanEqMatrix, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (idealSpanIdentity_7 φ (replicateRow (Fin 1) (isKillingDistinct D.L ℚ *ᵥ x)) y) 0
theorem matrixIff_49 {y : MatrixMvPolynomialCondition D.n AdImpl} : y ∈ mvPolynomialBound_2 (matrixInProof_78 D U) ↔ ∀ x ∈ mvPolynomialBound_2 U, lamNeZero_2 D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => matrixIff_16.2 fun x a => by rw [← matrixIdentity_965, h _ (matrixIff_10.2 a), map_zero]⟩
  have := mulLeMax (g := replicateRow (Fin 1) y * isKillingDistinct D.L AdImpl) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (matrixIdentity_965 φ y z).trans (matrixIff_16.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem matrixIff_13 {N : ℕ} {v : FlipCondition D.n ℤ} :
    D.AddSubmonoidFormIsHomogeneousData U N v ↔ 0 < N ∧ ∀ x, isAlgebraicIff v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : FlipCondition D.n ℚ) - isAlgebraicIff v) *ᵥ x ∈ matrixInProof_78 D U := by
  have e : ∀ a, ((N : ℚ) • (1 : FlipCondition D.n ℚ) - isAlgebraicIff v) *ᵥ zeroLocusGt a = (N : ℚ) • zeroLocusGt a - zeroLocusGt (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, castInProof]
  refine and_congr_right fun _ => ⟨fun h x => natAbsIsNonarchimedean (U := ⊤) (W := U.comap (isAlgebraicIff v).mulVecLin ⊓
    (matrixInProof_78 D U).comap ((N : ℚ) • (1 : FlipCondition D.n ℚ) - isAlgebraicIff v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (castInProof v a)).mp (h a).1
  · exact (congrArg (· ∈ matrixInProof_78 D U) (e a)).mpr (matrixIff_16.2 (h a).2)
  · exact (congrArg (· ∈ U) (castInProof v a)).mpr (h _).1
  · exact matrixIff_16.1 (e a ▸ (h _).2)
theorem existsSingleMatrixIff {N : ℕ} (h : D.MatrixSubmoduleCondition U N) : ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, matrixIff_13.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ matrixInProof_78 D U) (funext fun i => ?_)).mp (matrixIff_16.2 (q j))
    by_cases e : i = j <;> simp [zeroLocusGt, e]
theorem matrixLeBot {N : ℕ} {v : FlipCondition D.n ℤ} (h : D.AddSubmonoidFormIsHomogeneousData U N v) : U ⊓ matrixInProof_78 D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (funext fun i => by
    have e := matrixIff_16.1 ((matrixIff_13.1 h).2 (Pi.single i 1)).2 z a
    have e' := matrixIff_16.1 b _ ((matrixIff_13.1 h).2 (Pi.single i 1)).1
    rw [lamNeZero_2, traceIdentityTraceMulCommEq] at e'
    rw [lamNeZero_2, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (iffMulLeExacts w.c).1 h
  refine ⟨rankLeAdjoin w.i g, fun V V' h' => ?_, torZModMapMul w.c fun x a => ?_, (iffMulLeExacts w.symm.c).2 fun y a => cenIff_8.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (iffMulLeExacts w.c).1 h'
    refine ⟨(iffMulLeExacts w.c).2 fun y a => yMembership_20 (g y (mapZeroLe inf_le_left a)) (g' y (mapZeroLe inf_le_right a)),
      torZModMapMul w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (mapZeroLe le_sup_left (g _ (matrixIff_10.2 p))) (mapZeroLe le_sup_right (g' _ (matrixIff_10.2 q)))
  · refine (Submodule.span_le (p := (((mvPolynomialBound_2 (D.aevalEqPolynomial U')).comap (mvPolynomialIsHomogeneous_2 u).mulVecLin).restrictScalars ℚ).comap matrixInProof_10)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 _ ∈ mvPolynomialBound_2 _
    rw [← idealSpanEqMatrix, ← matrixEqIdealSpan, w.h.colIdentity]
    refine negMemCenMem (fun x a x' b => ?_) (g _ (matrixIff_10.2 p)) (g _ (matrixIff_10.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.lieLeNorm x, ← w.symm.h.colIdentity, cenIff_8.1 a _ (g x b), mulVec_zero]
  have g' := (pNeNatDegree_2 w.i g r).1
  refine ⟨(iffMulLeExacts w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := existsSingleMatrixIff d
  obtain ⟨filterIdentity, p⟩ := matrixIff_13.1 p
  obtain ⟨hFilterIdentityIdentity, q'⟩ := matrixIff_13.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hFilterIdentityIdentity.ne'
  have s : ∀ x, ((N / N' : ℚ) • isAlgebraicIff t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : FlipCondition D.n ℚ) - (N / N' : ℚ) • isAlgebraicIff t) *ᵥ x ∈ matrixInProof_78 D U' := fun x => by
    rw [show (N : ℚ) • (1 : FlipCondition D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : mvPolynomialIsHomogeneous_2 (fun M => u M * v * u' M) = idealSpan_2 ((N / N' : ℚ) • isAlgebraicIff t) := mulVec_injective (funext fun y => by
    rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine yEqZero_23 (mapZeroLe (matrixLeBot q) (yMembership_20 (sub_mem (g _ (idealSpanMembership (fun x _ => (p x).1) (yMemTop _)))
      (idealSpanMembership (fun x _ => (s x).1) (yMemTop _))) ?_))
    have a := sub_mem (idealSpanMembership (fun x _ => (s x).2) (yMemTop y)) (matrixIff_49.2 fun x b => (congrArg _ (w.lieLeNorm x).symm).trans
      ((w.k _ _).trans (matrixIff_49.1 (idealSpanMembership (fun x _ => (p x).2) (yMemTop (mvPolynomialIsHomogeneous_2 u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, idealSpanEqOne, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.lieLeNorm, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := existsNumMatrix ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', matrixIff_13.2 ⟨filterIdentity, ev ▸ s⟩, (expSymIffIdealSpan w.c w.c).2 ?_⟩
  rw [← ev, ← e, mulEqSurjective, mulEqSurjective, ofRealHomInProof, mul_assoc, w.symm.i, mul_one]

end PureShimura.AdelicGaloisAction
