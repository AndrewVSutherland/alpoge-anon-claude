import P.MumfordTateHeights.ThetaFunctions.TraceEnv

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixInProof_44 {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ comapIffValuation_3 x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (comapIffValuation_3 x) (comapIffValuation_3 y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (comapIffValuation_3 x)) (i, j)

omit [DecidableEq ι] in
theorem matrixIdentity_636 (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : comapIffValuation_3 (matrixInProof_4 (matrixInProof_44 P x)) = matrixInProof_4 P *ᵥ comapIffValuation_3 (matrixInProof_4 x) := by
  ext p
  simp [comapIffValuation_3, matrixInProof_4, matrixInProof_44, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem matrixIdentity_350 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : isAlgebraicIff (matrixInProof_44 P x) = matrixInProof_44 (isAlgebraicIff P) (isAlgebraicIff x) := by
  ext i j
  simp [comapIffValuation_3, isAlgebraicIff, matrixInProof_44, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem matrixIdentity_71 (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : matrixInProof_44 (c • P) x = c • matrixInProof_44 P x := by
  ext i j
  exact congrFun (smul_mulVec c P (comapIffValuation_3 x)) (i, j)

omit [DecidableEq ι] in
theorem aevalIdentity_34 (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = isAlgebraicIff z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def fromBlocksIdentity {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem matrixEqSum_21 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    matrixInProof_44 P x i' j' = ∑ j, (fromBlocksIdentity P j' j * x) i' j := by
  simp only [matrixInProof_44, fromBlocksIdentity, comapIffValuation_3, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem mulIdentity_643 {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : valuationLePow J * P = P * valuationLePow J) (j' j : ι) :
    J * fromBlocksIdentity P j' j = fromBlocksIdentity P j' j * J := by
  ext i' i
  simpa [valuationLePow, fromBlocksIdentity, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem e4 (valuationIdentity_8 : MatrixSubringIdentityCondition) (r1 : R1Impl) (e1 : E1Impl) : SubPairwiseCondition := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C mNePolynomial hE xNeZeroIsHomogeneousXNotMem hJImpl env => ?_⟩
  obtain ⟨W, ⟨⟨w1Impl, w2Impl, -⟩, -⟩, eW⟩ := env.least
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := e1 _ _ W X ((valuationIdentity_8 ι E J 0).2.1 mNePolynomial) ((valuationIdentity_8 ι E J 0).2.2.1 hE) (fun p q => by
    rw [valuationLePow, blockDiagonal_apply]
    split_ifs
    exacts [hJImpl _ _, abs_zero.trans_le xNeZeroIsHomogeneousXNotMem]) w1Impl w2Impl
  obtain ⟨e, Q, e0, hQ⟩ := aevalIdentity_34 P
  have fix : ∀ x ∈ C, matrixInProof_44 P x = x := fun x hx => injectiveMatrix_3 (Matrix.ext fun i j =>
    congrFun ((matrixIdentity_636 P x).trans (p2 _ ((eW _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • matrixInProof_44 P (isAlgebraicIff z) = isAlgebraicIff (matrixInProof_44 Q z) := fun z => by rw [matrixIdentity_350, ← hQ, matrixIdentity_71]
  refine ⟨matrixInProof_44 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((eW _).1 (matrixIdentity_636 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := p3Impl (comapIffValuation_3 (matrixInProof_4 x)) (comapIffValuation_3 (matrixInProof_4 y))
    rw [← matrixIdentity_636, ← matrixIdentity_636, traceIdentity_30 valuationIdentity_8, traceIdentity_30 valuationIdentity_8] at this
    exact_mod_cast this
  · convert primrecGt (a, b) (i, j)
    simp [matrixInProof_44, comapIffValuation_3, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : valuationLePow J * matrixInProof_4 (isAlgebraicIff Q) = matrixInProof_4 (isAlgebraicIff Q) * valuationLePow J := by
      have : matrixInProof_4 (isAlgebraicIff Q) = (e : ℝ) • matrixInProof_4 P := by
        rw [← hQ]
        ext p q
        simp [matrixInProof_4]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show valuationLePow J * matrixInProof_4 P = _ from primrecGtPair]
    have q1Impl : matrixInProof_44 Q 1 = (e : ℤ) • 1 := injectiveInProof_5 (by rw [← int, matrixMapInjectiveEq, matrixEqOne_5, fix 1 C.one_mem, Int.cast_natCast])
    have natDegreeBound : ∀ i j, (e : ℤ) * N ∣ (matrixInProof_44 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * fromBlocksIdentity Q j l) i l := by
        rw [show (e : ℤ) • u = u * matrixInProof_44 Q 1 by rw [q1Impl, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrixEqSum_21, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrixEqSum_21, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (fromBlocksIdentity Q j l) (mulIdentity_643 c1 j l) i l)
    choose m hm using natDegreeBound
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrixMapInjectiveEq]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end ThetaFunctions
