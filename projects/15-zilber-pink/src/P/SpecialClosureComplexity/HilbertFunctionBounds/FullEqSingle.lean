import P.SpecialClosureComplexity.HilbertFunctionBounds.RangeTotalDegree
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.SiegelThetaBounds.WronskianDivisibility.ResidualByPow
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.SiegelThetaBounds.WronskianDivisibility.MapMvPolynomialEqEvalRestrict

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.CastIteTraceOneTheory
open Matrix PureShimura.L
open HeckeWronskians.E (LtPowSelfCondition)
open SubgroupZModCondition (isAlgebraicIff)

theorem mulIdentity_7 {n : ℕ} (A B : FlipCondition n ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem algebraMapEqSingle {n N : ℕ} {A : FlipCondition n ℤ} {δ : FlipCondition n ℚ} (h : isAlgebraicIff A = (N : ℚ) • δ) : SiegelModularVarieties.matrixInProof_33 A = (N : ℝ) • matrixInProof_4 δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem polynomialIdentity (bs : AdelicGaloisAction.BSImpl) (D : Dt) (P : memPts D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : FlipCondition D.n ℚ) (N : ℕ) A B, D.KillingFormToSubmoduleCondition P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → isAlgebraicIff A = (N : ℚ) • δ → isAlgebraicIff B = (N : ℚ) • δ' → (∀ y ∈ D.X, matrixInProof_4 δ *ᵥ y = y ↔ y = x) →
    ∃ t : MatrixMvPolynomialCondition D.n ℤ, E.IntermediateFieldMatrixSubmoduleData D ⊤ t x ∧ |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := AdelicGaloisAction.FiniteDimensionalMatrixCondition.cardEqLinearMap D.n
  obtain ⟨c₂, h₂⟩ := subgroupZModLePow D
  obtain ⟨b, hb⟩ := (LtPowSelfCondition.c (∑ i, ∑ j, (isKillingDistinct D.L ℤ i j).natAbs)).mul ((((((((((LtPowSelfCondition.c ⌈C⌉₊).mul ((LtPowSelfCondition.idImpl.mul LtPowSelfCondition.idImpl).mul (LtPowSelfCondition.c (D.n + 1)))).add
    LtPowSelfCondition.idImpl).add (LtPowSelfCondition.c 2)).pow c₁).add (LtPowSelfCondition.c (rangeTotalDegree D))).add (LtPowSelfCondition.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i inlInr_2 a a' f => ?_⟩
  have i' : matrixInProof_4 δ * matrixInProof_4 δ' = 1 := by rw [← mulIdentity_4, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have measurableGtMvPolynomial : (matrixInProof_4 δ)ᵀ * D.summableGtExp (matrixInProof_4 δ *ᵥ x) = D.summableGtExp x * matrixInProof_4 δ' := by
    change _ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L _) = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L x) * _
    rw [MvPolynomialIsHomogeneousCondition.matrixInProof_21 (matrixIdentity_14 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, MvPolynomialIsHomogeneousCondition.isKillingDistinct (matrixIdentity_14 h) i']
  rw [(f x m).2 rfl] at measurableGtMvPolynomial
  have boundedDegreePolynomial : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (mulIdentity_7 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have valuationLePow := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [algebraMapEqSingle a, algebraMapEqSingle a', transpose_smul, smul_mul_assoc, mul_smul_comm, measurableGtMvPolynomial])
    (by positivity) (by
      rw [boundedDegreePolynomial, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have addBound_2 : AdelicGaloisAction.FiniteDimensionalMatrixCondition.CutOutInWeightImpl (linearMapKer_2 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : FlipCondition D.n ℤ) : FlipCondition D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (valuationLePow p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [iffLinearMapMemKer, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : zeroLocusGt ((A - (N : ℤ) • (1 : FlipCondition D.n ℤ) : FlipCondition D.n ℤ) p) = (N : ℚ) • (δ - 1 : FlipCondition D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [zeroLocusGt, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 inlInr_2.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ addBound_2)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem fullEqSingle (re : SubmoduleIsHomogeneousCondition) (bs : AdelicGaloisAction.BSImpl) : AevalIffCondition_2 := fun D _ => by
  obtain ⟨c, PP, c0, fractionRingAlgebraMap⟩ := re D
  choose b hb using fun P => polynomialIdentity bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨inlInr_2, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := fractionRingAlgebraMap x m
  have u := AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 g
  have u' := AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 (inv_mem g)
  have e : ∀ y, matrixInProof_4 (algebraMapIffMul γ * δ * algebraMapIffMul γ⁻¹) *ᵥ y = arithmeticAction γ (matrixInProof_4 δ *ᵥ arithmeticAction γ⁻¹ y) := fun y => by
    rw [mulIdentity_4, mulIdentity_4, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (TorCondition.matrixEqArithmeticAction γ), congrFun (TorCondition.matrixEqArithmeticAction γ⁻¹)]
  have k : ∀ y, arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := fun y => by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  have k' : ∀ y, arithmeticAction γ (arithmeticAction γ⁻¹ y) = y := fun y => by rw [← TorCondition.arithmeticActionIdentity, mul_inv_cancel, TorCondition.arithmeticActionEqEval]
  have z : ∀ {A ε}, isAlgebraicIff A = (N : ℚ) • ε → isAlgebraicIff (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (algebraMapIffMul γ * ε * algebraMapIffMul γ⁻¹) := fun q => by
    rw [mulIdentity_7, mulIdentity_7, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 ∧ algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 := idealIdentityIdentity γ
  obtain ⟨t, p, s⟩ := hb P _ (algebraMapIffMul γ * δ * algebraMapIffMul γ⁻¹) (algebraMapIffMul γ * δ⁻¹ * algebraMapIffMul γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨MvPolynomialIsHomogeneousCondition.mul (MvPolynomialIsHomogeneousCondition.mul (idealIdentityIdentity_3 u) h.1) (idealIdentityIdentity_3 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (algebraMapIffMul γ⁻¹), ← mul_assoc (algebraMapIffMul γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    inlInr_2 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (R := ℚ) u) v (algebraMapIffMul γ⁻¹ *ᵥ zeroLocusGt t)
    rw [mulVec_mulVec _ (idealIdentity ℚ γ) (algebraMapIffMul γ⁻¹), show idealIdentity ℚ γ * algebraMapIffMul γ⁻¹ = 1 from i.1, one_mulVec, show algebraMapIffMul γ⁻¹ *ᵥ zeroLocusGt t = _ from (TorCondition.castInProof _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← matrixIdentity_8, show matrixInProof_4 (idealIdentity ℚ γ) *ᵥ isAdicCompleteIdeal v = _ from congrFun (TorCondition.matrixEqArithmeticAction γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (R := ℝ) u) x (isAdicCompleteIdeal v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← MvPolynomialIsHomogeneousCondition.isKillingDistinct u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end PureShimura.SpecialClosureComplexity.CastIteTraceOneTheory
