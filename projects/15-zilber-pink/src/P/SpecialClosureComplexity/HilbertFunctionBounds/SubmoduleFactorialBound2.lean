import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity
import P.SpecialClosureComplexity.HilbertFunctionBounds.TwoFamGenSymData

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Polynomial Matrix PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {n : ℕ} {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem submoduleNatAbs : PureShimuraBounds.NumberFieldFullCondition.topInProof_5 := by
  intro D submoduleInProof_30 factorialBoundIdentity sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ submoduleInProof_30, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨submoduleInProof_30, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', fromBlocksIdentity, b⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b fromBlocksIdentity
  refine ⟨c', fromBlocksIdentity.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun x hx a B H => ?_⟩
  have q1Impl : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff (ad D.L ℤ a) := (GaloisActionOnPoints.CosAddSinAddTheory.algebraMapIdentity_2 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (zeroLocusGt a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    q1Impl ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, s3Impl⟩ := aevalIdentity_2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(s3Impl μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (s3Impl μ m).2⟩
  have I := fun {t P q m z₀} (u : LinearIndependentEvalCondition c t (submoduleAddSubmonoid ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (polynomialInProof P q w) = 1 := by rw [(aevalIdentity_50 P q w 0).1, u.zero (.inl rfl), ← (aevalIdentity_50 P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (topEqAlg hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (aevalIdentity_50 P q w 0).2] at this
      rw [(aevalIdentity_50 P q w _).1, (aevalIdentity_50 P q w _).1, (aevalIdentity_50 P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (normLeMul_7 (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, primrecGtUnpair, wittVector, u4, -, hNLeT_2, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : FlipCondition D.n ℤ), (∀ μ ∈ submoduleAddSubmonoid ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (aevalEqCoeff_2 P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, hNLeT_2, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨wittVector.1.trans l1, fun i => (wittVector.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (aevalBound_4 u1 primrecGtUnpair t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.supportMemIdeal μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.supportMemIdeal μ m).2]
      module
    · rw [← aevalIdentity_25, ← q1Impl]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (normLeAdd_3 (t := B) (matrixPosDef (yMemPts hx)) (starIdentity_4 hx H) (by
    rw [← traceIdentity, show isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ a : ℤ) by
      simp [isAdicCompleteIdeal, zeroLocusGt, isKillingDistinct, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [matrixIdentity_12, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, wittVector, -, u4, -, hNLeT_2⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hNLeT_2
  obtain ⟨i0, i1Impl, i2Impl, i3Impl⟩ := I u _ n
  have d : ∀ M : FlipCondition D.n ℤ, isAlgebraicIff (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (isAlgebraicIff M) (polynomialInProof P q z₀) := fun M => by
    rw [aevalIdentity_25, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [isAlgebraicIff, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), i1Impl.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hNLeT_2) 2, (isUnit_det_of_right_inverse i2Impl).ne_zero, _, _, q1Impl ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv i2Impl, q1Impl, isAlgebraicIff, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, i3Impl v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le wittVector.1), Finset.sum_range]
    exact AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow (fun i => wittVector.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : submoduleAddSubmonoid _ => aeval μ.1 (polynomialInProof P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(aevalIdentity_50 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := spanBound_5 ((GaloisActionOnPoints.CosAddSinAddTheory.valuationStrictBound (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (zeroLocusGt a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (spanBound_5 (AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← GaloisActionOnPoints.CosAddSinAddTheory.valuationStrictBound] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
namespace PureShimura.SpecialClosureComplexity.NeZeroOfFiniteExistsIsGreatestOfTheory
open Matrix Polynomial PureShimura.L PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open AdicIndexBounds (MemLineSpanInclData)
open AdicIndexBounds.WeilRestrictionEmbeddings (valuationStrictBound subIff_2 subMemSubmodule_2 valueEqZero_36 castHomIff integralBoundLeLinearMap algLeCard aEqB_51)
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem existsSubmodule_53 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (D : Dt) (_ : D.n ≤ submoduleInProof_30) (el : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.addBoundEvalGt (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h => existsSubgroupZModAeval h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', fromBlocksIdentity, b⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b fromBlocksIdentity
  refine ⟨c', fromBlocksIdentity.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun x hx a B H k => ?_⟩
  have q1Impl : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff (ad D.L ℤ a) := (GaloisActionOnPoints.CosAddSinAddTheory.algebraMapIdentity_2 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (zeroLocusGt a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    q1Impl ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, s3Impl⟩ := MaxStepsIsLeTheory.aevalIdentity_2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(s3Impl μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (s3Impl μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (normLeAdd_3 (t := B) (matrixPosDef (yMemPts hx)) (starIdentity_4 hx H) (by
    rw [← traceIdentity, show isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ a : ℤ) by
      simp [isAdicCompleteIdeal, zeroLocusGt, isKillingDistinct, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [matrixIdentity_12, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, wittVector, -, u4, -, hNLeT_2⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hNLeT_2
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (polynomialInProof P q z₀) = 1 := by rw [(aevalIdentity_50 P q z₀ 0).1, u.zero (.inl rfl), ← (aevalIdentity_50 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨i1Impl, i2Impl, -⟩ := topEqAlg hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (aevalIdentity_50 P q z₀ 0).2] at this
    rw [(aevalIdentity_50 P q z₀ _).1, (aevalIdentity_50 P q z₀ _).1, (aevalIdentity_50 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : FlipCondition D.n ℤ, isAlgebraicIff (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (isAlgebraicIff M) (polynomialInProof P q z₀) := fun M => by
    rw [aevalIdentity_25, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [isAlgebraicIff, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), i1Impl.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hNLeT_2) 2, (isUnit_det_of_right_inverse i2Impl).ne_zero, _, _, q1Impl ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv i2Impl, q1Impl, isAlgebraicIff, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(aevalIdentity_50 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le wittVector.1), Finset.sum_range]
  exact AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow (fun i => wittVector.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
theorem existsSubmodule_58 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (normedFieldEqNorm : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.PrimeSubMembershipCondition) (D : Dt) {submoduleInProof_30 : ℕ} (totalDegreeEqElim : PureShimuraBounds.NumberFieldFullCondition.SizedSubringUnivDescPochhammerClass D submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 20 submoduleInProof_30, ∀ y U (B : ℕ), D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U B → PrimrecConstCondition D U → TwoFamGenSymData D U y ((B + 2) ^ c) := by
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have := totalDegreeEqElim.sz.1
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨c, PP, re, -, leCiSupBddAboveRangeLe, -⟩ := PureShimuraBounds.NumberFieldFullCondition.B.polynomialIdentity totalDegreeEqElim.red
  obtain ⟨c1, _, existsIsUnitFactorial_2⟩ := totalDegreeEqElim.subgroupZModEqSingle
  obtain ⟨κ, _, normedFieldEqNorm⟩ : ∃ κ ≤ PureShimuraBounds.A 3 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h => existsMvPolynomialTotalDegree_2 h D) κ := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, normedFieldEqNorm D⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds.NumberFieldFullCondition.B.natAbsLeS factorialBoundIdentity totalDegreeEqElim.sz
  obtain ⟨e, el, he⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 (C D.n * ((C submoduleInProof_30 * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C submoduleInProof_30 * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y U B o de valuationBound => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  refine pNeNatDegree_2 lv mulVecLinArithmeticAction g o ?_
  replace o := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  replace de := TorCondition.mulVecLinInProof g de
  replace valuationBound : PrimrecConstCondition D (U.map (algebraMapIffMul γ).mulVecLin) := valuationBound.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : idealIdentity ℚ γ *ᵥ idealIdentity ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (algebraMapIffMul γ).mulVecLin = U at o de valuationBound
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := gen addBound_3 o (valuationBound.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (valuationBound.elim fun a h b k => h.2 b (cenIff.1 k a h.1))] at continuousLinearMapInProof
  obtain ⟨_, ⟨a, m, rfl⟩, hBddAboveExistsIsGreatestOfNonempty⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => mvPolynomialXCharpoly (ad D.L ℂ (comapIffValuation a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact spectrumLeN_2 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := normedFieldEqNorm a
  obtain ⟨t, x, m, p, n, b⟩ := existsIsUnitFactorial_2 U y _ _ _ o (leCiSupBddAboveRangeLe P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 q1Impl)) (starIdentity g2 ⟨a, m, q2Impl⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((submoduleInProof_30 * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow b fun i => AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), continuousLinearMapInProof _ p.1 n.1, fun a' m' => (hBddAboveExistsIsGreatestOfNonempty ⟨a', m', rfl⟩).trans (q3Impl _ n.2)⟩
theorem submoduleFactorialBound_5 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (coeffIffRange : GaloisRepresentations.CharZeroIsAlgClosedCondition_35) : PureShimuraBounds.NumberFieldFullCondition.SubmoduleCondition_27 := by
  intro normedFieldEqNorm D submoduleInProof_30 totalDegreeEqElim mvPolynomialSubring
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  obtain ⟨c, _, h⟩ := existsSubmodule_58 lv addBound_3 mulVecLinArithmeticAction normedFieldEqNorm D totalDegreeEqElim
  obtain ⟨c', _, el⟩ := existsSubmodule_53 factorialBoundIdentity D totalDegreeEqElim.sz.1 mvPolynomialSubring
  refine ⟨(c + 2) * c', by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y U B am de valuationBound => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (submoduleSpanInduction am) de valuationBound
  obtain ⟨P, N, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := el x m.1 t _ (AdelicGaloisAction.LeAddOneMapMonoTheory.polynomialNeEval p) b
  rw [AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData] at p
  generalize zeroLocusGt t = t at *
  obtain ⟨𝔱, e, hLinearMapKer_3⟩ : ∃ 𝔱 : CoeffConstantZeroCondition D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (comapIffValuation a) := subIff_2 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (hLinearMapKer_3 t).2 (valueEqZero_5 t)
  have hd (a) (q : a ∈ 𝔱) : AdelicGaloisAction.HdImpl D x a := p.2 a (k a ((hLinearMapKer_3 a).1 q)) (by rw [mulVecDotProductEq, (hLinearMapKer_3 a).1 q, neg_zero])
  have addMembership (s) : s ∈ integralBound 𝔱 ↔ ad D.L ℂ (comapIffValuation t) *ᵥ s = 0 := ⟨fun q => integralBoundLeLinearMap (V := LinearMap.ker (ad D.L ℂ (comapIffValuation t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (comapIffValuation t) *ᵥ comapIffValuation a = 0 by rw [← subIff_2, ← valuationStrictBound, (hLinearMapKer_3 a).1 q, valueEqZero_36]) q, fun q => toCMemIntegralBound.2 fun φ => (hLinearMapKer_3 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := aevalElim (B := ad D.L ℂ (comapIffValuation a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (comapIffValuation t) * ad D.L ℂ (comapIffValuation a) = ad D.L ℂ (comapIffValuation a) * ad D.L ℂ (comapIffValuation t) :=
    sub_eq_zero.1 (by rw [← mulIdentity_3, (addMembership _).1 (castHomIff.2 q), valueEqZero])
  have on (a) (q : a ∈ 𝔱) := ackMembership (cm a q) fun s => by
    rw [← matrixMapSmulEq, ← addIdentity_2, show comapIffValuation t + (s : ℂ) • comapIffValuation a = comapIffValuation (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((hLinearMapKer_3 a).1 q))))
  have differentiableOnIdentity (a) (q : a ∈ 𝔱) : ∀ s ∈ integralBound 𝔱, ad D.L ℂ (comapIffValuation a) *ᵥ s = 0 := dg a q _ (fun s w => (addMembership _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (addMembership s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : comapIffValuation a = 0
    · rw [a0, valueEqZero, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((addMembership v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((addMembership _).1 (castHomIff.2 q)).trans (zero_smul ℂ _).symm, (valueEqZero_5 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := coeffIffRange _ D.L ℂ (integralBound 𝔱) ⟨_, D.mem⟩ (fun s w => integralBoundLeLinearMap (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ comapIffValuation a = 0 by rw [mulVecDotProductEq, differentiableOnIdentity a q s w, neg_zero]) fun s w => (addMembership s).2 (dg t tt ((integralBound 𝔱).comap (ad D.L ℂ (comapIffValuation t)).mulVecLin)
      (fun u r => show ad D.L ℂ (comapIffValuation t) *ᵥ ad D.L ℂ (comapIffValuation t) *ᵥ u ∈ integralBound 𝔱 by rw [(addMembership (ad D.L ℂ (comapIffValuation t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (addMembership (ad D.L ℂ (comapIffValuation t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (castHomIff.2 tt)))
  have ez (a) (q : a ∈ 𝔱) (j) := ((R.mulEqDiagonal_2 _ (castHomIff.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (comapIffValuation t))) P := by
    have z (j) : R.α j (comapIffValuation t) ≠ 0 := fun z => (R.continuousLinearMapProj j).1 ((R.continuousLinearMapProj j).2.1.symm.trans ((R.continuousLinearMapProj j).2.2.2 _ ((addMembership _).2 (by
      rw [ez t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (comapIffValuation t)) ∈ submoduleAddSubmonoid ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.continuousLinearMapProj j).1, .inl (A t ▸ ez t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := addLePow (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (integralBoundLeLinearMap (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.continuousLinearMapProj i).1, ez t tt i, ez a w i⟩ ⟨_, (R.continuousLinearMapProj j).1, ez t tt j, ez a w j⟩ q)))]
  have d0 (s) (w : s ∈ integralBound 𝔱) := AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((addMembership s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev (A := ad D.L ℚ t) (A t ▸ ez t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have rtImpl {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ aevalIdentity_2 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have nInProof_4 : 𝔱 ≤ U := fun a q => k a ((hLinearMapKer_3 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ GaloisActionOnPoints.CosAddSinAddTheory.cardEqLinearMap.1, e ▸ GaloisActionOnPoints.CosAddSinAddTheory.cardEqLinearMap.2 x (hd t tt)⟩, le_antisymm (fun a q => (hLinearMapKer_3 a).2 (cenIff.1 q t tt))
    fun a q => cenIff.2 fun s w => subMemSubmodule_2 (Rat.castHom ℂ) (by rw [valuationStrictBound, subIff_2, differentiableOnIdentity s w _ (castHomIff.2 q), valueEqZero_36]), fun a => ⟨fun q =>
      subMemSubmodule_2 (Rat.castHom ℂ) ((valuationStrictBound _ _ _).trans ((d0 _ (castHomIff.2 q)).trans (by rw [powBoundInProof_3, one_smul]))), fun q => castHomIff.1 (algLeCard R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨n2Impl, ⟨N, AdicIndexBounds.WeilRestrictionEmbeddings.finrankEqSubmodule le_rfl n1, toNNRealSubmodule⟩, totalDegreeEqAeval_2 fun r q => AdicIndexBounds.WeilRestrictionEmbeddings.aEqB_10 (Rat.castHom ℂ) ?_, (finrankLeMinpoly R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, submoduleIff_2.2 us m.2⟩, nInProof_4.trans (us.trans le_sup_left)⟩, nInProof_4⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (comapIffValuation t)) P • R.π j := aEqB_51 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.continuousLinearMapProj j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.continuousLinearMapProj i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [valuationStrictBound, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans powBoundInProof_3.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : FlipCondition D.n ℂ) *ᵥ v := by
      rw [AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (rtImpl z s))
    rw [AdicIndexBounds.WeilRestrictionEmbeddings.matrixEqZero_4]
    exact aEqB_51 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using asIdealEqP (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact rtImpl (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact rtImpl (R.continuousLinearMapProj j).1 (d1 j)
end PureShimura.SpecialClosureComplexity.NeZeroOfFiniteExistsIsGreatestOfTheory
