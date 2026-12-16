import P.PureShimuraVarieties.HermitianSymmetricDomains.MinpolyDvdCharpolyLagrange

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.MulVecSingleOneCastInjectiveTheory
open Matrix Polynomial PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open InvariantKernel (matrixInProof_8)
open AdicIndexBounds (Val matrixInProof_25)
variable {n : ℕ}

theorem algebraMapIdentity_4 {M B : FlipCondition n ℚ} {P : ℂ[X]} (h : aeval (matrixInProof_8 M) P = matrixInProof_8 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show matrixInProof_8 (M ^ k) = matrixInProof_8 M ^ k from map_pow ofIdMapMatrix_2 M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem oneLtLog {A : FlipCondition n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (matrixInProof_8 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := cardEqAlgebraMap ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (curBound A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply ofIdMapMatrix_2 A _).trans (by rw [minpoly.aeval, map_zero])
theorem monicEqAlgebraMap {A B : FlipCondition n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, eSImpl⟩ := oneLtLog a
  obtain ⟨T, gam_2, eT⟩ := oneLtLog b
  obtain ⟨s1, s2⟩ := zeroLocusNeEval eSImpl
  obtain ⟨t1, t2⟩ := zeroLocusNeEval eT
  obtain ⟨_, k1Impl, k2Impl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS gam_2) (Nat.mul_le_mul cS gam_2)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 k1Impl
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (k2Impl (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), algebraMapIdentity_4 (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, SubmoduleSubalgebraMonoConditionData S (matrixInProof_8 A) q.1 * SubmoduleSubalgebraMonoConditionData T (matrixInProof_8 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => SubmoduleSubalgebraMonoConditionData S (matrixInProof_8 A) z * SubmoduleSubalgebraMonoConditionData T (matrixInProof_8 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : matrixInProof_8 B * (SubmoduleSubalgebraMonoConditionData S (matrixInProof_8 A) q.1 * SubmoduleSubalgebraMonoConditionData T (matrixInProof_8 B) q.2) = q.2 • (SubmoduleSubalgebraMonoConditionData S (matrixInProof_8 A) q.1 * SubmoduleSubalgebraMonoConditionData T (matrixInProof_8 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (matrixInProof_8 B) (c.symm.map ofIdMapMatrix_2), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show matrixInProof_8 (A + (k : ℚ) • B) = matrixInProof_8 A + matrixInProof_8 ((k : ℚ) • B) from map_add ofIdMapMatrix_2 _ _, matrixIdentity_664, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem den (o : D.IntegralIdentityLogCondition 𝔱 x) {δ : FlipCondition D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : MvPolynomialIsHomogeneousCondition_2 N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.MatrixSubmoduleCondition 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : matrixInProof_4 δ *ᵥ x = x := sub_eq_zero.1 (TorCondition.submoduleIdentity_3 ((matrixInProof_4 δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := topEqAlg o.1 h.1 u (by rw [matrixIdentity_14 h, f]) N
  obtain ⟨g, G, e⟩ := aevalEqZero_35 (eA ▸ (Matrix.isIntegral A).map ofIdMapMatrix) s b
  obtain ⟨k, K, r, e'⟩ := G.pNeNatDegree N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.metricStrictBound p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, zeroLocusGt (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ zeroLocusGt a := fun a => by
    rw [TorCondition.castInProof, ← eA]
    exact congrArg (· *ᵥ zeroLocusGt a) (aeval_algHom_apply ofIdMapMatrix A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ zeroLocusGt a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * isKillingDistinct D.L ℚ), ← i, ← mul_assoc, MvPolynomialIsHomogeneousCondition.isKillingDistinct h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, matrixInProof_17, countableLeIntermediateField a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem ssImpl (o : D.IntegralIdentityLogCondition 𝔱 x) (ce : D.cenImpl 𝔱 = 𝔱) {b : MatrixMvPolynomialCondition D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (isAdicCompleteIdeal b)) (ad D.L ℝ x) := by
    have := mulIdentity_3 (L := D.L) x (isAdicCompleteIdeal b)
    rw [submoduleIff_4.1 (submoduleMembership (ce.ge m)) x o.2.2, valueEqZero] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine minpolySeparable_7 (R' := -ad D.L ℝ (isAdicCompleteIdeal b)) (TorCondition.posDefInProof o.1) ?_ ?_ <;> rw [← matrixIdentity_12]
  · rw [Dt.summableGtExp, mul_neg, neg_mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem aevalIdentity_46 (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) : subalgebraExpSym := fun D => by
  obtain ⟨c, PP, c0, R⟩ := fractionRingAlgebraMap D
  choose C hC using fun P => AdelicGaloisAction.LeAddOneMapMonoTheory.powBoundInProof_36 (D := D) leCiSupBddAboveRangeLe P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize hZImpl : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h totalDegreeIffEval fx => ?_⟩
  obtain ⟨d₁, b₁, ddImpl⟩ := den o h totalDegreeIffEval fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have auImpl := ((canonicalHeights D 3).1 γ).1 hγ |>.1
  have finrankEqProd := (TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix auImpl (submoduleSpanInduction o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r finrankEqProd (TorCondition.mulVecLinInProof auImpl ddImpl)
  have differentiableOnIdentity : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => cenIff.1 (ce.ge q) a p
  have gi : ∀ y, algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (idealIdentityIdentity γ).2).trans (one_mulVec y)
  have tm : ∀ w, zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [TorCondition.castInProof, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : MatrixMvPolynomialCondition D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s matrixCons ih =>
      obtain ⟨w, logMax_2, subringInProof_25⟩ := ih
      obtain ⟨k, bkImpl, ackBound_6⟩ := monicEqAlgebraMap (sub_eq_zero.1 (by rw [← mulIdentity_3, differentiableOnIdentity _ (tm w) _ (tm (Pi.single j 1)), valueEqZero])) (ssImpl o ce (tm w))
        (ssImpl o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem matrixCons, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (logMax_2 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast bkImpl) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [zeroLocusGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          addIdentity_2, matrixMapSmulEq]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ackBound_6, fun i p => Algebra.adjoin_singleton_le ?_ (subringInProof_25 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ackBound_6 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, logMax_2, subringInProof_25⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga subringInProof_25
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} := fun b p => gi b ▸ AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound pj finrankEqProd
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)}).toSubmodule.comap (matrixInProof_14 D.L ℚ ∘ₗ (algebraMapIffMul γ⁻¹).mulVecLin))
    (fun j => by have := subringInProof_25 j (Finset.mem_univ j); rwa [TorCondition.castInProof] at this) ⟨b, p, rfl⟩
  have zc : ofIdMapMatrix (ad D.L ℤ a) = ad D.L ℚ (zeroLocusGt a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := aevalEqZero_35 (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map ofIdMapMatrix) (ssImpl o ce ta) fun z u ne e => by
    rw [show matrixInProof_8 (ad D.L ℚ (zeroLocusGt a)) = ad D.L ℂ fun i => a i by ext i j; simp [matrixInProof_8, ad, zeroLocusGt, Matrix.sum_apply]] at e
    have e' : idealIdentity ℂ γ *ᵥ _ = idealIdentity ℂ γ *ᵥ _ := congrArg (idealIdentity ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, idealIdentityIdentity_3 auImpl, ← mulVec_mulVec, mulVec_smul, show idealIdentity ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (tBound (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using logMax_2 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.pNeNatDegree 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.metricStrictBound (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have a4Impl := Nat.pow_pos (n := 2) ddImpl.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← hZImpl]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨differentiableOnIdentity _ ta b, fun z => ce.le (cenIff.2 fun y p => ?_)⟩, al b⟩, ⟨F.finsuppAntidiagIffDegree, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (zeroLocusGt a)) q = ad D.L ℚ y := e
    have a1 := ev ((differentiableOnIdentity _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (valueEqZero_5 y))
    · rw [a2, h0, zero_smul]
    · rw [valueEqZero, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply ofIdMapMatrix _ _).symm.trans (Eq.trans ?_ (map_zero ofIdMapMatrix).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.rtImpl z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura.GaloisRepresentations.MulVecSingleOneCastInjectiveTheory
