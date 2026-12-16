import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.ClassGroupGal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.CastNeZeroValInjectiveTheory
open PureShimura PureShimura.SubmoduleMatrixCondition_3 PureShimura.SubmoduleMatrixCondition_3.CastNeZeroValInjectiveTheory PureShimuraBounds.K.CastNeZeroValInjectiveTheory NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance instNumberFieldExistsSingle (b : ℕ) : NumberField (existsSingle_2 b) := {}
theorem normalExistsSingle (b : ℕ) : Normal ℚ (existsSingle_2 b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(rangeIffIsAlgebraic h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance instIsGaloisExistsSingle (b : ℕ) : @IsGalois ℚ _ (existsSingle_2 b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (existsSingle_2 b) _ DivisionRing.toRatAlgebra _ (normalExistsSingle b)
theorem existsExistsSingleIsPrimitiveRoot (analyticAtInProof : l ≠ 0) (h : l ≤ b) : ∃ ζ : existsSingle_2 b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l analyticAtInProof
  ⟨⟨_, withReducibleLeRfl ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero analyticAtInProof) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (existsSingle_2 b).val) r Subtype.val_injective⟩
theorem isTotallyComplexExistsSingle (h : 4 ≤ b) : IsTotallyComplex (existsSingle_2 b) := (existsExistsSingleIsPrimitiveRoot four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem subringFinrank (h : 4 ≤ b) : K.CastNeZeroValInjectiveTheory.subringInProof b 6 (finrank ℚ (existsSingle_2 b)) ∧ K.CastNeZeroValInjectiveTheory.subringInProof b 151 (submoduleInProof_8 (existsSingle_2 b)) := by
  have := (sMemEval K.ForAllDataInProof.denIsIntegral h (polynomialBUnionRootsFinite b).toFinset fun z => (polynomialBUnionRootsFinite b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.CastNeZeroValInjectiveTheory.subringInProof b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).subringLinearMap (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem subringInProof_200 {i j c x : ℕ} (h : K.CastNeZeroValInjectiveTheory.subringInProof b j c) (k : K.CastNeZeroValInjectiveTheory.subringInProof c i x) : K.CastNeZeroValInjectiveTheory.subringInProof b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem aevalElim (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.CastNeZeroValInjectiveTheory.subringInProof b (700 * e) b' ∧ ∃ i φ, subringInProof_17 (subringMvPolynomial_3 (existsSingle_2 b) b) (subringMvPolynomial_3 (existsSingle_2 b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, subringInProof_309 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have evalIdentity := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := existsExistsSingleIsPrimitiveRoot p.ne_zero lb
    have := isTotallyComplexExistsSingle h
    obtain ⟨d, m⟩ := subringFinrank h
    have o : K.CastNeZeroValInjectiveTheory.subringInProof b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.subringLinearMap lb))).add ((((((m.mul (o.add m).cardEqAlgebraMap).add (o.subringLinearMap (b := 1) (by omega))).pow (o.subringLinearMap lb)).pow d)).mul (d.pow d))
    generalize hc : b + submoduleInProof_8 (existsSingle_2 b) + _ + _ = c at t
    obtain ⟨i, φ, prodEqMul⟩ := existsSubring_11 (K := existsSingle_2 c) (n := b + submoduleInProof_8 (existsSingle_2 b)) (k := k) (inclusion (withReducibleLeRfl_2 (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : existsSingle_2 b) : ℂ) p.pos
        obtain ⟨m1, prodEqMul⟩ := aevalEquivEqMinpoly γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, withReducibleLeRfl ⟨expand ℤ l (minpoly ℤ (γ : existsSingle_2 b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((existsSingle_2 b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(prodEqMul _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, maxLeMaxRightMap⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (subringInProof_200 t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((subringInProof_309 (factorialDvdFactorialValuationSubset (by omega))).comp prodEqMul).comp (subringInProof_309 (factorialDvdFactorialValuationSubset (by omega)))).comp maxLeMaxRightMap⟩

theorem mvPolynomialEqLam (g : submoduleCompletion F) : ContainsSpecialLinearElimCard_2 F := by
  intro R L _ _ m factorialBound le z matrixInProof_60 p q lt V _ h s w weightInProof finrankEqSubmodule
  have factorialBound : 65536 ≤ R := factorialBound
  obtain ⟨e, e0, e1, k⟩ := asIdealIdentity_2 L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := existsSingle_2 (R + e)) (n := R + e) (k := k) (inclusion (le.trans (withReducibleLeRfl_2 (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, prodEqMul⟩ := aevalElim e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := subringFinrank (b := R) (by omega)
  obtain ⟨d', n'⟩ := finrankBound_82 (inclusion le).toRingHom
  have o : K.CastNeZeroValInjectiveTheory.subringInProof R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.subringLinearMap matrixInProof_60).pow (d.subringLinearMap d')).mul ((o.subringLinearMap (b := 2) (by omega)).pow ((n.subringLinearMap n').cardEqAlgebraMap.pow (d.subringLinearMap d')))).subringLinearMap e1
  have y := (o.add ((o.subringLinearMap (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((subringInProof_200 (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.iterateAttributeLe (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp prodEqMul) q (u.trans_lt lt) (natDegreeLeN_2 (existsSingle_2 b).val.toRingHom q ⟨V, h⟩ fun a => withReducibleLeRfl_5 s u a a.2)
    ⟨w, weightInProof.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le finrankEqSubmodule)))⟩ finrankEqSubmodule

theorem tor (g : submoduleCompletion F) (pderivGt : matrixInProof_72 F) : TorsionPointsIsOfFinAddOrder (casesZero F) := by
  intro D c 𝔱 m R factorialBoundIdentity z matrixInProof_60 p q lt V h _ s
  obtain ⟨e, al, he⟩ := pderivGt D c 𝔱 R factorialBoundIdentity
  have ch := g.subMemSubmodule factorialBoundIdentity.1.1
  have n := factorialBoundIdentity.1.2.1.1
  have := isTotallyComplexExistsSingle (b := F R) (by omega)
  let j := (existsSingle_2 (F R)).val.toRingHom
  have ii : ∀ {a} {x : existsSingle_2 (F R)}, IsAlgebraicSubringCondition a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.ForAllDataInProof.denIsIntegral _ _ (K.P.algebraMapIff_2 j k)).2.2.2.2.1
  have totalDegreeIffEval : ∀ {x : existsSingle_2 (F R)}, IsAlgebraicSubringCondition (F R) x.1 → IsAlgebraicSubringCondition (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have y1Impl := g.cardEqAlgebraMap (F (F (F R))) le_rfl
  have y2 := g.mul _ y1Impl y1Impl
  have hRLeY := g.mul _ (show m ≤ _ by omega) y2
  refine wEqRepr factorialBoundIdentity.2.1 z e he j (.of fun a i => ⟨e i a, withReducibleLeRfl (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (valuationEqOne_111 j q h (fun v => mvPolynomialEqLam g _ (existsSingle_2 (F R)) _ (show 65536 ≤ _ by omega) (withReducibleLeRfl_2 (by omega)) (by positivity) hRLeY p q (by omega) V h h
      (withReducibleLeRfl_5 s (by omega)) _ v.isMaximal) (fun a => withReducibleLeRfl_5 s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.addMemIsUnitNonsingInvIff ((totalDegreeIffEval (al i a)).up (by omega)) (g.instInvMatrix (fun a i => totalDegreeIffEval (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : existsSingle_2 (F R), IsAlgebraicSubringCondition (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, totalDegreeIffEval a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, valuationEqOne_50 (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ AckLeAckLtAckRightTheory.subringInProof_14 (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.cardEqAlgebraMap _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact valuationEqOne_50 (K.P.algebraMapIff_2 j (g.leSuccSubring (K.P.algebraMapIff_2 (σ : existsSingle_2 (F R) →+* existsSingle_2 (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end PureShimuraBounds.M.CastNeZeroValInjectiveTheory
