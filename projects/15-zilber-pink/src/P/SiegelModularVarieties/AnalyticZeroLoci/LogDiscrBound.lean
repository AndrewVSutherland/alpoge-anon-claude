import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialTotalDegree
import P.SiegelModularVarieties.LieNormalizers.ValuationBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction IntermediateField Module NumberField
open PureShimuraBounds (A IsAlgebraicSubringCondition)
open PureShimuraBounds.Z (monotoneIterateOfIdLeLtAckRightLe_2 addIdentity_20 finrankEqSubmodule lIdentity rBound_3)

theorem cardLeSubMembership (D : Dt) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (memPts D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.subMembership 3, ∃ δ ∈ Δ, δ ∈ D.subMembership 3 ∧ γ * δ⁻¹ ∈ D.subMembership M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.subMembership 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (subMembershipIff g (r1 _ ⟨γ, g, rfl⟩)).2 (expSymIffCastRingHom.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem expPos {d d' Y c : ℕ} {l R : ℝ} (intermediateFieldFrame : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) intermediateFieldFrame]

theorem logDiscrBound (f1 : ThetaFunctions.hcoordEach) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (r2 : NumberFieldValuationSubringCondition_3) (ga : FiniteDimensionalFinrankCondition) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (fr : PureShimuraBounds.Z.SubMembershipNotInPrimeCondition) : PureShimuraBounds.Z.NumberFieldSubalgebraCondition_22 := by
  intro D C b M a 𝒜 B addSubgroupInProof y k _ R I idealMembership x m p c₀
  classical
  have L := addSubgroupInProof.lv.1
  have M3Impl := aevalIdentity_8 L
  have hN := fr D C b M a 𝒜 B addSubgroupInProof
  obtain ⟨Δ, hEvalEqMvPolynomial_2, hΔ⟩ := cardLeSubMembership D L.1
  obtain ⟨E, _, e1, e2, e3Impl⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | IsAlgebraicSubringCondition b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI existsNumberFieldFinrank : NumberField (adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition b z}) := {}
    exact ⟨_, existsNumberFieldFinrank, fun z m => subset_adjoin _ _ m, h⟩
  have submoduleInProof_24 := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have uniformPointsIffValuationSubring : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at e3Impl; exact_mod_cast e3Impl) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b))).trans
      (((pow_succ _ _).ge.trans (finrankEqSubmodule (by omega) (by omega))).trans_eq (addIdentity_20 1 30 b))
  have sz := addSubgroupInProof.sz.1
  have IsOpenConvexCondition : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (rBound_3 1 _)) (hEvalEqMvPolynomial_2.trans (finrankEqSubmodule (b := A 1 b)
    ((finrankEqSubmodule (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := rBound_3 1 b; omega)))).trans
      ((pow_two _).ge.trans (finrankEqSubmodule (Nat.le_add_right _ 3) (by omega)))).trans (by rw [addIdentity_20, addIdentity_20]; exact monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((b3Impl C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.subMembership 3,
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (subringMembership C M 𝒜 c₀ x j) = subringMembership C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s z => by
    have wittVectorLow := z _ (e1 _ addSubgroupInProof.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := powEqZero C L.1 M3Impl (s _ I.2.2.1) wittVectorLow m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (mulDivMulLeftMulNeZeroIffLeftEq p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 M3Impl wittVectorLow).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) wittVectorLow a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (subringMembership C M 𝒜 c₀ x) (Δ.image fun δ => subringMembership C M 𝒜 c₀ (arithmeticAction δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← subringMembershipIdentity_3 C L d3 (addSubgroupMembership d2 m), ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (subringMembership C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI existsNumberFieldFinrank : NumberField ↥(adjoin ℚ (Set.range (subringMembership C M 𝒜 c₀ x)) ⊔ E) := {}
  have logLeNatAbs : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, existsNumberFieldFinrank, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    expPos (Y := A 31 b) (Finset.sum_empty.ge.trans (idealMembership ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ IsOpenConvexCondition)))))
      ((SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory.P.logLeFinrank_2 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (finrankEqSubmodule (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [addIdentity_20]; exact monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ notInPrime C y O]
  refine add_le_add (idealMembership _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => logLeNatAbs q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero submoduleInProof_24) (Nat.prod_primeFactors_dvd _)).trans uniformPointsIffValuationSubring))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, submoduleInProof_24⟩
  obtain ⟨O, σ, v, valuationLtOne_6, b, b1Impl, b2Impl⟩ := hasDerivAtEqEta _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have toNNRealInProof : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v valuationLtOne_6 ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v valuationLtOne_6 ⟨b, w, z⟩))) toNNRealInProof
  obtain ⟨s, s1, s2⟩ := finrankIdentityBound O ((C.base M L.1 M3Impl).1.model.ne x m)
  obtain ⟨K', _, -, -, subgroupInProof_7⟩ := fin s
  have intermediateFieldInProof_7 := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, t3Impl⟩ => h' (.inr ⟨O, v, t, by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t1, (parNeZero p t).1 t2,
      by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t3Impl⟩)) s1 ((vEqZero_3 j s).2 s1) fun i => ⟨s2 i, by
        rw [← mapDivSubMembershipEq j]
        exact valuationLtOne_6 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, subgroupInProof_7 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := existsRingHomEqLocusField σ
  exact b2Impl ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (subringMembershipIdentity_3 C L intermediateFieldInProof_7 m c₀) i)))) (fun z w => (hF z).2 (toNNRealInProof z w)) b1Impl))

end PureShimura.Z.subringInProof
