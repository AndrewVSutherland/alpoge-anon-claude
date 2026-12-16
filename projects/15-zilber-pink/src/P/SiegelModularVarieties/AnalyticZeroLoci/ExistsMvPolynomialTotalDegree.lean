import P.SpecialClosureComplexity.AuxiliaryModularForms.ToFilterTendstoPiNhds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction IntermediateField Module NumberField
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {M : ℕ} {D : Dt}

theorem valuationEqOne_16 (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem submoduleZModEqAlg (D : Dt) (M0 : 0 < M) : ∃ Δ : Finset (memPts D.n), ∀ γ ∈ D.subMembership 3, ∃ δ ∈ Δ, δ ∈ D.subMembership 3 ∧ γ * δ⁻¹ ∈ D.subMembership M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : FlipCondition D.n (ZMod M)) (h : ∃ γ ∈ D.subMembership 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (subMembershipIff g (r1 _ ⟨γ, g, rfl⟩)).2 (expSymIffCastRingHom.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem subringMembershipIdentity_3 (C : D.BaseBaseIsAlgebraicYData) {a : ℕ} {𝒜 : Fin a → FlipCondition D.n ℚ} (L : MatrixZModCondition M 𝒜) {γ x} (g : γ ∈ D.subMembership M) (m : x ∈ D.X) (c₀) :
    subringMembership C M 𝒜 c₀ (arithmeticAction γ x) = subringMembership C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact mulDivMulLeftMulNeZeroIffLeftEq (arithmeticActionInProof_2 (C.base M L.1 (aevalIdentity_8 L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := mulDivMulLeftMulNeZeroIffLeftEq (arithmeticActionInProof_2 (b3Impl C) d (subsemiringDepMemOfEqOfMemMem (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← arithmeticActionIdentity_13, ← mulIdentity_18, ← e, mulIdentity_18, arithmeticActionIdentity_13] at this
  exact this
theorem existsRingHomEqLocusField (σ : ℂ ≃+* ℂ) : ∃ F : snocLast, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem ackBound (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R A0Impl intermediateFieldFrame d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have hMap_6 : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two hMap_6 m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) constantZeroImpl (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have h6Impl : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 h6Impl
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have h8Impl : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Impl : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) h6Impl
  have h10Impl : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right hMap_6 (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem existsMvPolynomialTotalDegree (f1 : ThetaFunctions.hcoordEach) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (valuationBound_5 : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (r2 : NumberFieldValuationSubringCondition_3) (ga : FiniteDimensionalFinrankCondition) (fr : PrimeOddCondition) : IsIntegralComapCondition := by
  intro D C M a 𝒜 L
  classical
  have M3Impl := aevalIdentity_8 L
  obtain ⟨N, inlInr_2, hN⟩ := fr D C M L.1 M3Impl
  obtain ⟨Δ, hΔ⟩ := submoduleZModEqAlg D L.1
  obtain ⟨e, he⟩ := valuationBound_5
  haveI := adjoin.finiteDimensional (C.base M L.1 M3Impl).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have submoduleInProof_24 := mul_ne_zero inlInr_2.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (ackBound (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I idealMembership x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((b3Impl C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.subMembership 3,
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (subringMembership C M 𝒜 c₀ x j) = subringMembership C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s wittVectorLow => by
    obtain ⟨γ, g, u, a1, a2⟩ := powEqZero C L.1 M3Impl (s _ I.2.2.1) wittVectorLow m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (mulDivMulLeftMulNeZeroIffLeftEq p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 M3Impl wittVectorLow).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) wittVectorLow a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (subringMembership C M 𝒜 c₀ x) (Δ.image fun δ => subringMembership C M 𝒜 c₀ (arithmeticAction δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← subringMembershipIdentity_3 C L d3 (addSubgroupMembership d2 m), ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (subringMembership C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI existsNumberFieldFinrank : NumberField (adjoin ℚ (Set.range (subringMembership C M 𝒜 c₀ x))) := {}
  have logLeNatAbs : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, existsNumberFieldFinrank, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => logLeNatAbs q)
    (Finset.sum_empty.ge.trans (idealMembership ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ notInPrime C y O]
  refine add_le_add (idealMembership _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => logLeNatAbs q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, submoduleInProof_24⟩
  obtain ⟨O, σ, v, valuationLtOne_6, b, b1Impl, b2Impl⟩ := hasDerivAtEqEta _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v valuationLtOne_6 ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v valuationLtOne_6 ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := finrankIdentityBound O ((C.base M L.1 M3Impl).1.model.ne x m)
  obtain ⟨K', _, -, -, subgroupInProof_7⟩ := fin s
  have intermediateFieldInProof_7 := hN x m γ g O s (valuationEqOne_16 O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, t3Impl⟩ => h' (.inr ⟨O, v, t, by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t1, (parNeZero p t).1 t2,
      by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t3Impl⟩)) s1 ((vEqZero_3 j s).2 s1) fun i => ⟨s2 i, by
        rw [← mapDivSubMembershipEq j]
        exact valuationLtOne_6 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, subgroupInProof_7 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := existsRingHomEqLocusField σ
  exact b2Impl ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (subringMembershipIdentity_3 C L intermediateFieldInProof_7 m c₀) i))) b1Impl))

end PureShimura.Z.subringInProof
