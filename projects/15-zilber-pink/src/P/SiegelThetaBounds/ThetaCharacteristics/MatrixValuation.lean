import P.SiegelThetaBounds.ThetaCharacteristics.AddCasesSym

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity EvenAevalIdentityValuationData matrixInProof_49 SubgroupCondition)
variable {g r : ℕ}

lemma coreConditionIffCastRingHom {G N : ℕ} {A B : matrixSymplecticGroup G ℤ} : CoreCondition N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma aevalIdentityIdentity_111 {G N : ℕ} {a : matrixSymplecticGroup G ℤ} (h : CoreCondition N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : LtImpl G) :
    ∃ n, aevalIdentity_2 (a *ᵥ x) (a *ᵥ y) = aevalIdentity_2 x y + N * n := by
  obtain ⟨C, hC⟩ := matrixIff.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [aevalIdentity_2, aevalIdentity_2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma existsCoreCondition_2 {G N : ℕ} {a : matrixSymplecticGroup G ℤ} (h : CoreCondition N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', CoreCondition N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [coreConditionIffCastRingHom, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, coreConditionIffCastRingHom.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma submoduleSystem_4 (a : matrixSymplecticGroup (g + r) ℤ) (c : LtImpl g) : pp (a *ᵥ inrGtEqMatrix c) = coeffMembership a *ᵥ c := by
  ext i
  change ∑ j, a (e3Impl g r (.inl i)) j * inrGtEqMatrix c j = ∑ j, coeffMembership a i j * c j
  rw [← (e3Impl g r).sum_comp, Fintype.sum_sum_type]
  simp only [inrGtEqMatrix, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma nDivisibility {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : matrixSymplecticGroup (g + r) ℤ}
lemma inrNatAddEq (h : matrixInProof_40 L a) (x : LtImpl (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma powDvdLow (h : matrixInProof_40 L a) (j : Fin r) (i : idealMvPowerSeries_2 (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := existsCoreCondition_2 h.2.1
  obtain ⟨C, hC⟩ := matrixIff.1 ha
  refine lDivisibility (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := aevalIdentityIdentity_111 h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : aevalIdentity_2 (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = aevalIdentity_2 (a' *ᵥ z) (low ℤ g j) := by
    simp only [uniformBounds_28, inrNatAddEq h, lowEqZero_2, lowEqZero_3, aevalIdentityEqZero_4, dotProduct_zero]
  rw [e, aevalIdentityIdentity_20, aevalIdentityIdentity_44, hn, t, aevalIdentityIdentity_9, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma subDivisibility_7 (h : matrixInProof_40 L a) (x : LtImpl (g + r)) (i : idealMvPowerSeries_2 g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (e3Impl g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((powDvdLow h j (e3Impl g r (.inl i))).trans (dvd_of_eq ?_))
    simp [lowEqSingle]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma submoduleIffEvalIff {x : LtImpl (g + r)} : submoduleInProof_39 L x ↔ ∃ (o : Ox r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • evalIff_4 o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← evalIffEqInlIdentity] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, vAddRingChar g (μ • evalIff_4 o) (.inr (Fin.natAdd g j)) = μ * evalIff_4 o j := fun j => congrFun (wIdentity_11 (g := g) (μ • evalIff_4 o)) j
    exact ⟨vAddRingChar g (μ • evalIff_4 o), ⟨o, μ, h1, fun j => by rw [e, ← evalIffEqInlIdentity]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma submoduleInProof_405 {x y : LtImpl (g + r)} (h : submoduleInProof_39 L x) (e : wt y = wt x) : submoduleInProof_39 L y := submoduleIffEvalIff.2 (e ▸ submoduleIffEvalIff.1 h)
lemma submoduleInProof_560 {x : LtImpl (g + r)} (e : wt x = 0) : submoduleInProof_39 L x := submoduleIffEvalIff.2 ⟨none, 0, by simp, by simp [e]⟩
lemma addEqAevalIdentity_4 {F : Type} [Field F] {ζ : ℤ → F} {u : LtImpl (g + r) → F} (S : subringInProof_5 (2 * L) ζ u) (h : matrixInProof_40 L a) (y : LtImpl (g + r))
    (c : LtImpl g) : u (a *ᵥ (inrGtEqMatrix ((L : ℤ) • c) + y)) = ζ (aevalIdentity_2 (inrGtEqMatrix ((L : ℤ) • c)) y) * addCasesSym ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := matrixIff.1 h.1
  obtain ⟨n, hn⟩ := aevalIdentityIdentity_111 h.2.1 (inrGtEqMatrix ((L : ℤ) • c)) y
  have p : pp (a *ᵥ inrGtEqMatrix ((L : ℤ) • c) - inrGtEqMatrix ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, submoduleSystem_4, addEqA, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.centerInvariant (inrGtEqMatrix ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, inrNatAddEq h, sub_self])
  rw [aevalIdentityIdentity_10, aevalIdentityIdentity_55, p, aevalIdentityIdentity_20, hn] at this
  rw [mulVec_add, addCasesSym, ← mul_assoc, ← S.pure.addLePow_4, aevalIdentityIdentity_26 (inrGtEqMatrix _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine mulOneMatrixIdentityEq S.pure (aevalIdentity_2 (C *ᵥ c) c + n) ?_
  rw [aevalIdentityIdentity_9, aevalIdentityIdentity_9, aevalIdentityIdentity_13]; push_cast; ring
end

theorem matrixValuation (H : MatrixCoreConditionCondition) : OddValuationSubringCondition := by
  intro g r M L c₀ hM hL T hT κ O a b v1 hInfinitePlaceEqNormEmbeddingEq G ha hb e
  obtain ⟨valuationInProof_88, matrixInProof_152⟩ := powEqOne_3 O.valuation (valuationEqOne_19 _ M) (valuationEqOne_19 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have mvPolynomialInProof : k ≠ 0 := by rintro rfl; simp [hk] at valuationInProof_88
  have hLNonneg : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (powEqOne_3 O.valuation (by simpa using valuationEqOne_19 O.valuation 2) (valuationEqOne_19 _ (2 * k)) (by
    rw [← valuationInProof_88, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := subringMatrix_6 H hLNonneg hT (valueNeZero_310 G)
  have ga := valuationEqOne_63 H hT hk mvPolynomialInProof v2 G hLNonneg
  have hP := subgroupConditionMatrix hLNonneg
  generalize mulNotMemNonunits L c₀ T = u at e S ga ⊢
  generalize matrixInProof_49 (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := oneIdentity_31 v S.pure (by omega)
  have algebraMapInProof : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have ofNatCond : IsCoprime (L : ℤ) 4 := by simpa using algebraMapInProof.pow_right (n := 2)
  have hCardEqCardUnionLe : IsCoprime (L : ℤ) 16 := by simpa using algebraMapInProof.pow_right (n := 4)
  have finsuppStrictBound : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, inrNatAddEq ha, inrNatAddEq hb, sub_self]
  have s1 : ∀ x, submoduleInProof_39 L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : LtImpl (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : subringInProof_5 (2 * L) ζ' u' := subringInProof_5.comapSubmodule v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine subDivisibility_13 L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (finsuppStrictBound x) (κ := ρ ⟨κ, hInfinitePlaceEqNormEmbeddingEq.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((isLocalRingIffValuation_3 v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((isLocalRingIffValuation_3 v _).1 this).ne v2
    · refine oneIdentity_17 v matrixInProof_152 ?_ ((isLocalRingIffValuation_3 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← mulEqPow_5 S.pure, ← powEqOne_7 S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (isUnitInProof_23 S''.pure (aevalIdentity_2 (inrGtEqMatrix ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← addEqAevalIdentity_4 S'' ha, ← addEqAevalIdentity_4 S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (isLocalRingIffValuation_3 v _).2 (e _ (submoduleInProof_405 hx (by simp)))
  have s2 : ∀ x, submoduleInProof_39 L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => nDivisibility fun i =>
    hCardEqCardUnionLe.symm.mul_dvd (by
      have := dvd_sub (subDivisibility_7 ha x i) (subDivisibility_7 hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have s3Impl : ∀ x, submoduleInProof_39 L x → u (a *ᵥ x) = ζ (aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.centerInvariant (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (finsuppStrictBound x), add_sub_cancel]
  have subIsSymm : ∀ x y, ∃ n : ℤ, aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = aevalIdentity_2 (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      aevalIdentity_2 (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := aevalIdentityIdentity_111 ha.2.1 x y
    obtain ⟨n', hn'⟩ := aevalIdentityIdentity_111 hb.2.1 x y
    have t := uniformBounds_28 (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [finsuppStrictBound, finsuppStrictBound, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [aevalIdentityIdentity_20, aevalIdentityIdentity_44, aevalIdentityIdentity_26 (b *ᵥ x) (a *ᵥ y), aevalIdentityIdentity_26 (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = aevalIdentity_2 (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [uniformBounds_28, finsuppStrictBound, inrNatAddEq hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have s4Impl : ∀ x, submoduleInProof_39 L x → v (ζ (aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : submoduleInProof_39 L (x + (2 * L : ℤ) • inrGtEqMatrix m) := submoduleInProof_405 hx (by rw [map_add, map_smul, addEqZero_7, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := nDivisibility (subDivisibility_7 hb (inrGtEqMatrix m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • inrGtEqMatrix m))) = 1 := by
      have := S.centerInvariant (b *ᵥ x + (2 * L : ℤ) • inrGtEqMatrix m) (d := (2 * L : ℤ) • (b *ᵥ inrGtEqMatrix m - inrGtEqMatrix m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, inrNatAddEq hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ inrGtEqMatrix m =
        b *ᵥ x + (2 * L : ℤ) • inrGtEqMatrix m + (2 * L : ℤ) • (b *ᵥ inrGtEqMatrix m - inrGtEqMatrix m) by module, this, map_mul, z, hm, one_mul]
    rw [s3Impl _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨n2Impl, h2⟩ := s2 (inrGtEqMatrix m) (submoduleInProof_560 (addEqZero_7 m))
    obtain ⟨toNNRealSubmodule, h3⟩ := subIsSymm (inrGtEqMatrix m) x
    have p1 := pr x (inrGtEqMatrix m) (addEqZero_7 m)
    have p2 := pr (inrGtEqMatrix m) (inrGtEqMatrix m) (addEqZero_7 m)
    rw [h1, aevalIdentityIdentity_9] at p1
    rw [h2, aevalIdentityIdentity_9] at p2
    rw [p1, h1, h2, aevalIdentityIdentity_9, aevalIdentityIdentity_13] at h3
    rwa [mulOneMatrixIdentityEq S.pure (b := aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * aevalIdentity_2 n1 (pp (b *ᵥ inrGtEqMatrix m)) - 16 * L * aevalIdentity_2 n2Impl n1 + 2 * L * toNNRealSubmodule +
      2 * L * aevalIdentity_2 n2Impl (pp (b *ᵥ inrGtEqMatrix m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • inrGtEqMatrix m) - b *ᵥ (x + (2 * L : ℤ) • inrGtEqMatrix m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ inrGtEqMatrix m - b *ᵥ inrGtEqMatrix m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_9, aevalIdentityIdentity_13, p1, p2, h3]; ring)] at this
  have realInProof_50 : v (κ - 1) < 1 := by
    have := s4Impl 0 (submoduleInProof_560 (map_zero _))
    rwa [mulVec_zero (A := b), aevalIdentityEqZero_4, S.pure.z0, Valuation.map_sub_swap] at this
  have cardGt : ∀ x, submoduleInProof_39 L x → ζ (aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    oneIdentity_17 v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, matrixInProof_152])
      (by rw [← mulEqPow_5 S.pure, ← powEqOne_7 S.pure (aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (s4Impl x hx) realInProof_50)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [oneIdentity_17 v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn realInProof_50, s3Impl x hx, cardGt x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = evalIff_4 o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => nDivisibility fun i => by
    have := s1 ((4 : ℤ) • x) (submoduleIffEvalIff.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact ofNatCond.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = evalIff_4 o → (L : ℤ) ∣ aevalIdentity_2 (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := cardGt ((4 : ℤ) • x) (submoduleIffEvalIff.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, aevalIdentityIdentity_9, aevalIdentityIdentity_13] at this
    rw [← castMatrix_2 S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : idealMvPowerSeries_2 (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = e3Impl g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (e3Impl g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : LtImpl (g + r)) = evalIff_4 o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := evalIffEqSingle_2 j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (e3Impl g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (finsuppStrictBound _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := evalIffEqSingle_2 j
  have wyImpl : wt (vAddRingChar g (evalIff_4 o')) = evalIff_4 o' := wIdentity_11 _
  have lo : (L : ℤ) ∣ aevalIdentity_2 (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ vAddRingChar g (evalIff_4 o')) := by
    by_cases c : wt (Pi.single p 1 : LtImpl (g + r)) = evalIff_4 o'
    · have := t2 o' _ c
      rw [uniformBounds_28, finsuppStrictBound, inrNatAddEq hb, hn, aevalIdentityIdentity_9, zero_dotProduct] at this ⊢
      rw [c] at this; rw [wyImpl]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨finiteIndexInProof_20, h''⟩ : ∃ finiteIndexInProof_20, wt (Pi.single p 1 + vAddRingChar g (evalIff_4 o')) = evalIff_4 finiteIndexInProof_20 := by
      rw [map_add, wyImpl]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := evalIffEqSingle (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨q1Impl, h1⟩ := t2 _ _ h''
    obtain ⟨q2Impl, h2⟩ := t2 _ _ ho
    obtain ⟨q3Impl, h3⟩ := t2 _ _ wyImpl
    obtain ⟨q4Impl, h4⟩ := subIsSymm (vAddRingChar g (evalIff_4 o')) (Pi.single p 1)
    rw [hn, aevalIdentityIdentity_13] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_10, h2, h3, h4] at h1
    exact algebraMapInProof.dvd_of_dvd_mul_left ⟨q1Impl - q2Impl - q3Impl + aevalIdentity_2 (pp (a *ᵥ vAddRingChar g (evalIff_4 o') - b *ᵥ vAddRingChar g (evalIff_4 o'))) n - 32 * L * q4Impl,
      by linear_combination h1⟩
  rw [uniformBounds_28, finsuppStrictBound, inrNatAddEq hb, hn, aevalIdentityIdentity_9, zero_dotProduct, wyImpl, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end OptimalSubvarieties.hPowIdentity_8
