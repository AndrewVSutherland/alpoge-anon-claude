module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain
open scoped Pointwise

theorem cardEqNcard_2 {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (hYSubsetMulAction : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset) (by
      intro g hg
      simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := hYSubsetMulAction hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩
  · intro g _
    simp
  · intro h _
    simp

theorem valuationIffAsIdeal_6 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : PrImpl L) (P : PrImpl F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  constructor
  · intro h
    ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · intro h y
    let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have he : P.valuation F y ^ P.asIdeal.ramificationIdx' w.asIdeal = w.valuation L (τ y) :=
      HeightOneSpectrum.valuation_liesOver L P w y
    have hNeInProof : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy hNeInProof
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))

theorem comapIdentity_23 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

def heightOneSpectrum_22 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

theorem asIdealLiesOver_2 {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : PrImpl K)
    (hvImpl : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (heightOneSpectrum_22 q hq).asIdeal := by
  refine ⟨((heightOneSpectrum_22 q hq).isPrime.isMaximal (heightOneSpectrum_22 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [heightOneSpectrum_22, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact hvImpl

theorem toRingHomToAlgebra : NumberFieldIsGaloisCondition_8 := by
  intro L F _ _ _ _ _ σ w q P hw hqPImpl
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := heightOneSpectrum_22 q hq with hvImpl
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq w hqw
  have hPv : P.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq P hqPImpl
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have hValuationIdentity_7 : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have hAsIdealIdentity_3 : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have hcountImpl : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (valuationIffAsIdeal_6 ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [comapIdentity_23, Equiv.inv_apply]
    have := (hAsIdealIdentity_3 g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have hPrimrecSuccEqZero_3 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have hIdealIdentity_47 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have hIdealIdentity_45 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have hG0Impl : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hH0 : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have hValuePos_32 : X.ncard ≠ 0 := fun h => hG0Impl (by rw [← hIdealIdentity_47, h, zero_mul])
  have hSqrtBound_2 : Y.ncard ≠ 0 := fun h => hH0 (by rw [← hIdealIdentity_45, h, zero_mul])
  have hFDivisibility : X.Finite := Set.finite_of_ncard_ne_zero hValuePos_32
  have matroidIsBaseIff : Y.Finite := Set.finite_of_ncard_ne_zero hSqrtBound_2
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← cardEqNcard_2 w.asIdeal X hFDivisibility hPrimrecSuccEqZero_3]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hAsIdealIdentity_3)).symm
  have hNLePow_3 := cardEqNcard_2 w.asIdeal Y matroidIsBaseIff (hYX.trans hPrimrecSuccEqZero_3)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero hSqrtBound_2
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have hIdealIdentity_6 := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have hIdealIdentity_17 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have hEBound := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hAlgebraMapEqAeval_2 := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have hmainImpl : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hValuePos_32)
      rw [← hGX, hIdealIdentity_47]
    rw [hNLePow_3, hS, heX, hfX, hEBound, hAlgebraMapEqAeval_2, ← hGH, ← hIdealIdentity_45, hIdealIdentity_6, hIdealIdentity_17]
    ring
  have hordImpl : valuationIdentity P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [valuationIdentity, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [hvImpl, heightOneSpectrum_22]
  rw [hcountImpl, hordImpl, hnorm, Real.log_pow]
  have hCardIdentity_64 : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast hmainImpl
  push_cast
  linear_combination Real.log q * hCardIdentity_64

end Arithmetic.WittVectorMethod.NumberFieldSide
