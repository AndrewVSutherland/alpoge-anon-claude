import P.AbcPolynomialMethod.FinalStage.NumberFieldIsGaloisCondition
import P.AbcPolynomialMethod.FinalStage.PrimesIdentity
import P.AbcPolynomialMethod.FinalStage.Shift
import P.AbcPolynomialMethod.FinalStage.HyyHy

section

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open NumberField IsDedekindDomain
open scoped Pointwise

section NumberFieldIsGaloisCondition_13

variable {L : Type} [Field L] [NumberField L]

private theorem prodEqSum_7 {w : heightOneSpectrum_3 L} {q : ℕ} (hw : AlgebraMapDefsCondition w q) {ι : Type} (s : Finset ι)
    (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) : clsInProof_2 w q (∏ i ∈ s, f i) = ∑ i ∈ s,
        clsInProof_2 w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PadicValRatPadicValNatTheory.castPosHy L w q hw).1 1 one_ne_zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (PadicValRatPadicValNatTheory.castPosHy L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 hs), ih hs]

variable [IsGalois ℚ L]

private theorem sumEqPadicValRat {w : heightOneSpectrum_3 L} {q : ℕ} (hw : AlgebraMapDefsCondition w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, clsInProof_2 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  rw [← prodEqSum_7 hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (PadicValRatPadicValNatTheory.castPosHy L w q hw).1 _ (Algebra.norm_ne_zero_iff.2 hy)]
  simp

private theorem logIdentity_112 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

end NumberFieldIsGaloisCondition_13

theorem normNormNeZeroIff_2 : NumberFieldIsGaloisCondition_13 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hfin (q : Nat.Primes) : ∑ᶠ g : L ≃ₐ[ℚ] L, id (clsInProof_2 (w q) q (g y)) * Real.log q =
      padicValRat q (Algebra.norm ℚ y) * Real.log (q : ℕ) := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← sumEqPadicValRat (hw q) hy]
    rfl
  have hinf : ∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype, ← logIdentity_112 τ hy, ← Finset.sum_neg_distrib]
    rfl
  have hsum := (hasSumGtPadicValRat hN).tsum_eq
  rw [tsum_eq_finsum (primesDistinct hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  rw [primesLog_2, finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

private theorem cardEqNcard_2 {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (x : X) (Y : Set X) (hY : Y.Finite) (hYSubsetMulAction : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset)
      (by intro g hg; simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := hYSubsetMulAction hy
  refine Finset.card_nbij' (g₀⁻¹ * ·) (g₀ * ·) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩

private theorem valuationIffAsIdeal_6 {L F : Type} [Field L] [NumberField L] [Field F]
    [NumberField F] (τ : F →+* L) (w : heightOneSpectrum_3 L) (P : heightOneSpectrum_3 F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have hNeInProof : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    change _ ↔ w.valuation L (algebraMap F L y) < 1
    rw [← HeightOneSpectrum.valuation_liesOver L P w y]
    exact (pow_lt_one_iff_of_nonneg zero_le hNeInProof).symm

private theorem comapIdentity_23 {L F : Type} [Field L] [NumberField L] [Field F]
    [NumberField F] (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) =
      (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

private def heightOneSpectrum_22 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

private theorem asIdealLiesOver_2 {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (v : heightOneSpectrum_3 K) (hvImpl : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (heightOneSpectrum_22 q
        hq).asIdeal := by
  refine ⟨((heightOneSpectrum_22 q hq).isPrime.isMaximal (heightOneSpectrum_22 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rwa [heightOneSpectrum_22, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    map_natCast]

theorem toRingHomToAlgebra : NumberFieldIsGaloisCondition_8 := by
  intro L F _ _ _ _ _ σ w q P ⟨hq, hqw⟩ hqPImpl
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := heightOneSpectrum_22 q hq with hvImpl
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : w.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq w hqw
  have : P.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq P hqPImpl
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have hAsIdealIdentity_3 (g : G) : g • w.asIdeal ∈ X := ⟨inferInstance, inferInstance⟩
  have hcountImpl : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (valuationIffAsIdeal_6 ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [comapIdentity_23, Equiv.inv_apply]
    have := (hAsIdealIdentity_3 g⁻¹).1
    exact ⟨fun h => ⟨inferInstance, ⟨h.symm⟩⟩, fun ⟨_, h⟩ => h.over.symm⟩
  have hPrimrecSuccEqZero_3 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have hIdealIdentity_47 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have hIdealIdentity_45 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have hValuePos_32 : X.ncard ≠ 0 := fun h => Nat.card_pos.ne' (by rw [← hIdealIdentity_47, h, zero_mul])
  have hSqrtBound_2 : Y.ncard ≠ 0 := fun h => Nat.card_pos.ne' (by rw [← hIdealIdentity_45, h, zero_mul])
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← cardEqNcard_2 w.asIdeal X (Set.finite_of_ncard_ne_zero hValuePos_32) hPrimrecSuccEqZero_3]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hAsIdealIdentity_3)).symm
  have hNLePow_3 := cardEqNcard_2 w.asIdeal Y (Set.finite_of_ncard_ne_zero hSqrtBound_2)
    (hYX.trans hPrimrecSuccEqZero_3)
  obtain ⟨Q, _, _⟩ := Set.nonempty_of_ncard_ne_zero hSqrtBound_2
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have hmainImpl : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hValuePos_32) (by rw [← hGX, hIdealIdentity_47])
    rw [hNLePow_3, hS, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G,
      Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q),
      Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q), ← hGH, ← hIdealIdentity_45,
      Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L),
      Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)]
    ring
  have hordImpl : sInfMatrixGt P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [sInfMatrixGt, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [hvImpl, heightOneSpectrum_22]
  have hCardIdentity_64 : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast hmainImpl
  rw [hcountImpl, hordImpl, hnorm, Real.log_pow]
  push_cast
  linear_combination Real.log q * hCardIdentity_64

end ExplicitBounds.SharpInequalityReduction
