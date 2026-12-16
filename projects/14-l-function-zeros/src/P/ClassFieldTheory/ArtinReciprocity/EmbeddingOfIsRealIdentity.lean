import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne
import P.ClassFieldTheory.ArtinReciprocity.UnitsValPowEqPowValEq
import P.ClassFieldTheory.ArtinReciprocity.PrimeEqMul
import P.ClassFieldTheory.ArtinReciprocity.ExistsNumberFieldIsGalois
import P.ClassFieldTheory.ArtinReciprocity.RestrictNormalGal
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqPow
import P.ClassFieldTheory.ArtinReciprocity.InfinitePlaceAlgebraMap
import P.ClassFieldTheory.ArtinReciprocity.EmbeddingOfIsRealPos
import P.ClassFieldTheory.ArtinReciprocity.IdealIdentity
import P.ClassFieldTheory.ArtinReciprocity.IdealEqRestrictScalars
import P.ClassFieldTheory.ArtinReciprocity.IdealRelNorm
import P.ClassFieldTheory.ArtinReciprocity.IntNormMemM

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma powIffZMod_2 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma mulNeBot {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI hJImpl ⊢
  exact mul_ne_zero hI hJImpl

private lemma xEqY_98 {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem embeddingOfIsRealIdentity (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5) (h₂ : NumberFieldIsGaloisCondition_10)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ infinitePlaceIsReal_2 K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ infinitePlaceIsReal_2 K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        uniqueFactorizationMonoidInProof_2 K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := isCyclicInProof ψ hψ
  obtain ⟨m₀, hm₀, hIntNorm_3, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, hIntNorm_3, ?_⟩
  intro m hm hFindEqFindMin v hvImpl
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have hOrderOfEqCard : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hn0Impl : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, hTopNeBot, u, hu, hfu⟩ := isMaximalEqPow hab g₀ (𝔞 := ⊤) top_ne_bot
  have hOrderOfIdentity : orderOf (valuationBound_3 K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have hBotDistinct : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, polynomialCondition_12, j, hj, hordImpl⟩ := primeEqMul hN₀ hn0Impl 2
  have hAevalGtElim : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have hLtOfLeOfLtIdentity_11 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, hMulEqOneLeMulOfOneLeOfOneLe_2⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr polynomialCondition_12)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [hMulEqOneLeMulOfOneLeOfOneLe_2, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, galInProof_11, hunr⟩ :=
    existsNumberFieldIsGalois (K := K) (L := L) hQ
  have hPowIdentity_262 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := hPowIdentity_262 a
    obtain ⟨j, hj⟩ := hPowIdentity_262 b
    refine gEqH_3 hζ galInProof_11 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hIntNorm := hunr q₀ hq₀ hLtOfLeOfLtIdentity_11 hTopNeBot
  obtain ⟨hLinearIndependentGt, hFMemDep⟩ := valuationBoundIdentity_30 hζ galInProof_11 hab hab' hq₀ hLtOfLeOfLtIdentity_11 hTopNeBot hIntNorm
  have iteratedDerivInProof_2 : ∀ k : ℕ, valuationBound_3 K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hFMemDep, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (valuationBound_3 K L' q₀ ^ k).restrictNormal L = valuationBound_3 K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (valuationBound_3 K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hLinearIndependentGt
  obtain ⟨φ, c, hφ, hconj, hHcHcoeff, hc2Impl⟩ := algebraMapEqEmbedding_2 (L' := L') hAevalGtElim hζ v hvImpl
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [hOrderOfEqCard, ← hc2Impl]; exact orderOf_dvd_natCard _
  have hk0Impl : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have hValuationBoundIdentity_10 : (valuationBound_3 K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (valuationBound_3 K L q₀) * j by rw [hOrderOfIdentity, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hValuationBoundDistinct : valuationBound_3 K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hOrderOfIdentity, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hk0Impl h2
    omega
  have hRestrictNormalEqPowOrderOfEqOne : (c.restrictNormal L) ^ 2 = 1 := by rw [← hc2Impl]; exact pow_orderOf_eq_one _
  have hOneLeC_2 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hc2Impl; omega
  have hAlgebraMapLeT : c.restrictNormal L = valuationBound_3 K L q₀ ^ (k * j) :=
    xEqY_98 _ _ hRestrictNormalEqPowOrderOfEqOne hValuationBoundIdentity_10 hOneLeC_2 hValuationBoundDistinct
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [hordImpl, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hordImpl, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have hNeZeroEqLtOfLtOfLe : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = valuationBound_3 K L' q₀ ^ (k * j) := by
    refine gEqH_3 hζ galInProof_11 ?_ ?_
    · rw [hres, hAlgebraMapLeT]
    · rw [hHcHcoeff, iteratedDerivInProof_2, powIffZMod_2 hζ hAevalGtElim, Nat.cast_pow, hx, hNeZeroEqLtOfLtOfLe]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (valuationBound_3 K L' q₀) with hPInProof_3
  set E := IntermediateField.fixedField H with hBallIdentity_2
  have hCLeH : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := infinitePlaceAlgebraMap H φ c hconj hCLeH
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with ofComplexInProof_10
  have hComapIdentity_13 : w₀.comap (algebraMap K E) = v.1 := by
    rw [ofComplexInProof_10, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have hMulEqMulComm : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have hIdealNeBot : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    mulNeBot _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, hValueNonneg_24, hSubMemIdeal_2, hIntNorm_5, hLtOfLtOfLeIdentity_11⟩ := embeddingOfIsRealPos_2 hIdealNeBot w₀ hw₀
  have hEvalEqEvalMapAlgebraMap : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left hSubMemIdeal_2
  have measurableInProof_42 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right hSubMemIdeal_2
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := intNormMemM m measurableInProof_42
  have hValueEqZero_18 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have hIntNorm_2 : (γ : E) ≠ 0 := by exact_mod_cast hValueNonneg_24
  have hLtInProof_10 := embeddingOfIsRealPos_3 (K := K) hIntNorm_2 w₀ hw₀ hIntNorm_5 hLtOfLtOfLeIdentity_11
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [hValueEqZero_18]; exact (hLtInProof_10 v.1 v.2).1 hComapIdentity_13
  have hbw : ∀ w ∈ infinitePlaceIsReal_2 K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [hValueEqZero_18]
    exact (hLtInProof_10 w.1 w.2).2 (by rw [hComapIdentity_13]; exact fun h => hwv (Subtype.ext h.symm))
  have hb0Impl : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have hIdealDistinct_19 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have isCoprimeIdeal_4 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right hEvalEqEvalMapAlgebraMap)
  have idealInProof_74 : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ IdealIsMaximalCondition K L' (P.under (𝓞 K)) := by
    intro P hP hGamEqMeasurableRealToNNReal isDedekindDomainHeightOneSpectrum_8
    have hIdealIdentity_54 : γ ∈ P := hGamEqMeasurableRealToNNReal (Ideal.mem_span_singleton_self γ)
    have hIsMaximalEqIdeal : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP hEvalEqEvalMapAlgebraMap
      · have hL : IdealIsMaximalCondition K L (P.under (𝓞 K)) := by
          by_contra hltImpl
          exact hunr _ hIsMaximalEqIdeal hQp hltImpl isDedekindDomainHeightOneSpectrum_8
        have hmp : m ≤ P.under (𝓞 K) := hFindEqFindMin.trans ((hIntNorm_3 _ hIsMaximalEqIdeal).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp measurableInProof_42
    have h3 := P.sub_mem hIdealIdentity_54 h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, hHab_2, hAevalEqAlgebraMap_8⟩ := idealEqRestrictScalars (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one hIdealDistinct_19 isCoprimeIdeal_4 idealInProof_74
  rw [Ideal.relNorm_singleton] at hHab_2
  have hIdealIdentityIdentity_4 := idealIdentity_54 hValueNonneg_24 hEvalEqEvalMapAlgebraMap w₀ hw₀ hIntNorm_5 hLtOfLtOfLeIdentity_11
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have hMulEqMulNonneg : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have hRestrictScalarsIdentity_3 : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [hAevalEqAlgebraMap_8, hHcHcoeff, powIffZMod_2 hζ hAevalGtElim, hIdealIdentityIdentity_4, hNeZeroEqLtOfLtOfLe]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem hCLeH) hMulEqMulNonneg)
  have ht' : valuationBound_3 K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have hValuationBoundIdentity_16 : valuationBound_3 K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, hRestrictScalarsIdentity_3, inv_smul_smul]
  have hNt : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [iteratedDerivInProof_2] at hValuationBoundIdentity_16
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact hValuationBoundIdentity_16
    have h3 := (powIffZMod_2 hζ hAevalGtElim _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have onePoint_32 : valuationBound_3 K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hOrderOfIdentity]
    have hd := orderOf_dvd_of_pow_eq_one hNt
    rw [hordImpl] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have hkeyImpl : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans onePoint_32
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, hb0Impl, hb1, hbv, hbw, ?_⟩
  rw [hHab_2]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← hkeyImpl]
  exact unitsValPowEqPowValEq ψ hψ hc2Impl

end

end ArtinReciprocity

end DeductionImpl
