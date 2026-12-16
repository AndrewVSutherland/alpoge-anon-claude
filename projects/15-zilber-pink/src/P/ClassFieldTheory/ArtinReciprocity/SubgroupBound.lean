import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.ArtinReciprocity.Ideal
import P.ClassFieldTheory.ArtinReciprocity.SubgroupIffAsIdeal
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.ValuePos
import P.ClassFieldTheory.ArtinReciprocity.EmbeddingOfIsRealPos2
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqQ
import P.ClassFieldTheory.ArtinReciprocity.AsIdealDvdFractionalIdeal

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma aMemSubgroup_2 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (intNormInProof_2 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ subgroupInProof_20 K q 0 := by
  obtain ⟨t, htA, cardLeOfAddLeRight⟩ := Set.not_subset.mp hA
  have algebraicClosureInProof_18 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp algebraicClosureInProof_18
  have hspanImpl : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' hspanImpl
  have huqImpl : u ∉ q := by
    intro huqImpl
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr huqImpl)
    rcases (hq.mul_le).mp h1 with h | h
    · exact cardLeOfAddLeRight ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [powIff q 0 a]
  refine ⟨u, t, huqImpl, cardLeOfAddLeRight, ?_, by simp⟩
  have hAddIdentity_21 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ hAddIdentity_21
  rw [hu', ← intNormInProof_2]
  ring

private lemma fractionalIdealEqZero_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma iEqIdeal (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = idealInProof_38 S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold idealInProof_38
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma qMemS_2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, hJImpl, hJq⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at hJImpl
  have hJpImpl : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJImpl.1
  have hJmaxImpl : J.IsMaximal := (Ideal.isPrime_of_prime hJpImpl).isMaximal hJpImpl.ne_zero
  rw [← hJmaxImpl.eq_of_le hq.ne_top hJq]
  exact not_not.mp hJImpl.2

private lemma mLeFinInf (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ finInf K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (finInf K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold finInf
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma mulIdentity_1326 (mvPolynomialBound_2 subIsSymm Rx SingleSubAddCancelCondition sα sβ n1 m1 n2Impl prodEqMul MulIdentityElimBoundCondition mulIdentityEqMatrix mulIdentityIdeal mulIdentityIdeal_2 : Ideal (𝓞 K))
    (hrel : sα * MulIdentityElimBoundCondition * mvPolynomialBound_2 = sβ * mulIdentityEqMatrix * subIsSymm) (h1 : n1 * MulIdentityElimBoundCondition = m1 * mulIdentityIdeal) (h2 : n2Impl * mulIdentityEqMatrix = prodEqMul * mulIdentityIdeal_2) :
    mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) =
      subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by
  calc mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix)
        = (sα * MulIdentityElimBoundCondition * mvPolynomialBound_2) * (n2Impl * mulIdentityEqMatrix) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by ring
    _ = (sβ * mulIdentityEqMatrix * subIsSymm) * (prodEqMul * mulIdentityIdeal_2) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by rw [hrel, h2]
    _ = (m1 * mulIdentityIdeal) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by ring
    _ = (n1 * MulIdentityElimBoundCondition) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by rw [h1]
    _ = subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by ring

theorem subgroupBound_4 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m)).index ≤
      cardQuotInProof K M m := by
  classical
  have hS : valueEqZero_7 K m ⊆ T ∪ valueEqZero_7 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := quotientCarrierIdentity (M := M) m hm (T ∪ valueEqZero_7 K m) hS
  have hpos := valuePos_75 (M := M) m hm
  have hfin : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact hpos.ne'
  have hkerImpl : Φ.ker.index ≤ cardQuotInProof K M m := by
    rw [Subgroup.index_ker, ← AlgebraMapCondition_5.cardIdentity_23]
    calc Nat.card Φ.range ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have hKerEqBy_2 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices lenInProof_12 : Φ.ker ≤ subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m) from
    (Nat.le_of_dvd hKerEqBy_2 (Subgroup.index_dvd_of_le lenInProof_12)).trans hkerImpl
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have hAEqUnits : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) hIsIntegralIdentity)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have hUnitsIdentity_10 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) hIsIntegralIdentity) := by
    rw [hAEqUnits, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have hAevalIdentity_7 := congrArg Units.val hUnitsIdentity_10
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, AlgebraMapCondition_5.quotientCarrier_5] at hAevalIdentity_7
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := hAevalIdentity_7
  obtain ⟨adjoinMembership_3, a₁, b₁, ha₁, hb₁, hJA, hMvPolynomialIdentity_6, hAdjoinMembership_9⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, hBeq, hIntNorm_4⟩ := hM B hB
  have extInProof_15 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have inlInr : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have hIdealIdentity_41 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := hIdealIdentity_41 a₁ b₁ A adjoinMembership_3 hMvPolynomialIdentity_6
  have hN2 := hIdealIdentity_41 a₂ b₂ B JB hBeq
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := iEqIdeal (T ∪ valueEqZero_7 K m) _ hx'
  have hysImpl := iEqIdeal (T ∪ valueEqZero_7 K m) _ hy'
  obtain ⟨Rx, castAddInProof_7⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨SingleSubAddCancelCondition, natAddInProof_5⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← castAddInProof_7] at hxs
  rw [← natAddInProof_5] at hysImpl
  have hUnionIdentity_17 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (castAddInProof_7 ▸ h)
  have hUnionIdentity_10 : ∀ q : Ideal (𝓞 K), q.IsPrime → SingleSubAddCancelCondition ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (natAddInProof_5 ▸ h)
  have hIdealDistinct_17 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (SingleSubAddCancelCondition * Ideal.relNorm (𝓞 K) adjoinMembership_3) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ hIdealDistinct_17
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, hysImpl]
    exact mulIdentity_1326 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have hDegreeEqLeTrans : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have realInProof_93 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have hNeIdentity : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (hNeIdentity _ hb₁) (hNeIdentity _ ha₂)) (mul_ne_zero (hNeIdentity _ ha₁) (hNeIdentity _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [hNeIdentity _ ha₁, hNeIdentity _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← extInProof_15, ← extInProof_15, ← extInProof_15, ← extInProof_15]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ subgroupInProof_48 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ * n⁻¹
  have computableGtIdentity : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [computableGtIdentity]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [subgroupInProof_39, Subgroup.mem_inf]
    constructor
    · rw [embeddingOfIsRealIff]
      intro v hvImpl
      have h1 := hα.2.2 v hvImpl
      have h2 := hβ.2.2 v hvImpl
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := embeddingOfIsRealPos_5 v hvImpl _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := subgroupInProof_20 K p (finInf K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases hpmImpl : p ∈ valueEqZero_7 K m
      · refine le_sup_left (b := subgroupInProof_48 K M) ?_
        have hUniqueFactorizationMonoidEq : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp hpmImpl
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hUniqueFactorizationMonoidEq
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hUniqueFactorizationMonoidEq)
        have hmkImpl := mLeFinInf m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [powIff p (finInf K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply hmkImpl
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h hpmImpl
        have hmult : finInf K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hpmImpl (Multiset.mem_toFinset.mpr h))
        rw [hmult]
        have hIsMaximalEqIdeal := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, hIsMaximalEqIdeal.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hIsMaximalEqIdeal (RingOfIntegers.not_isField K)⟩
        refine (subgroupIffAsIdeal (M := M) v _).mpr ?_
        have hspImpl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr hDegreeEqLeTrans
        have hSDistinct : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr realInProof_93
        rw [hspImpl, FractionalIdeal.count_mul K v hSDistinct (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have hCNotMemAdjoin : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have hCBound_2 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hx').1
        have hcyImpl : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα hCNotMemAdjoin) hcx,
          FractionalIdeal.count_mul K v hsα hCNotMemAdjoin,
          FractionalIdeal.count_mul K v (mul_ne_zero hSDistinct hCBound_2) hcyImpl,
          FractionalIdeal.count_mul K v hSDistinct hCBound_2] at hc
        have hzeroImpl : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((idealInProof_38 (T ∪ valueEqZero_7 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply fractionalIdealEqZero_3
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [hzeroImpl, hzeroImpl] at hc
        have hdA := asIdealDvdFractionalIdeal (M := M) v A hA
        have hdB := asIdealDvdFractionalIdeal (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub hdA hdB
  · rw [subgroupInProof_31, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hIsMaximalIdentity, hqS⟩
    refine aMemSubgroup_2 q hIsMaximalIdentity.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (inlInr _ ha₁)) (inlInr _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hIsIntegralIdentity realInProof_93)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_10 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ adjoinMembership_3 hJA q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hAdjoinMembership_9 Q hQ isCoprimeIdeal_4))
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_17 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ JB hJB q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hIntNorm_4 Q hQ isCoprimeIdeal_4))

end NormIndex

end ArtinReciprocity

end DeductionImpl
