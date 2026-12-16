import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.AdicCompletionEqOrderOf
import P.ClassFieldTheory.LocalNormIndex.AlgebraMapIdentity3
import P.ClassFieldTheory.LocalNormIndex.ArithmeticActionEqT

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open DeductionImpl.ArtinReciprocity.AddMonoidEndTheory

private lemma uIdentity_29 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : unitsArithmeticAction K M F 1 u = u :=
  Units.ext (by change arithmeticActionImpl K M F 1 (u : F ⊗[K] M) = u; exact arithmeticActionEqEval _)

private lemma powEqAdditive_2 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((addMonoidEndInProof_5 (unitsArithmeticAction K M F σ)) ^ i) x = Additive.ofMul (unitsArithmeticAction K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, uIdentity_29]; rfl
  | succ i ih =>
    rw [pow_succ' (addMonoidEndInProof_5 (unitsArithmeticAction K M F σ)) i, pow_succ' σ i, mulIdentity_646]
    change (addMonoidEndInProof_5 (unitsArithmeticAction K M F σ)) (((addMonoidEndInProof_5 (unitsArithmeticAction K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma rangeIdentity_317 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma additiveIdentity_3 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, unitsArithmeticAction K M F (σ ^ i) u) := by
  rw [addMonoidEndInProof, rangeIdentity_317]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [powEqAdditive_2]
  rfl

private lemma rangeIdentity_190 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), arithmeticActionImpl K M F (σ ^ i) x = idealEqLog K M F x := by
  classical
  rw [idealEqLog, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma oneIdentity_335 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : idealEqLog K M F 1 = 1 := by
  simp only [idealEqLog, map_one, Finset.prod_const_one]

private lemma mulIdentity_989 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    idealEqLog K M F (x * y) = idealEqLog K M F x * idealEqLog K M F y := by
  simp [idealEqLog, map_mul, Finset.prod_mul_distrib]

private lemma adicCompletionIff_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ subgroupAdicCompletion_2 K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        idealEqLog K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, oneIdentity_335]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, mulIdentity_989, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← mulIdentity_989, Units.inv_mul, oneIdentity_335]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem indexEqFinrank (hcyc : IsCyclic Gal(M/K)) :
    (subgroupAdicCompletion_2 K M v).index = Module.finrank K M / cardIdeal K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have hnfImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := adicCompletionEqOrderOf (v := v) σ hσ
  have hm1 : Nat.card (KerRangeCarrier (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [additiveIdentity_3] at hx'
    have hprodImpl : ∏ i ∈ Finset.range (orderOf σ), arithmeticActionImpl K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := arithmeticActionEqT σ hσ x.toMul hprodImpl
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (unitsArithmeticAction K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / unitsArithmeticAction K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (arithmeticActionEqAlgebraMap σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : unitsArithmeticAction K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : arithmeticActionImpl K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have hallImpl : ∀ τ : Gal(M/K),
        arithmeticActionImpl K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [arithmeticActionIdentity_30]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := xEqAlgebraMap_4 _ hallImpl
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)).ker).comap π =
        (subgroupAdicCompletion_2 K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ subgroupAdicCompletion_2 K M v
    rw [adicCompletionIff_2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [additiveIdentity_3] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← rangeIdentity_190 σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (additiveIdentity_3 σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← rangeIdentity_190 σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), unitsArithmeticAction K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (submoduleField (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (subgroupAdicCompletion_2 K M v).index := by
    change ((addMonoidEndInProof (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [cardSubmoduleField, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (submoduleField (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / cardIdeal K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, hnfImpl]

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
