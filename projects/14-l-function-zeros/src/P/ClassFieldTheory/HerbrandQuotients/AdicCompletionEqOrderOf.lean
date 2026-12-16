import Mathlib
import P.ClassFieldTheory.LocalNormIndex.AdicCompletionIdentity2
import P.ClassFieldTheory.LocalNormIndex.Subgroup
import P.ClassFieldTheory.LocalNormIndex.AdicCompletionIdentity
import P.ClassFieldTheory.HerbrandQuotients.QuotientGroupEqOrderOf
import P.ClassFieldTheory.HerbrandQuotients.MulIdentity
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldEquiv

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open DeductionImpl.ArtinReciprocity.AddMonoidEndTheory

private theorem linearIndependentGtIsIntegral (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have hFinrankLeFactorial : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) hFinrankLeFactorial)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) hFinrankLeFactorial) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem powEqAdditive {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (addMonoidEndInProof_5 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (addMonoidEndInProof_5 φ ^ i) (addMonoidEndInProof_5 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem additiveIdentity {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    addMonoidEndInProof (addMonoidEndInProof_5 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← powEqAdditive]
    simp only [addMonoidEndInProof, Finset.sum_range_succ]
    rfl

private theorem powEqOne_37 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : addMonoidEndInProof_5 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (powEqAdditive φ n x).trans (by rw [h]; rfl)

private noncomputable def mulIdentity_44 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem mulIdentityEqPow {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((mulIdentity_44 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem mulIdentityEqOne {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    SubmoduleFieldCondition (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n ∧ cardSubmoduleField (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n = 1 := by
  have hs0 : Subsingleton (submoduleField (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : submoduleField (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (addMonoidEndInProof (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n)
      have hx : (1 - addMonoidEndInProof_5 (mulIdentity_44 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : mulIdentity_44 φ W h u = u := by
        have h2 : u / mulIdentity_44 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have hCastToBlocks : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 hCastToBlocks
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (additiveIdentity _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [mulIdentityEqPow]
      exact hwu
  have hs1 : Subsingleton (KerRangeCarrier (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : KerRangeCarrier (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - addMonoidEndInProof_5 (mulIdentity_44 φ W h))
      have hx : addMonoidEndInProof (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show addMonoidEndInProof (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n (x : Additive W) = _ from additiveIdentity _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (mulIdentity_44 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [mulIdentityEqPow] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / mulIdentity_44 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [cardSubmoduleField, Nat.card_of_subsingleton (0 : submoduleField (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n),
    Nat.card_of_subsingleton (0 : KerRangeCarrier (addMonoidEndInProof_5 (mulIdentity_44 φ W h)) n)]
  norm_num

private theorem mulIdentityIdentity_8 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    SubmoduleFieldCondition (addMonoidEndInProof_5 (mulIdentity_44 φ W hW)) n →
      SubmoduleFieldCondition (addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        SubmoduleFieldCondition (addMonoidEndInProof_5 φ) n ∧ cardSubmoduleField (addMonoidEndInProof_5 φ) n =
          cardSubmoduleField (addMonoidEndInProof_5 (mulIdentity_44 φ W hW)) n *
            cardSubmoduleField (addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : addMonoidEndInProof_5 (mulIdentity_44 φ W hW) ^ n = 1 :=
    powEqOne_37 _ n fun x => Subtype.ext ((mulIdentityEqPow φ W hW n x).trans (hφ x))
  have hB : addMonoidEndInProof_5 φ ^ n = 1 := powEqOne_37 φ n hφ
  have hitImpl : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine powEqOne_37 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [hitImpl, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := mulIdentity_185 (addMonoidEndInProof_5 (mulIdentity_44 φ W hW)) (addMonoidEndInProof_5 φ)
    (addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem quotientGroupIdentity {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (SubmoduleFieldCondition (addMonoidEndInProof_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      SubmoduleFieldCondition (addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    cardSubmoduleField (addMonoidEndInProof_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      cardSubmoduleField (addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (addMonoidEndInProof_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      addMonoidEndInProof_5 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold cardSubmoduleField
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem rangeIdentity_213 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (arithmeticActionImpl K M F σ)^[i] x = idealEqLog K M F x := by
  classical
  unfold idealEqLog
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (arithmeticActionIdentity_30 σ i x).symm

private theorem powEqArithmeticAction (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((unitsArithmeticAction K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (arithmeticActionImpl K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem adicCompletionEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    SubmoduleFieldCondition (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      cardSubmoduleField (addMonoidEndInProof_5 (unitsArithmeticAction K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / cardIdeal K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := linearIndependentGtIsIntegral K M
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have hmemW := adicCompletionIff (v := v) α hα c hmul _ hj
  have etaleCoordinatesAeval : ∀ u ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1),
      unitsArithmeticAction K M (v.adicCompletion K) σ u ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [hmemW] at hu ⊢
    have he : ((unitsArithmeticAction K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        arithmeticActionImpl K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact arithmeticActionMembership_5 α σ _ _ hu
  have hSSupIdentity : ∀ u, (unitsArithmeticAction K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [powEqArithmeticAction, ← arithmeticActionIdentity_30, pow_orderOf_eq_one, arithmeticActionEqEval]
  have hCoeffEqBy_4 := adicCompletionIdentity (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1), unitsArithmeticAction K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (unitsArithmeticAction K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : arithmeticActionImpl K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, hLe_49⟩ := hCoeffEqBy_4.1 u ((hmemW u).mp hu) hact
    refine ⟨w, (hmemW w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [powEqArithmeticAction]
    rw [rangeIdentity_213 K M _ σ hσ]
    exact hLe_49
  have h1Impl : ∀ u ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (unitsArithmeticAction K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1), u * unitsArithmeticAction K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : idealEqLog K M (v.adicCompletion K) u = 1 := by
      rw [← rangeIdentity_213 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [powEqArithmeticAction] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := hCoeffEqBy_4.2 u ((hmemW u).mp hu) hn1
    exact ⟨w, (hmemW w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := subgroupInProof_77 (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, hPolynomialGtAlgebraMap, hSubmoduleEqValuationSubring⟩ := hb
  have hι : ∀ y : Mˣ, unitsArithmeticAction K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show arithmeticActionImpl K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      arithmeticActionIdentity_27]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ subgroupAdicCompletion K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := adicCompletionIdentity_2 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨hFiniteDimensionalIdentity, hPolynomialMonicIntegral⟩ := mulIdentityEqOne _ _ etaleCoordinatesAeval (orderOf σ) h0 h1Impl
  obtain ⟨hQ1Impl, hQ2Impl⟩ := quotientGroupEqOrderOf σ hσ v.asIdeal v.isMaximal _ (hψ σ) hPolynomialGtAlgebraMap hSubmoduleEqValuationSubring
  obtain ⟨coefficientNormInProof, hT2Impl⟩ := quotientGroupIdentity _ _ etaleCoordinatesAeval _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := mulIdentityIdentity_8 _ _ etaleCoordinatesAeval (orderOf σ) hSSupIdentity hFiniteDimensionalIdentity (coefficientNormInProof hQ1Impl)
  exact ⟨hfin, by rw [heq, hPolynomialMonicIntegral, ← hT2Impl, hQ2Impl, one_mul]⟩

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
