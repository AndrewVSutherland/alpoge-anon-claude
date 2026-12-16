module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HcHomogeneous
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SpecialisesHomogeneous
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PointGeneratesCondition

theorem trdegBound_9 {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set elimAddCases := IntermediateField.adjoin E (Set.range x)
  let x' : n → elimAddCases := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : elimAddCases, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have hmapImpl : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val elimAddCases) = elimAddCases := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val elimAddCases) := by
      rw [hmapImpl]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) elimAddCases := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, htsImpl, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => htsImpl a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val elimAddCases) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set intermediateFieldAdjoin_64 := IntermediateField.adjoin E (Set.range ξ)
  let finiteIndexInProof : n → intermediateFieldAdjoin_64 := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hTailEqBy : AlgebraicIndependent E (finiteIndexInProof ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := CharZeroMvPolynomialCondition.aevalIdentity_21 intermediateFieldAdjoin_64.val (finiteIndexInProof ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact hTailEqBy.cardinalMk_le_trdeg

theorem algebraicClosureEqIdeal {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (algebraicClosureInProof_4 : Derivation E K K)
    (idealInProof_7 : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (algebraicClosureInProof_4 a)) ∧ ∀ c, D (j c) = j (idealInProof_7 c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (C := M) (K := M)
    (algebraicIndependentGt_2 i j hi hs.1 hs'.1) (Sum.elim (fun t => i (algebraicClosureInProof_4 t)) fun t => j (idealInProof_7 t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have hzeroImpl : D.compAlgebraMap K - (Algebra.linearMap K M).compDer algebraicClosureInProof_4 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (algebraicClosureInProof_4 t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) hzeroImpl
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have hzeroImpl : D.compAlgebraMap L - (Algebra.linearMap L M).compDer idealInProof_7 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (idealInProof_7 t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) hzeroImpl
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem valueEqZero_737 (δ : S.G.Point L) : S.homogeneousRestrictScalars 0 δ = 0 := by
  obtain ⟨o, ζ, hXInProof, hζ⟩ := LogForms.Point.existsPointSmul S.homogeneous δ
  funext a
  rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous a _ hζ hXInProof]
  simp [LogForms.value]

end PointGeneratesCondition

theorem hgenMvPolynomial : PointGeneratesCondition := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen hclImpl mvPolynomialInProof_1020 expInProof_154 D'
  classical
  obtain ⟨o, ξ, hξ, hP, hgen'⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K L
  let WP := CharZeroMvPolynomialCondition.mvPolynomialInProof_225 (E := S.E) S.ω o ξ
  have hHomogeneous_16 : ∀ D, S.homogeneousRestrictScalars D P = WP D := fun D => funext fun a =>
    S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) hP hξ
  have hWP : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, hgen' ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, sumApply, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range WP)
  choose DsImpl hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := K) hgen'
  obtain ⟨bas, -⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine PointGeneratesCondition_2.aLeB_18
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr hWP)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [hspImpl _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := PointGeneratesCondition.specialisesHomogeneous S P δ hclImpl i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, hHspecExistsEtaleChart_2, hQx, hHspecExistsEtaleChart, hxc, hspec⟩ := hPQ.exists_etaleChart S.homogeneous
  have hFtImpl : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := PointGeneratesCondition.trdegBound_9 ξ₁ x hspec
    rwa [UltrafilterTendstoTendstoCharZero.GeneratesInProof.intermediateFieldEqTop S hgen hHspecExistsEtaleChart_2 hHspecExistsEtaleChart.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let algebraMapIdentity_13 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range algebraMapIdentity_13) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨hLamEqLamSubmodule, fractionRingSubring, nonnegativeGt⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := F) hxF
  obtain ⟨existsBasis_3, hExistsBasisMatrixIdentity⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (C := F) (K := F) nonnegativeGt
  have hAddBound_16 : hLamEqLamSubmodule ≤ n := by
    have h1 := nonnegativeGt.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le hFtImpl
  obtain ⟨w, hw⟩ : ∃ w : Fin hLamEqLamSubmodule → Fin S.ω.g → M, w = fun u a => F.val (S.ω.value a b algebraMapIdentity_13 (existsBasis_3 u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.homogeneousRestrictScalars D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.homogeneousRestrictScalars D Q = fun a => S.ω.value a b (fun l => F.val (algebraMapIdentity_13 l)) D :=
      funext fun a => S.G.evalIdentity_11 S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact PointGeneratesCondition_2.valueMemSubmodule S.ω b algebraMapIdentity_13 nonnegativeGt (fun u => existsBasis_3 u) hExistsBasisMatrixIdentity F.val D
  have hAlgebraicClosureDerivation : ∀ (algebraicClosureInProof_4 : Derivation S.E K K) (idealInProof_7 : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (algebraicClosureInProof_4 a)) → (∀ c, D (j c) = j (idealInProof_7 c)) →
      S.homogeneousRestrictScalars D Q = fun a => i (S.homogeneousRestrictScalars algebraicClosureInProof_4 P a) + j (S.homogeneousRestrictScalars idealInProof_7 δ a) := by
    intro algebraicClosureInProof_4 idealInProof_7 D hDi hDj
    rw [← hQ]
    funext a
    simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_add]
    rw [S.G.algebraMapIdentity_11 S.homogeneous (i.restrictScalars S.k) a (algebraicClosureInProof_4.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => hDi t) P, S.G.algebraMapIdentity_11 S.homogeneous (j.restrictScalars S.k) a (idealInProof_7.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => hDj t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, hDi, hDj⟩ := PointGeneratesCondition.algebraicClosureEqIdeal i j hi (DsImpl s) 0
    have h1 := hAlgebraicClosureDerivation (DsImpl s) 0 D hDi hDj
    rw [PointGeneratesCondition.valueEqZero_737 S, hHomogeneous_16, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.homogeneousRestrictScalars D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    PointGeneratesCondition_2.linearIndependentInProof_5 (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [sumApply]
      split_ifs <;> simp
  obtain ⟨D, hDi, hDj⟩ := PointGeneratesCondition.algebraicClosureEqIdeal i j hi 0 D'
  have hxV := hV D
  rw [hAlgebraicClosureDerivation 0 D' D hDi hDj, PointGeneratesCondition.valueEqZero_737 S] at hxV
  generalize hvImpl : S.homogeneousRestrictScalars D' δ = v at hxV ⊢
  have hxVImpl : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := PointGeneratesCondition_2.aLeB_18 hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hxVImpl
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [sumApply, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [sumApply, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hSumIdentity_61 : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let addBound_13 := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (addBound_13 u : L)
  have hl : LinearIndependent S.E l := addBound_13.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => addBound_13.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have hValuationPolynomial : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (addBound_13.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have hcoefImpl : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [hValuationPolynomial a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [hValuationPolynomial (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have e3Impl := hSumIdentity_61 a
    rw [e1] at e3Impl
    simp only [e2] at e3Impl
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e3Impl
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← e3Impl]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := PointGeneratesCondition.valueEqZero_367 i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • DsImpl s, ?_⟩
    rw [hHomogeneous_16, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoefImpl a u]
    simp [Algebra.smul_def]
  have hLamNonneg_2 : ∀ u, ∑ a, mvPolynomialInProof_1020 a * d a u = 0 := fun u => expInProof_154 (fun a => d a u) (hN u)
  calc ∑ a, mvPolynomialInProof_1020 a • v a = ∑ a, mvPolynomialInProof_1020 a • ∑ u, d a u • l u := by simp only [← hValuationPolynomial]
    _ = ∑ u, (∑ a, mvPolynomialInProof_1020 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hLamNonneg_2]

end Corollaries.LogCotangent
