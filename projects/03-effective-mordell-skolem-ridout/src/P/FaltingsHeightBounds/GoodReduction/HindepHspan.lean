module
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMapCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2

open NumberField IsDedekindDomain

theorem hindepHspan_2 (hF : PerfectFieldIsLocalRingCondition) (hA : NumberFieldHeightOneSpectrum_57) (hV : IsDedekindDomainSubalgebraCondition)
    (hW : NumberFieldHeightOneSpectrum_56) (hI : IsCompositumAlgebraMapCondition_4) : NumberFieldSubalgebraCondition_2 := by
  intro L K _ _ _ _ g w O T hO L' K' _ _ _ _ _ _ w' hc hw
  obtain ⟨⟨hvalImpl, cotInProof, flatAlgebraMap⟩, isAbovePlace_4, hmem, hindep, hspanImpl⟩ := hO
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) with hAEqAdd
  obtain ⟨hAtPrime_6, hAtPrime_3, hADistinct_2⟩ := hA L K L' K' w w' O flatAlgebraMap cotInProof isAbovePlace_4 hc hw
  have hinj : Function.Injective (algebraMap (𝓞 L') K') := by
    rw [IsScalarTower.algebraMap_eq (𝓞 L') L' K']
    exact (algebraMap L' K').injective.comp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨P, hP, hPQ, hPinfEqMax⟩ :=
    hV hF (𝓞 L') K' A w'.asIdeal hinj w'.isMaximal w'.ne_bot
      (Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot) hAtPrime_6 hAtPrime_3 hADistinct_2
  have hunit : ∀ y : P.primeCompl, IsUnit (A.val y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    rw [show (y : A) = 0 from Subtype.ext h]
    exact P.zero_mem
  let ι : Localization.AtPrime P →ₐ[𝓞 L'] K' := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
  have hι : ∀ a : A, ι (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hunit a
  have hIdealEqAeval_2 : ∀ (a : A) (s : P.primeCompl), ι (IsLocalization.mk' _ a s) = (a : K') / (s : K') := by
    intro a s
    have hs : ((s : A) : K') ≠ 0 := (hunit s).ne_zero
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
    rw [map_mul, hι, hι] at h
    exact eq_div_of_mul_eq hs h
  have hInjectiveEqIsFractionRing : Function.Injective ι := by
    rw [injective_iff_map_eq_zero ι]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx ⊢
    rw [hIdealEqAeval_2, div_eq_zero_iff] at hx
    rcases hx with h | h
    · rw [show a = 0 from Subtype.ext h, IsLocalization.mk'_zero]
    · exact absurd h (hunit s).ne_zero
  have hRangeEqAlgHom : ∀ x ∈ A, x ∈ ι.range := fun x hx => (AlgHom.mem_range ι).mpr ⟨algebraMap A _ ⟨x, hx⟩, hι _⟩
  have hφA : ∀ x ∈ O, algebraMap K K' x ∈ A := fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have hclImpl : Subfield.closure (A : Set K') = ⊤ := by
    rw [eq_top_iff, ← hc.2.2, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') l
      rw [map_div₀]
      refine Subfield.div_mem _ (Subfield.subset_closure ?_) (Subfield.subset_closure ?_) <;>
        rw [← IsScalarTower.algebraMap_apply] <;> exact A.algebraMap_mem _
    · rcases hvalImpl k with hk | hk
      · exact Subfield.subset_closure (hφA k hk)
      · rw [← inv_inv k, map_inv₀]
        exact Subfield.inv_mem _ (Subfield.subset_closure (hφA _ hk))
  have hValuationIdentity : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, a / b = x := by
    intro x
    have hx : x ∈ Subfield.closure (A : Set K') := by rw [hclImpl]; exact Subfield.mem_top x
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have hscImpl : Subring.closure (A : Set K') = A.toSubring := Subring.closure_eq A.toSubring
    rw [hscImpl] at ha hb
    exact ⟨a, ha, b, hb, rfl⟩
  have hRangeEqBy_31 : ∀ x : K', x ∈ ι.range ∨ x⁻¹ ∈ ι.range := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := hValuationIdentity x
    obtain ⟨c, hc' | hc'⟩ :=
      ValuationRing.cond (algebraMap A (Localization.AtPrime P) ⟨a, ha⟩) (algebraMap A _ ⟨b, hb⟩)
    · right
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [inv_div, ← h, mul_div_cancel_left₀ _ ha0]⟩
    · left
      by_cases hb0Impl : b = 0
      · simp [hb0Impl]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [← h, mul_div_cancel_left₀ _ hb0Impl]⟩
  let submoduleAddSubmonoid : K' → Prop := fun f => ∃ c : Fin g → K', (∀ i, c i ∈ ι.range) ∧
    KaehlerDifferential.D L' K' f = ∑ i, c i • KaehlerDifferential.D L' K' (algebraMap K K' (T i))
  have hAddEqBy_15 : ∀ f h, submoduleAddSubmonoid f → submoduleAddSubmonoid h → submoduleAddSubmonoid (f + h) := by
    rintro f h ⟨c, hc1, hc2Impl⟩ ⟨d, hd1Impl, hd2Impl⟩
    refine ⟨c + d, fun i => add_mem (hc1 i) (hd1Impl i), ?_⟩
    simp only [map_add, hc2Impl, hd2Impl, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hVarArithmeticIdentity : ∀ f h, f ∈ ι.range → h ∈ ι.range → submoduleAddSubmonoid f → submoduleAddSubmonoid h → submoduleAddSubmonoid (f * h) := by
    rintro f h hf hh ⟨c, hc1, hc2Impl⟩ ⟨d, hd1Impl, hd2Impl⟩
    refine ⟨fun i => f * d i + h * c i,
      fun i => add_mem (mul_mem hf (hd1Impl i)) (mul_mem hh (hc1 i)), ?_⟩
    rw [Derivation.leibniz, hc2Impl, hd2Impl, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_smul, mul_smul]
  have hToSubringIdentity : ∀ s, s⁻¹ ∈ ι.range → submoduleAddSubmonoid s → submoduleAddSubmonoid s⁻¹ := by
    rintro s hs ⟨c, hc1, hc2Impl⟩
    refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => mul_mem (neg_mem (pow_mem hs 2)) (hc1 i), ?_⟩
    rw [Derivation.leibniz_inv, hc2Impl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul]
  have hIsAlgebraicEqBy_4 : ∀ r : 𝓞 L', submoduleAddSubmonoid (algebraMap (𝓞 L') K' r) := by
    intro r
    refine ⟨0, fun i => zero_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', Derivation.map_algebraMap]
    simp
  have hSO : ∀ o ∈ O, submoduleAddSubmonoid (algebraMap K K' o) := by
    intro o ho
    obtain ⟨a, ha1Impl, ha2Impl⟩ := hspanImpl o ho
    letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
    haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
    haveI : SMulCommClass L' K K' := ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
    refine ⟨fun i => algebraMap K K' (a i), fun i => hRangeEqAlgHom _ (hφA _ (ha1Impl i)), ?_⟩
    have h := congrArg (KaehlerDifferential.map L L' K K') ha2Impl
    rw [KaehlerDifferential.map_D, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  have hSA : ∀ x ∈ A, submoduleAddSubmonoid x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨o, ho, rfl⟩ := hx
      exact hSO o ho
    | algebraMap r => exact hIsAlgebraicEqBy_4 r
    | add x y _ _ hx hy => exact hAddEqBy_15 x y hx hy
    | mul x y hx' hy' hx hy => exact hVarArithmeticIdentity x y (hRangeEqAlgHom x hx') (hRangeEqAlgHom y hy') hx hy
  refine ⟨ι.range, ⟨⟨hRangeEqBy_31, ?_, ?_⟩, ?_, fun i => hRangeEqAlgHom _ (hφA _ (hmem i)), hI L K L' K' T hc hindep, ?_⟩,
    fun x hx => hRangeEqAlgHom _ (hφA x hx)⟩
  · haveI : Algebra.EssFiniteType A (Localization.AtPrime P) :=
      Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
    haveI : Algebra.EssFiniteType (𝓞 L') (Localization.AtPrime P) :=
      Algebra.EssFiniteType.comp (𝓞 L') A _
    exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjective ι hInjectiveEqIsFractionRing)).mp inferInstance
  · haveI : Algebra.FormallySmooth A (Localization.AtPrime P) :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    haveI : Algebra.FormallySmooth (𝓞 L') (Localization.AtPrime P) :=
      Algebra.FormallySmooth.comp (𝓞 L') A _
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofInjective ι hInjectiveEqIsFractionRing)
  · intro c
    let V : ValuationSubring L' :=
      { (ι.range.toSubring).comap (algebraMap L' K') with
        mem_or_inv_mem' := fun x => by
          rcases hRangeEqBy_31 (algebraMap L' K' x) with h | h
          · exact Or.inl h
          · exact Or.inr (show algebraMap L' K' x⁻¹ ∈ ι.range by rw [map_inv₀]; exact h) }
    refine hW L' w' V (fun r => ?_) (fun r hr x hx h1 => ?_) c
    · have h := ι.range.algebraMap_mem r
      rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'] at h
      exact h
    · have hx' : algebraMap L' K' x ∈ ι.range := hx
      obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hx'
      have asIdealInProof_4 : algebraMap (𝓞 L') A r ∈ P := by
        rw [← Ideal.mem_comap, hPQ]
        exact hr
      have h2 : algebraMap (𝓞 L') K' r * algebraMap L' K' x = 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', ← map_mul]
        exact (congrArg (algebraMap L' K') h1).trans (map_one _)
      have hunitr : IsUnit (algebraMap (𝓞 L') (Localization.AtPrime P) r) := by
        refine isUnit_iff_exists_inv.mpr ⟨y, hInjectiveEqIsFractionRing ?_⟩
        rw [map_mul, map_one, hy, AlgHom.commutes, h2]
      rw [IsScalarTower.algebraMap_apply (𝓞 L') A (Localization.AtPrime P)] at hunitr
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp hunitr asIdealInProof_4
  · intro f hf
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range ι).mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    dsimp only
    have hLeSupRightIdentity : ((s : A) : K')⁻¹ ∈ ι.range :=
      (AlgHom.mem_range ι).mpr ⟨IsLocalization.mk' _ (1 : A) s, by rw [hIdealEqAeval_2]; simp⟩
    rw [hIdealEqAeval_2, div_eq_mul_inv]
    exact hVarArithmeticIdentity _ _ (hRangeEqAlgHom _ a.2) hLeSupRightIdentity (hSA _ a.2) (hToSubringIdentity _ hLeSupRightIdentity (hSA _ s.1.2))

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2
