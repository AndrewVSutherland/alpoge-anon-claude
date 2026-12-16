import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace wordsField_3

open Polynomial

theorem subfieldBound_3 {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ existsCharZeroIsAlgClosed_2 R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, logHeightLeFinrank⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact logHeightLeFinrank
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem qMemIdealDep {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ existsCharZeroIsAlgClosed_2 R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem valuationIffMaximalIdeal {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem valuationEqOne_11 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem asIdealIffValuation_2 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem orderIdentity_9 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end wordsField_3

open wordsField_3 in
theorem wordsField_3 : GenusConditionCondition_20 := by
  intro hB numInProof_5 derivationInProof_134 hSubMemIdeal hV hGLeMul errInProof_16 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, hJImpl, hfin, hunr⟩ := hW
  obtain ⟨edgeInProof_6, hoff, hordImpl⟩ := hfoc
  have hWordsIdentity := hB.words' F P.C
  have hgen : AlgebraMapRangeCondition F P.C.field P.C.genus := hWordsIdentity.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have hConstantCoeffEqZero : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at hordImpl; exact lt_irrefl _ hordImpl
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨htrImpl, -, hFieldGenus⟩ := numInProof_5 F P.C.field P.C.genus j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.dimensionInProof_9 (↥O) P.C.field φ hConstantCoeffEqZero
  have mulIdentity_8 := derivationInProof_134 F P.C.field P.C.genus w O j hO hgen ht V φ edgeInProof_6
  obtain ⟨hpr, hsmImpl⟩ := hB.dimensionInProof_10 (↥O) P.C.field φ G hConstantCoeffEqZero
  have hProperIdentity := hpr fun ψ h => (mulIdentity_8 ψ h).2
  have smoothModel := hsmImpl fun ψ h => (mulIdentity_8 ψ h).1
  obtain ⟨i, hpb, hgi⟩ := hGLeMul F P.C O φ G htrImpl
  obtain ⟨hField_10, -, evalEqNatDegree, s, hs⟩ :=
    hSubMemIdeal F P.C.field P.C.genus w O j hO hgen ht V φ ⟨edgeInProof_6, hoff, hordImpl⟩
  obtain ⟨hov, e, he⟩ := hB.dimensionInProof_2 F P.C
  have hWe : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have hscImpl : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => valuationEqOne_11 _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (existsCharZeroIsAlgClosed_2 O (φ : P.C.field) ⧸ J) := by
    have hdescInProof : Submodule.torsion O (existsCharZeroIsAlgClosed_2 O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hJImpl]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [hJImpl] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [hWe y Q hy] at h ⊢
      have h2 : ((a • b : existsCharZeroIsAlgClosed_2 O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (existsCharZeroIsAlgClosed_2 O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr hdescInProof
    have : Module.Free O (existsCharZeroIsAlgClosed_2 O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (existsCharZeroIsAlgClosed_2 O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : existsCharZeroIsAlgClosed_2 O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [orderIdentity_9 j hConstantCoeffEqZero]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, hZImpl⟩ := hGE O P.C.field φ G J s hConstantCoeffEqZero hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, smoothModel, hProperIdentity, hpb, hz, hzt, ?_⟩
  set K := P.C.field with hLogIdentity_4
  have hx : ∀ f, f ∈ (e P.x.valuationLtOne_4).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.valuationLtOne_4).1]; exact Iff.rfl)).symm
  have hAlgebraMapIffValuation_2 : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have hframesInProof := hB.haveIPrime F K P.C.genus j hgen ht
  have hXEqDivMulCancel : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.valuationLtOne_4 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact hframesInProof.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have hContDiffAtIdentity_3 : ∀ y : P.C.X, y ≠ P.x.valuationLtOne_4 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (hXEqDivMulCancel y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [hZImpl]
  have hgp := errInProof_16 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, hJpImpl, hyp⟩ | ⟨p, hspImpl, hyp⟩)
    · right
      obtain ⟨hEqInProof_52, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (existsCharZeroIsAlgClosed_2 O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := asIdealIffValuation_2 _ _
          (fun f hf => subfieldBound_3 _ (hAlgebraMapIffValuation_2 y') (hContDiffAtIdentity_3 y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ hJpImpl
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [hJImpl]
        rintro Q ⟨y', hy', hQ⟩
        rw [hWe y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.valuationLtOne_4 := fun h => P.off (h ▸ hy')
      have hφ' := hContDiffAtIdentity_3 y' hne'
      have hfd := (hB.dimensionInProof F K hov).1 φ htrImpl
      obtain ⟨-, hAddIdentity_17, hden, -, -⟩ := hB.closure F K φ htrImpl hfd
      have hIsDedekindDomainIdentity : IsDedekindDomain (existsCharZeroIsAlgClosed_2 F (φ : K)).toSubring := hAddIdentity_17
      have hIsFractionRingEqHB : IsFractionRing (existsCharZeroIsAlgClosed_2 F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have hCNotMemAdjoin : c ∈ existsCharZeroIsAlgClosed_2 F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, hCNotMemAdjoin⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have hOverEqInr := (hB.dimensionInProof_5 K (existsCharZeroIsAlgClosed_2 F (φ : K)).toSubring hIsDedekindDomainIdentity hIsFractionRingEqHB).2.2
      have hProjectiveVarietiesBound : ((existsCharZeroIsAlgClosed_2 F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => subfieldBound_3 _ (e y).2 hEqInProof_52 hf
      have hToSubringIdentity_4 : ((existsCharZeroIsAlgClosed_2 F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => subfieldBound_3 _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, ht1Impl, htf⟩ := (hOverEqInr (e y).1 hProjectiveVarietiesBound).1 f hf
        obtain ⟨a, ha0, hat⟩ := evalEqNatDegree t htA
        have hIdealEqHa : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [hscImpl, map_mul, hvc y _ hIdealEqHa, one_mul, ht1Impl] at h3
          exact lt_irrefl _ h3
        rw [hscImpl, map_mul, hvc y' _ hIdealEqHa, one_mul] at hnot
        have ht0Impl : t ≠ 0 := by rintro rfl; simp at ht1Impl
        have hMemOrInvMemIdentity_3 : t ∈ (e y').1 := hToSubringIdentity_4 htA
        have hCoeffEqAlgebraMap : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr hMemOrInvMemIdentity_3) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, hCoeffEqAlgebraMap, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact hToSubringIdentity_4 htf
      have hClosedDistinct : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have hWne : (e y).1 ≠ ⊤ := fun h => hClosedDistinct (top_le_iff.mp (h ▸ hle))
      have hcoImpl := ((hOverEqInr (e y).1 hProjectiveVarietiesBound).2 hWne).2
      have hMulIdentity_14 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact hClosedDistinct (hcoImpl.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext hMulIdentity_14)]
      exact hy'
    · left
      obtain ⟨hEqInProof_52, hpW⟩ := (hgp.2 p).mp hyp
      by_contra hNeInProof
      have hb : (φ : K)⁻¹ ∈ existsCharZeroIsAlgClosed_2 O (φ : K)⁻¹ := qMemIdealDep _
      have h1 := (hpW ⟨_, hb⟩).mp (hspImpl (hs0 ⟨_, hb⟩ rfl))
      rw [valuationIffMaximalIdeal _ (inv_ne_zero hConstantCoeffEqZero), inv_inv] at h1
      exact h1 (hContDiffAtIdentity_3 y hNeInProof)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.valuationLtOne_4).1 := by
        rw [hx, orderIdentity_9 j hConstantCoeffEqZero]; omega
      obtain ⟨p, hp⟩ := asIdealIffValuation_2 _ _ (fun f hf => subfieldBound_3 _ (hAlgebraMapIffValuation_2 _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases hb0Impl : (b : K) = 0
      · rw [hb0Impl, map_zero]; exact zero_lt_one
      rw [valuationIffMaximalIdeal _ hb0Impl, hx, orderIdentity_9 j hb0Impl, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hjb : j b ≠ 0 := (map_ne_zero j).mpr hb0Impl
        apply hjb
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have hNeInProof : y ≠ P.x.valuationLtOne_4 := fun h => P.off (h ▸ hy)
      have hEqInProof_52 := hContDiffAtIdentity_3 y hNeInProof
      obtain ⟨p, hp⟩ := asIdealIffValuation_2 _ _ (fun f hf => subfieldBound_3 _ (hAlgebraMapIffValuation_2 y) hEqInProof_52 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨hEqInProof_52, hp⟩⟩
      intro f hf
      rw [hp]
      exact (hJImpl f).mp hf _ ⟨y, hy, (he y).1⟩


end Arithmetic.SmoothCurve
