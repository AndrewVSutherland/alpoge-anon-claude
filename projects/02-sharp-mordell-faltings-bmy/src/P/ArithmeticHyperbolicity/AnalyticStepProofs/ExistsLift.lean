import P.ArithmeticHyperbolicity.PluriformHeightBounds.CountSize2
import P.ArithmeticHyperbolicity.PluriformHeightBounds.Arithmetic
import P.ArithmeticHyperbolicity.LogGeneralType.ComapSubmodule
import P.ArithmeticHyperbolicity.LogGeneralType.LeRfl
import P.ArithmeticHyperbolicity.StalksLocalRings.BaseCondition
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpecCommRingCat
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HaveIIsNoetherian
import P.BombieriLangHeights.GeneralTypeModels.HnormalLocalization
import P.BombieriLangHeights.GeneralTypeModels.IsFractionRingFiniteType
import P.BombieriLangHeights.GeneralTypeModels.IsRegularRingIsRegularRingIff
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth

noncomputable section

open AlgebraicGeometry Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic Arithmetic.Hyperbolic.Log.StalkMapStalkTheory IsLocalRing

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {b : Fin (X.M + 1)}

theorem projSpecLog : CharZeroModelCondition_12 := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, specCommRingCat_9, hc₀⟩ := projSpec L K Y
  obtain ⟨t₀, ht₀, hSmallIdentity_5⟩ := existsSequenceOfBlowupsTop Log.hstepMat ⟨ι₀, specCommRingCat_9, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := Log.leRfl_12 haveIIsNoetherian L K Y X₀ f₀ specCommRingCat_9 t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => smoothRatFunc hc₁ hSmallIdentity_5 b, hch₁⟩

theorem chartIffMaximalIdeal (q : PrimeSpectrum (X.chartImpl b)) (t : Localization.AtPrime q.asIdeal) :
    localizationAtPrime (X.chartImpl b) q t ∈ idealMvPolynomial_11 X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationAtPrime (X.chartImpl b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, algebraMapEqA_2, algebraMapEqA_2] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem injectiveChart_2 (q : PrimeSpectrum (X.chartImpl b)) : Function.Injective (localizationAtPrime (X.chartImpl b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationAtPrime (X.chartImpl b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, algebraMapEqA_2] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem localRingIffIdeal (q : PrimeSpectrum (X.chartImpl b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    isUnitGtElim (X.localRingImpl b q) (fun i => localizationAtPrime (X.chartImpl b) q (z i)) = idealMvPolynomial_11 X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, localizationAtPrime (X.chartImpl b) q t ∈ isUnitGtElim (X.localRingImpl b q) (fun i => localizationAtPrime (X.chartImpl b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (localRingIffAsIdeal X b q _).1 (hc i)
      exact ⟨c', injectiveChart_2 q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => localizationAtPrime _ q (c i), fun i => (localRingIffAsIdeal X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, chartIffMaximalIdeal]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ detLog q := hw ▸ sum_mem fun i _ => (detLog q).mul_mem (hc i) ((localRingIffAsIdeal X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (localRingIffAsIdeal X b q _).1 hR
      rw [chartIffMaximalIdeal, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (localRingIffAsIdeal X b q _).1 (localRingInclusion_2 q hw)
      rwa [key, h, ← chartIffMaximalIdeal]

theorem isNoetherianRingChart : DepthSizeDepthCondition := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := finiteTypeChart X b
  have : IsNoetherianRing (X.chartImpl b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, hspanImpl⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [isLocalRingEqN X hn b q hq] at hs
  refine ⟨_, (localRingIffIdeal q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← hspanImpl]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem generateInProof : GenerateImpl := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (localRingIffAsIdeal X b q _).1 (localRingInclusion_2 q (hz ▸ fractionalIdealMembership q z i))
  obtain rfl : (fun i => localizationAtPrime (X.chartImpl b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (localRingIffAsIdeal X b q _).1 hw
  obtain ⟨c, hc⟩ := localizationEqChart X b q hq z' ((localRingIffIdeal q z').1 hz) t
  exact ⟨_, fun i => (localRingIffAsIdeal X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem smoothEtaleChart_2 : SmoothEtaleChart := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (finiteTypeChart X b), evalDistinct_3 X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.chartImpl b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := FunctorialResolution.isRegularLocalRing_stalk_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.chartImpl b)))) (show Spec (CommRingCat.of (X.chartImpl b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.chartImpl b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.chartImpl b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.localRingImpl b ⟨m, hm.isPrime⟩ ⊆ detLog q := localRingInclusion hqm
    obtain ⟨z, hz⟩ := isNoetherianRingChart L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := generateInProof L K X n b _ z hm hz
    refine ⟨z, fun i => hle (localRingInclusion_2 _ (hz ▸ fractionalIdealMembership _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (aMemLocalRing _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (aMemLocalRing _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (detLog q).mul_mem (localRingMembership hs)
      ((detLog q).sub_mem (hle (hc i)) ((detLog q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (dNeZero hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem existsLift : SectionsConesFramesSeparatesData where
  baseFieldInProof_4 := projSpecLog
  smoothEtaleChart := smoothEtaleChart_2
  parameters := isNoetherianRingChart
  generate := generateInProof
  baseFieldInProof_5 := isFractionRingFiniteType
  baseFieldInProof_2 := hnormalLocalization isRegularRingIsRegularRingIff
  baseFieldInProof_10 := fun L K _ _ _ _ X Δ =>
    BombieriLang.intermediateFieldAdjoin_11 BombieriLang.algebraicClosureInProof_3 BombieriLang.derivationInProof_22 L K X Δ.countSize
  differentials := fun L K _ _ _ _ p => ⟨BombieriLang.ZeroLtIffInvLeOneTheory.exists_commuting_dual_derivations, fun _ hτ =>
    ⟨BombieriLang.XZeroSpanTprodEqTopTheory.submoduleEqTop_3 hτ, BombieriLang.XZeroSpanTprodEqTopTheory.existsSubmoduleMemSpanSingleton_3 hτ⟩,
      (BombieriLang.derivationInProof_22 L K p).2⟩

end Arithmetic.GeneralTypeModels
