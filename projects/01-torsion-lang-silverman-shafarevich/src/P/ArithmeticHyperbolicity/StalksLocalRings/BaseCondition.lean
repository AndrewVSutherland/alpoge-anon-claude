import P.ArithmeticHyperbolicity.StalksLocalRings.NotPosMaximalIdeal
import P.ArithmeticHyperbolicity.StalksLocalRings.MulIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.LocalizationEqChart
import P.ArithmeticHyperbolicity.StalksLocalRings.IdealSheafData
import P.ArithmeticHyperbolicity.StalksLocalRings.ResolutionDenseSmoothLocusOf

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting MvPolynomial

namespace Arithmetic.Hyperbolic.Log

namespace StalkMapStalkTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem localRingIffAsIdeal (Y : Model k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chartImpl b))
    (w : K) : w ∈ Y.localRingImpl b q ↔ ∃ t, localizationAtPrime (Y.chartImpl b) q t = w := by
  constructor
  · rintro ⟨s, hs, hMulMemAdjoin⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, hMulMemAdjoin⟩ : Y.chartImpl b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [localizationAtPrime, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (localizationAtPrime (Y.chartImpl b) q) hst
    rw [map_mul, algebraMapEqA_2, algebraMapEqA_2] at h
    rw [mul_comm, h]
    exact a.2

theorem existsSequenceOfBlowupsTop [CharZero k] (hclosedInProof_4 : ResolutionRuleIsStrongResolution) {Y₀ : Model k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : SpecCommRingCatCondition Y₀ f) :
    ∃ t : FunctorialResolution.SequenceOfBlowups X, Nonempty t.top ∧ Smooth (t.lastMap ≫ f) := by
  obtain ⟨R, hR⟩ := hclosedInProof_4
  obtain ⟨h₁, h₂, h₃, h₄⟩ := CompactSpaceResolutionTheory.locallyOfFiniteTypeQuasiCompact hY
  obtain ⟨hsmImpl, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).lastMap ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, hsmImpl⟩

theorem smoothRatFunc {Y : Model k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
    (hι : IsOpenImmersionSpecCondition Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.chartImpl b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem quasiCompactInProof_6 {Y : Model k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X} (hι : IsOpenImmersionSpecCondition Y F η ι) : QuasiCompact F :=
  (CompactSpaceResolutionTheory.locallyOfFiniteTypeQuasiCompact ⟨ι, η, hι⟩).2.1

theorem asIdealNeBot {Y₀ : Model k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {specCommRingCat_9 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.chartImpl b)) ⟶ X₀}
    (hc₀ : IsOpenImmersionSpecCondition Y₀ f₀ specCommRingCat_9 ι₀) (hg₀ : BaseCondition_2 specCommRingCat_9) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.chartImpl c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, presheafStalk_2 specCommRingCat_9 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalkIdeal J₀ x = Ideal.span (Set.range e))
    (hNeInProof : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : BaseCondition_2 η₁) (hπ : η₁ ≫ π = specCommRingCat_9) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (specCommRingCat K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := hNeInProof
  have h0 : stalkIdeal (J₀.comap π) x₁ = ⊥ := by rw [hbot, stalkIdeal_bot]
  rw [stalkIdeal_comap, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := presheafStalkIdentity π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem localRingEqKaehlerDifferential_2 [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : BaseCondition_2 η) {Y : Model k K} {n s d : ℕ} (hK : HasTrdeg k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.chartImpl b)] (q : PrimeSpectrum (Y.chartImpl b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, localizationAtPrime (Y.chartImpl b) q (e r) = presheafStalk_2 η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (idealSpan_49 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : FunctorialResolution.IsRegularParameterSystem _ m z) (S : Finset (Fin m))
    (hradImpl : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (hvImpl : v ∈ Y.localRingImpl b q) (hv' : v⁻¹ ∈ Y.localRingImpl b q) (hv0Impl : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = presheafStalk_2 η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRingImpl b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRingImpl b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRingImpl b q →
          w / z i ∈ Y.localRingImpl b q) ∧
      (∀ w ∈ Y.localRingImpl b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRingImpl b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.localRingImpl b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.localRingImpl b q := by
  classical
  have hφ : Function.Injective (presheafStalk_2 η hη y) := injectivePresheafStalk η hη y
  set φ := presheafStalk_2 η hη y with hDerivativeIdentity_4
  have hO : ∀ w, w ∈ Y.localRingImpl b q ↔ ∃ r, φ r = w := by
    intro w
    rw [localRingIffAsIdeal]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [isLocalRingEqN Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := primeInProof_23 hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    notPosMaximalIdeal hz hij
  obtain ⟨u, a, isPrimeMemOrMem⟩ := prodIdentity_77 z hp S h0 hradImpl
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := mulIdentity_537 ε hh idealSpan_49
  have hz0Impl : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz0Impl i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have hPresheafIdentity : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, isPrimeMemOrMem, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp hvImpl
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, hz0Impl i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (hz0Impl i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (hz0Impl i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have hspanImpl : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := localizationEqChart Y b q hq (e ∘ z) hspanImpl (e r)
    refine ⟨fun i => localizationAtPrime _ q (c i), fun i => (localRingIffAsIdeal Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, hPresheafIdentity]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ hv0Impl)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, hPresheafIdentity, map_units_inv]
    field_simp [hU (u' * u), hP0, hv0Impl]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hv0Impl)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := idealSpan_49 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, isPrimeMemOrMem, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem localRingEqKaehlerDifferential [CharZero k] {Y₀ : Model k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {specCommRingCat_9 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.chartImpl b)) ⟶ X₀} (hc₀ : IsOpenImmersionSpecCondition Y₀ f₀ specCommRingCat_9 ι₀)
    (hg₀ : BaseCondition_2 specCommRingCat_9) {n s d : ℕ} (hK : HasTrdeg k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.chartImpl c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, presheafStalk_2 specCommRingCat_9 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalkIdeal J₀ x = Ideal.span (Set.range e))
    {Y : Model k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
    (hc : IsOpenImmersionSpecCondition Y F η ι) (hg : BaseCondition_2 η) (π : X ⟶ X₀) (hπ : η ≫ π = specCommRingCat_9)
    (hcart : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J₀.comap π)) (hsnc : FunctorialResolution.IsStrictNormalCrossingsDivisor (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.chartImpl b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.chartImpl b₀ ≤ Y.chartImpl b) (q : PrimeSpectrum (Y.chartImpl b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRingImpl b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRingImpl b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRingImpl b q →
          w / z i ∈ Y.localRingImpl b q) ∧
      (∀ w ∈ Y.localRingImpl b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRingImpl b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRingImpl b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRingImpl b q := by
  have : IsIntegral X := isIntegralInProof_88 hc
  obtain ⟨e, he⟩ := chartEqPresheafStalk hc hg b q _ rfl
  have hCircleMapDistinct : ∀ r, presheafStalk_2 η hg ((ι b).base q) r ∈ Y.localRingImpl b q := fun r =>
    (localRingIffAsIdeal Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, distInProof_12⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨realInProof_104, hbEq_2⟩ := chartEqPresheafStalk hc₀ hg₀ c q₀ _ hq₀
  have hE : stalkIdeal (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [stalkIdeal_comap, distInProof_12, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, hJU⟩ := hcart ((ι b).base q)
  have idealSpan_49 : stalkIdeal (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [stalkIdealEqIdeal _ U hU, hJU, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have listHeightLog : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, subringInProof_8, S, hrsp, hDU⟩ := hsnc ((ι b).base q)
  have hradImpl : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (subringInProof_8 i)} := by
    rw [← idealSpan_49, ← stalkIdealIdentity, stalkIdealEqIdeal _ U' hU', hDU, Ideal.map_span,
      Set.image_singleton, map_prod]
  have hchart : ∀ w ∈ Y.chartImpl b, w ∈ Y.localRingImpl b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have hvImpl : Y₀.x c / Y₀.x b₀ ∈ Y.localRingImpl b q :=
    hchart _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.localRingImpl b q := by
    rw [inv_div]
    set a : Y₀.chartImpl c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := hbEq_2 (realInProof_104.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = presheafStalk_2 specCommRingCat_9 hg₀ _ (realInProof_104.symm (algebraMap _ _ a)) :=
      (algebraMapEqA_2 _ q₀ a).symm.trans h1
    have h2 := presheafStalkIdentity π hg₀ hg hπ ((ι b).base q) (realInProof_104.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.localRingImpl b q
    rw [h3, ← h2]
    exact hCircleMapDistinct _
  have hv0Impl : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨hKMembership_4, a, l, h1, h2, h3, h4, h5⟩ := localRingEqKaehlerDifferential_2 hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ listHeightLog (hE.symm.trans idealSpan_49) hreg _ hrsp S
    hradImpl _ hvImpl hv' hv0Impl (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [presheafStalkIdentity π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨hKMembership_4, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end StalkMapStalkTheory

open StalkMapStalkTheory in
theorem baseCondition_2 : ArithmeticHyperbolicCondition_50 := by
  intro hclosedInProof_4 stalkInProof_2 stalkInProof_3 comonInProof_2 k K _ _ _ _ Y₀ n s d g hK hg hNeInProof
  obtain ⟨X₀, f₀, ι₀, specCommRingCat_9, hc₀⟩ := stalkInProof_3 k K Y₀
  have hMulNeZeroDistinct_2 : IsOpenImmersionSpecCondition Y₀ f₀ specCommRingCat_9 ι₀ := hc₀
  have hg₀ := baseCondition_5 hMulNeZeroDistinct_2
  obtain ⟨J₀, hJ₀⟩ := presheafEqIdeal hMulNeZeroDistinct_2 hg₀ g hg
  obtain ⟨t₀, ht₀, hSmallIdentity_5⟩ := existsSequenceOfBlowupsTop hclosedInProof_4 ⟨ι₀, specCommRingCat_9, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := comonInProof_2 k K Y₀ X₀ f₀ specCommRingCat_9 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := baseCondition_5 hc₁
  have := isIntegralInProof_88 hc₁
  have := hSmallIdentity_5
  have : QuasiCompact (t₀.lastMap ≫ f₀) := quasiCompactInProof_6 hc₁
  have hJ₁ : J₀.comap t₀.lastMap ≠ ⊥ := asIdealNeBot hMulNeZeroDistinct_2 hg₀ hJ₀ hNeInProof t₀.lastMap hg₁ hη₁
  obtain ⟨t₁, ht₁, hAway, hcart, hsnc⟩ := stalkInProof_2 k t₀.top (t₀.lastMap ≫ f₀) (J₀.comap t₀.lastMap) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := comonInProof_2 k K Y₁ t₀.top (t₀.lastMap ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := baseCondition_5 hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at hcart
  rw [reducedInverseImageEqComap, ← Scheme.IdealSheafData.comap_comp] at hsnc
  refine ⟨Y, fun b => ?_⟩
  have hsbImpl : Algebra.Smooth k (Y.chartImpl b) := smoothRatFunc hc₂ hAway b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨hsbImpl, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact localRingEqKaehlerDifferential hMulNeZeroDistinct_2 hg₀ hK hJ₀ hc₂ hg₂ (t₁.lastMap ≫ t₀.lastMap)
    (by rw [← Category.assoc, hη₂, hη₁]) hcart hsnc b b₀ (hb₀.trans hb₁) q hq

end Arithmetic.Hyperbolic.Log
