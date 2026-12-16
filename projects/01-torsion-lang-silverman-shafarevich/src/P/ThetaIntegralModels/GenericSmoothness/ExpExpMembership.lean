module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial
public import P.ThetaIntegralModels.GenericSmoothness.ExpIdealCondition
public import P.ThetaIntegralModels.GenericSmoothness.ANeMvPolynomial
public import P.ThetaIntegralModels.GenericSmoothness.IsIntegrallyClosed

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev subalgebraOpens_46 (M : ℕ) (f : Frame g M) : subalgebraSubalgebraOpens g M :=
  ⟨subalgebraOpens_3 M f, subalgebraOpensMembership M f⟩

abbrev expExpMembership (M : ℕ) (a : CharZeroDerivationRankGermData g M) : subalgebraSubalgebraOpens g M :=
  ⟨expInProof_5 M a, expMembership_3 M a⟩

private def mvPolynomialFractionRing (g M : ℕ) : subalgebraSubalgebraOpens g M →ₐ[ℚ] FractionRingSubalgebraOpensCarrier g :=
  (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (subalgebraSubalgebraOpens g M).val

private theorem algebraMapIdentity_629 (r : subalgebraSubalgebraOpens g M) :
    mvPolynomialFractionRing g M r = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) r.1 := rfl

private theorem injectiveInProof_49 (g M : ℕ) : Function.Injective (mvPolynomialFractionRing g M) :=
  (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp Subtype.val_injective

private theorem subalgebraMembership_29 (r : subalgebraSubalgebraOpens g M) : mvPolynomialFractionRing g M r ∈ subalgebraInProof_38 g M :=
  ⟨r.1, r.2, rfl⟩

private theorem toRingHomEtale {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem adjoinEqTop_41 (hfin : SubalgebraOpensSubmoduleCondition g M) :
    ∃ s : Set (subalgebraSubalgebraOpens g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (subalgebraOpens g)) ∪ Set.range (expExpMembership M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (subalgebraOpens g)) ∪
      Set.range (expExpMembership M))).map (subalgebraSubalgebraOpens g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M)))
        (s : Set (subalgebraOpens g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M)))
        (s : Set (subalgebraOpens g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (subalgebraOpens g)) ∪
          Set.range (expExpMembership M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ subalgebraSubalgebraOpens g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨expExpMembership M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem valueEqZero_1059 : mvPolynomialFractionRing g M 0 = 0 := map_zero (mvPolynomialFractionRing g M)

private theorem addIdentity_749 (a b : subalgebraSubalgebraOpens g M) : mvPolynomialFractionRing g M (a + b) = mvPolynomialFractionRing g M a + mvPolynomialFractionRing g M b :=
  map_add (mvPolynomialFractionRing g M) a b

private theorem mulIdentity_230 (a b : subalgebraSubalgebraOpens g M) : mvPolynomialFractionRing g M (a * b) = mvPolynomialFractionRing g M a * mvPolynomialFractionRing g M b :=
  map_mul (mvPolynomialFractionRing g M) a b

private theorem powIdentity_1195 (a : subalgebraSubalgebraOpens g M) (k : ℕ) : mvPolynomialFractionRing g M (a ^ k) = mvPolynomialFractionRing g M a ^ k :=
  map_pow (mvPolynomialFractionRing g M) a k

private theorem etaleInProof_5 {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem aevalAlgebraMap_5 {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact toRingHomEtale h e.toRingEquiv

private theorem adjoinMembership_29 {s : Set (subalgebraSubalgebraOpens g M)} (hAdjoinEqTop_6 : Algebra.adjoin ℚ s = ⊤)
    (t' : FractionRingSubalgebraOpensCarrier g) (c : subalgebraSubalgebraOpens g M) :
    mvPolynomialFractionRing g M c ∈ Algebra.adjoin ℚ (insert t' (mvPolynomialFractionRing g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, hAdjoinEqTop_6]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem matrixInProof_720 (f : Frame g M) :
    (Matrix.of fun a j ↦ derivationInProof_16 (g := g) a (mvPolynomialFractionRing g M (expExpMembership M (f j)))).det =
      mvPolynomialFractionRing g M (subalgebraOpens_46 M f) :=
  matrixEqAlgebraMap fun j ↦ expInProof_5 M (f j)

private theorem matrixMemAdjoin_2 {s : Set (subalgebraSubalgebraOpens g M)} (hAdjoinEqTop_6 : Algebra.adjoin ℚ s = ⊤)
    (t' : FractionRingSubalgebraOpensCarrier g) (f : Frame g M) (y : subalgebraSubalgebraOpens g M) (i : arithmeticAbelianHeights_4 g) :
    ((Matrix.of fun a j ↦ derivationInProof_16 (g := g) a (mvPolynomialFractionRing g M (expExpMembership M (f j)))).updateCol i
      fun a ↦ derivationInProof_16 a (mvPolynomialFractionRing g M y)).det ∈ Algebra.adjoin ℚ (insert t' (mvPolynomialFractionRing g M '' s)) := by
  have hmat : (Matrix.of fun a j ↦ derivationInProof_16 (g := g) a
      (mvPolynomialFractionRing g M (expExpMembership M (f j)))).updateCol i (fun a ↦ derivationInProof_16 a (mvPolynomialFractionRing g M y)) =
      Matrix.of fun a j ↦ derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
        (Function.update (fun s ↦ expInProof_5 M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [hmat, matrixEqAlgebraMap]
  exact adjoinMembership_29 hAdjoinEqTop_6 t' ⟨_, subalgebraOpensMembership_3 y.2 f i⟩

private theorem aNeAeval (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M)
    (f : Frame g M) (h0 : subalgebraOpens_3 M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (subalgebraSubalgebraOpens g M)
      (Localization.Away (algebraMap ℚ (subalgebraSubalgebraOpens g M) a * subalgebraOpens_46 M f)) (expExpMembership M (f i))) :
        MvPolynomial (arithmeticAbelianHeights_4 g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have hNeInProof : mvPolynomialFractionRing g M (subalgebraOpens_46 M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))).mpr h0
  obtain ⟨s, hsfin, hAdjoinEqTop_6⟩ := adjoinEqTop_41 hfin
  exact AwayLocalizationTheory.aNeMvPolynomial (A := ℚ) (K := ℚ) (H := FractionRingSubalgebraOpensCarrier g) (mvPolynomialFractionRing g M)
    (injectiveInProof_49 g M) s hsfin hAdjoinEqTop_6 (subalgebraOpens_46 M f) (mvPolynomialFractionRing g M (subalgebraOpens_46 M f))⁻¹
    (mul_inv_cancel₀ hNeInProof) (fun i ↦ expExpMembership M (f i)) (fun i ↦ derivationInProof_16 i)
    (mvPolynomialFractionRing g M (subalgebraOpens_46 M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [matrixInProof_720]; exact inv_mul_cancel₀ hNeInProof) (fun y _ i ↦ matrixMemAdjoin_2 hAdjoinEqTop_6 _ f y i) htrImpl

theorem aevalGtAlgebraMap_3 (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (subalgebraSubalgebraOpens g M) (Localization.Away (subalgebraOpens_46 M f)) (expExpMembership M (f i))) :
      MvPolynomial (arithmeticAbelianHeights_4 g) ℚ →ₐ[ℚ] Localization.Away (subalgebraOpens_46 M f)).toRingHom.Etale := by
  by_cases h0 : subalgebraOpens_3 M f = 0
  · have ht : subalgebraOpens_46 M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (subalgebraOpens_46 M f))
      (subalgebraOpens_46 M f)
    have h1 : algebraMap (subalgebraSubalgebraOpens g M) (Localization.Away (subalgebraOpens_46 M f)) (subalgebraOpens_46 M f) = 0 :=
      (congrArg (algebraMap (subalgebraSubalgebraOpens g M) (Localization.Away (subalgebraOpens_46 M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact etaleInProof_5 _
  obtain ⟨a, ha, het⟩ := aNeAeval hfin htrImpl f h0
  exact aevalAlgebraMap_5 ((IsUnit.mk0 a ha).map _) _ het

private theorem algebraMapIdentity_410 {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have hInjectiveEqBy_52 : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) hInjectiveEqBy_52
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap hInjectiveEqBy_52 z
  have hOneLeLog : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← hOneLeLog] at hxA
  have hIsIntegralEqIsIntegralAlgHomIff : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp hIsIntegralEqIsIntegralAlgHomIff
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have hLogBound_51 : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← hOneLeLog, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp hLogBound_51
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem isIntegrallyClosedLocalization_2 (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M)
    (f : Frame g M) (h0 : subalgebraOpens_3 M f ≠ 0) : IsIntegrallyClosed (Localization.Away (subalgebraOpens_46 M f)) := by
  have ht0Impl : subalgebraOpens_46 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (subalgebraOpens_46 M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht0Impl)
  let : Algebra (MvPolynomial (arithmeticAbelianHeights_4 g) ℚ) (Localization.Away (subalgebraOpens_46 M f)) :=
    (aeval (fun i ↦ algebraMap (subalgebraSubalgebraOpens g M) (Localization.Away (subalgebraOpens_46 M f))
      (expExpMembership M (f i))) : MvPolynomial (arithmeticAbelianHeights_4 g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (arithmeticAbelianHeights_4 g) ℚ) (Localization.Away (subalgebraOpens_46 M f)) :=
    aevalGtAlgebraMap_3 hfin htrImpl f
  exact Arithmetic.MatrixConditionSubmonoidSingleData.isIntegrallyClosedInProof_2 (P := MvPolynomial (arithmeticAbelianHeights_4 g) ℚ)

private theorem yEqFinsupp {x : FractionRingSubalgebraOpensCarrier g} (hx : x ∈ subfieldInProof_29 g M) :
    ∃ p q : subalgebraSubalgebraOpens g M, x = mvPolynomialFractionRing g M p / mvPolynomialFractionRing g M q := by
  rw [subfieldInProof_29, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem isIntegralInProof_154 {x : FractionRingSubalgebraOpensCarrier g} (hxi : IsIntegral (subalgebraInProof_38 g M) x) :
    IsIntegral (subalgebraSubalgebraOpens g M) x := by
  let e : subalgebraSubalgebraOpens g M ≃ₐ[ℚ] subalgebraInProof_38 g M := Subalgebra.equivMapOfInjective (subalgebraSubalgebraOpens g M)
    (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)) (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
  have hcomp : (algebraMap (subalgebraSubalgebraOpens g M) (FractionRingSubalgebraOpensCarrier g)).comp e.symm.toRingHom =
      (RingHom.id (FractionRingSubalgebraOpensCarrier g)).comp (algebraMap (subalgebraInProof_38 g M) (FractionRingSubalgebraOpensCarrier g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem subalgebraOpensMembership_8 (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M)
    (f : Frame g M) {x : FractionRingSubalgebraOpensCarrier g} (hx : x ∈ subfieldInProof_29 g M) (hxi : IsIntegral (subalgebraInProof_38 g M) x) :
    ∃ k : ℕ, x * mvPolynomialFractionRing g M (subalgebraOpens_46 M f) ^ k ∈ subalgebraInProof_38 g M := by
  by_cases h0 : subalgebraOpens_3 M f = 0
  · refine ⟨1, ?_⟩
    have h1 : mvPolynomialFractionRing g M (subalgebraOpens_46 M f) = 0 := by
      rw [algebraMapIdentity_629]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have ht0Impl : subalgebraOpens_46 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := isIntegrallyClosedLocalization_2 hfin htrImpl f h0
  obtain ⟨p, q, rfl⟩ := yEqFinsupp hx
  obtain ⟨k, c, hc⟩ := algebraMapIdentity_410 (K := FractionRingSubalgebraOpensCarrier g) (injectiveInProof_49 g M) ht0Impl
    (isIntegralInProof_154 hxi)
  refine ⟨k, ?_⟩
  have hc' : mvPolynomialFractionRing g M c = mvPolynomialFractionRing g M p / mvPolynomialFractionRing g M q * mvPolynomialFractionRing g M (subalgebraOpens_46 M f) ^ k := hc
  rw [← hc']
  exact subalgebraMembership_29 c

theorem algebraMapMembership_14 (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M)
    (hradImpl : ExpIdealCondition g M) {n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) {x : FractionRingSubalgebraOpensCarrier g} (hx : x ∈ subfieldInProof_29 g M)
    (hxi : IsIntegral (subalgebraInProof_38 g M) x) :
    ∃ m : ℕ, x * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n) ^ m ∈ subalgebraInProof_38 g M := by
  classical
  let J : Ideal (subalgebraSubalgebraOpens g M) :=
    { carrier := {r | x * mvPolynomialFractionRing g M r ∈ subalgebraInProof_38 g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * mvPolynomialFractionRing g M (a + b) ∈ subalgebraInProof_38 g M
        rw [addIdentity_749, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * mvPolynomialFractionRing g M 0 ∈ subalgebraInProof_38 g M
        rw [valueEqZero_1059, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * mvPolynomialFractionRing g M (c * r) ∈ subalgebraInProof_38 g M
        rw [mulIdentity_230, mul_left_comm]
        exact mul_mem (subalgebraMembership_29 c) hr }
  have hW : ∀ f, subalgebraOpens_46 M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := subalgebraOpensMembership_8 hfin htrImpl f hx hxi
    refine ⟨k, ?_⟩
    change x * mvPolynomialFractionRing g M (subalgebraOpens_46 M f ^ k) ∈ subalgebraInProof_38 g M
    rwa [powIdentity_1195]
  have hspanImpl : Ideal.span (Set.range fun f : Frame g M => subalgebraOpens_46 M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, ArithmeticAbelianHeightsCondition_9 σ → expInProof_16 M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono hspanImpl (hradImpl.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨subalgebraOpens_6 M n, subalgebraOpensMembership_4 M n⟩ : subalgebraSubalgebraOpens g M) =
      ∑ σ, (n σ : subalgebraSubalgebraOpens g M) * expInProof_16 M σ := by
    apply Subtype.ext
    simp [subalgebraOpens_6]
  have hch : (⟨subalgebraOpens_6 M n, subalgebraOpensMembership_4 M n⟩ : subalgebraSubalgebraOpens g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * mvPolynomialFractionRing g M (⟨subalgebraOpens_6 M n, subalgebraOpensMembership_4 M n⟩ ^ m) ∈ subalgebraInProof_38 g M := hm
  rwa [powIdentity_1195] at h

end Arithmetic.AbelianHeights
