module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FiniteOfAlgebraicIndependentOreTheory
open Module MvPolynomial
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K] [IsScalarTower E C K]

theorem mvPolynomialIdentity_18 {R A M σ : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [Fintype σ] (D : Derivation R A M) (x : σ → A) (p : MvPolynomial σ R) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) • D (x l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, Finset.smul_sum, pderiv_X, Pi.single_apply,
      add_smul, Finset.sum_add_distrib, smul_smul, smul_eq_mul]
    simp [apply_ite, ite_smul, mul_comm, add_comm, add_smul, Finset.sum_add_distrib]

theorem valueEqZero_50 [CharZero E] (D : Derivation E C K) {x : C} (hx : IsAlgebraic E x) : D x = 0 := by
  have h0 : Polynomial.aeval x (minpoly E x) = 0 := minpoly.aeval E x
  have hD := D.map_aeval (minpoly E x) x
  rw [h0, map_zero] at hD
  have hNeInProof := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (smul_eq_zero.mp hD.symm).resolve_left hNeInProof

private def intermediateFieldInProof_31 (D : Derivation E C K) : IntermediateField E C where
  carrier := {a | D a = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := D.map_algebraMap
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

private theorem polynomialIdentity_186 {F : IntermediateField E C} (D : Derivation E C K) (hF : ∀ f ∈ F, D f = 0)
    (p : Polynomial F) (x : C) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) • D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_smul]
  | monomial n c =>
    have hc : D (algebraMap F C c) = 0 := hF _ c.2
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, hc, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul C,
      smul_smul, smul_smul, map_mul, map_natCast]

theorem valueEqZero_34 [CharZero E] (D : Derivation E C K) {S : Set C} (hS : ∀ s ∈ S, D s = 0) {x : C}
    (hx : IsAlgebraic (IntermediateField.adjoin E S) x) : D x = 0 := by
  set F := IntermediateField.adjoin E S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have hle : F ≤ intermediateFieldInProof_31 D := IntermediateField.adjoin_le_iff.mpr hS
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hD := polynomialIdentity_186 D (fun f hf => hle hf) (minpoly F x) x
  rw [h0, map_zero] at hD
  have hNeInProof := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (smul_eq_zero.mp hD.symm).resolve_left hNeInProof

open TrivSqZeroExt in
private theorem algebraMapIdentity_46 {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra F K] {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis F x) (v : ι → K) :
    ∃ D : Derivation ℚ K K, (∀ c : F, D (algebraMap F K c) = 0) ∧ ∀ i, D (x i) = v i := by
  classical
  let σ₀ : MvPolynomial ι F →ₐ[F] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have hcomp : (fstHom F K K).comp σ₀ = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by simp [σ₀]
  have hAlgebraMapIdentity_78 : ∀ p, (σ₀ p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← hcomp]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι F), IsUnit (σ₀ y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, hAlgebraMapIdentity_78, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ₁ : FractionRing (MvPolynomial ι F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι F)) (g := σ₀.toRingHom) hunit
  have hPowIdentity_12 : ∀ p, σ₁ (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) = σ₀ p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial ι F)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι F) ≃+* IntermediateField.adjoin F (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin F (Set.range x)
  let trivSqZeroExtToRingHom : L →+* TrivSqZeroExt K K := σ₁.comp e.symm.toRingHom
  have hfst : ∀ l : L, (trivSqZeroExtToRingHom l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ₁ = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι F))
        (RingHom.ext fun p => ?_)
      change (σ₁ (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hPowIdentity_12, hAlgebraMapIdentity_78, he]
    change (σ₁ (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hMatrixZModEqAdd : ∀ p,
      trivSqZeroExtToRingHom (e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p)) = σ₀ p := by
    intro p
    change σ₁ (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply, hPowIdentity_12]
  have hTrivSqZeroExt_2 : ∀ i,
      trivSqZeroExtToRingHom ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = inl (x i) + inr (v i) := by
    intro i
    have : (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : L) =
        e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)) := by
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_X]
    rw [this, hMatrixZModEqAdd]
    simp [σ₀]
  have hAlgebraMapEqInl : ∀ c : F, trivSqZeroExtToRingHom (algebraMap F L c) = inl (algebraMap F K c) := by
    intro c
    have : algebraMap F L c =
        e (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.C c)) := by
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_C]
      rfl
    rw [this, hMatrixZModEqAdd]
    simp only [σ₀, MvPolynomial.aeval_C]
    rfl
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := trivSqZeroExtToRingHom.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hkerImpl : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ hkerImpl
  have hσ : ∀ y, (σ y).fst = y := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hkerImpl y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun c => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · change (σ (algebraMap F K c)).snd = 0
    rw [IsScalarTower.algebraMap_apply F L K, σ.commutes]
    change (trivSqZeroExtToRingHom (algebraMap F L c)).snd = 0
    rw [hAlgebraMapEqInl, snd_inl]
  · change (σ (x i)).snd = v i
    have h : σ (x i) = trivSqZeroExtToRingHom ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :=
      σ.commutes ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [h, hTrivSqZeroExt_2]
    simp

private def derivationInProof_112 [CharZero K] (D : Derivation ℚ K K) (h : ∀ c : E, D (algebraMap E K c) = 0) : Derivation E C K where
  toFun c := D (algebraMap C K c)
  map_add' a b := by simp
  map_smul' e c := by
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Derivation.leibniz, h, smul_zero,
      add_zero, RingHom.id_apply, smul_eq_mul, mul_zero]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]

theorem existsDerivation_2 [CharZero E] {σ : Type} {y : σ → C} (hy : AlgebraicIndependent E y) (v : σ → K) :
    ∃ D : Derivation E C K, ∀ i, D (y i) = v i := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have hz : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  obtain ⟨T, hzT, hT⟩ := exists_isTranscendenceBasis_superset hz.to_subtype_range
  obtain ⟨D, hDE, hbalanced⟩ := algebraMapIdentity_46 hT
    fun t : T => if h : (t : K) ∈ Set.range (algebraMap C K ∘ y) then v h.choose else 0
  refine ⟨derivationInProof_112 D hDE, fun i => ?_⟩
  have hi : algebraMap C K (y i) ∈ Set.range (algebraMap C K ∘ y) := ⟨i, rfl⟩
  have h := hbalanced ⟨_, hzT hi⟩
  simp only [dif_pos hi] at h
  exact h.trans (congrArg v (hz.injective hi.choose_spec))

theorem isAlgebraicInProof_4 [CharZero E] {x : K} (h : ∀ D : Derivation E K K, D x = 0) :
    IsAlgebraic E x := by
  by_contra hx
  have hi : AlgebraicIndependent E (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨D, hD⟩ := existsDerivation_2 (C := K) hi fun _ => (1 : K)
  exact one_ne_zero ((hD ()).symm.trans (h D))

theorem algebraMapDistinct [CharZero E] (D' : Derivation E C K) :
    ∃ D : Derivation E K K, ∀ f, D (algebraMap C K f) = D' f := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E C
  have hz : AlgebraicIndependent E (algebraMap C K ∘ ((↑) : s → C)) :=
    hs.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  obtain ⟨D, hD⟩ := existsDerivation_2 (C := K) hz fun t => D' t
  refine ⟨D, fun f => sub_eq_zero.mp ?_⟩
  have hf := hs.isAlgebraic_field.isAlgebraic f
  have := valueEqZero_34 (D.compAlgebraMap C - D') (x := f) (by
    rintro _ ⟨t, rfl⟩
    have ht := hD t
    simp only [Function.comp_apply] at ht
    simp [Derivation.compAlgebraMap_apply, ht]) hf
  simpa [Derivation.compAlgebraMap_apply] using this

theorem algebraMapIdentity_16 [CharZero E] (D' : Derivation E C C) :
    ∃ D : Derivation E K K, ∀ f, D (algebraMap C K f) = algebraMap C K (D' f) := by
  obtain ⟨D, hD⟩ := algebraMapDistinct ((Algebra.linearMap C K).compDer D')
  exact ⟨D, fun f => (hD f).trans rfl⟩

theorem existsHeightOneSpectrumAsIdeal (D : Derivation E K K) (h : ∀ f, D (algebraMap C K f) = 0) :
    ∃ v : Derivation C K K, ∀ x, v x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => by
       rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, h, smul_zero, add_zero,
         smul_eq_mul]
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem matrixIdentity_42 [CharZero E] {σ : Type} [Finite σ] [DecidableEq σ] {y : σ → C}
    (hy : IsTranscendenceBasis E y) :
    ∃ b : Basis σ K (Derivation E C K), ∀ i j, b i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite σ
  choose D hD using fun i => existsDerivation_2 (K := K) hy.1 fun j => if i = j then (1 : K) else 0
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation E C K => d (y i)) hg
    simpa [hD] using h
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hzeroImpl : d - ∑ i, d (y i) • D i = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine valueEqZero_34 _ ?_ (hy.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨j, rfl⟩
      simp [hD]
    rw [sub_eq_zero.1 hzeroImpl]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli hspImpl, fun i j => by simp [hD]⟩

theorem existsIsTranscendenceBasis_2 {σ : Type} [Finite σ] {ξ : σ → K}
    (h : IntermediateField.adjoin E (Set.range ξ) = ⊤) : ∃ (n : ℕ) (y : Fin n → C), IsTranscendenceBasis E y := by
  have hfg : (⊤ : IntermediateField E K).FG := h ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range ξ)
  have : Algebra.EssFiniteType E K := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E C
  have hz : AlgebraicIndependent E (algebraMap C K ∘ ((↑) : s → C)) :=
    hs.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  have : Finite s := finite_of_algebraicIndependent hz
  exact ⟨Nat.card s, _, hs.comp_equiv (Finite.equivFin s).symm⟩

private lemma vEqZero_16 {K : Type} [Field K] {n : ℕ} (N : Submodule K (Fin n → K)) :
    ∃ S : Finset (Fin n), (∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i) ∧
      ∀ v ∈ N, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin n) => ∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i)
    Finset.card ⟨∅, by simpa using ⟨0, N.zero_mem⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun v hvImpl hvSImpl => ?_⟩
  by_contra hNeInProof
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hNeInProof
  have hiS : i ∉ S := fun h => hi (hvSImpl i h)
  have hP : ∀ t : Fin n → K, ∃ w ∈ N, ∀ j ∈ insert i S, w j = t j := by
    intro t
    obtain ⟨w, hw, hwS⟩ := hS.2 t
    refine ⟨w + ((t i - w i) / v i) • v, N.add_mem hw (N.smul_mem _ hvImpl), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      ring
    · simp [hwS j hj, hvSImpl j hj]
  have hle := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
  rw [Finset.card_insert_of_notMem hiS] at hle
  omega

theorem coeffConditionMemSubmodule {g : ℕ} (T : Submodule K (Fin g → K)) :
    ∃ (m : ℕ) (e : Fin m → Fin g → K) (σ : Fin m → Fin g), (∀ s, e s ∈ T) ∧
      (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧ ∀ v ∈ T, v = ∑ s, v (σ s) • e s := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := vEqZero_16 T
  obtain ⟨σ, hInjectiveIdentity_4, hinclInProof, ballInProof_13⟩ : ∃ σ : Fin S.card → Fin g, Function.Injective σ ∧
      (∀ s, σ s ∈ S) ∧ ∀ i ∈ S, ∃ s, σ s = i :=
    ⟨fun s => (S.equivFin.symm s : Fin g), fun a b h => S.equivFin.symm.injective (Subtype.ext h),
      fun s => (S.equivFin.symm s).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
  have hVIdentity_3 : ∀ v ∈ T, (∀ s, v (σ s) = 0) → v = 0 := fun v hvImpl h => hinj v hvImpl fun i hi => by
    obtain ⟨s, rfl⟩ := ballInProof_13 i hi
    exact h s
  choose e he hHrange_2 using fun s : Fin S.card => hsurj fun i => if i = σ s then 1 else 0
  have hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    rw [hHrange_2 s (σ s') (hinclInProof s')]
    exact if_congr (hInjectiveIdentity_4.eq_iff.trans eq_comm) rfl rfl
  refine ⟨S.card, e, σ, he, hδ, fun v hvImpl => ?_⟩
  have hmem : v - ∑ s, v (σ s) • e s ∈ T := T.sub_mem hvImpl (T.sum_mem fun s _ => T.smul_mem _ (he s))
  refine sub_eq_zero.mp (hVIdentity_3 _ hmem fun s' => ?_)
  simp [Finset.sum_apply, hδ]

end Corollaries.LogCotangent.FiniteOfAlgebraicIndependentOreTheory
