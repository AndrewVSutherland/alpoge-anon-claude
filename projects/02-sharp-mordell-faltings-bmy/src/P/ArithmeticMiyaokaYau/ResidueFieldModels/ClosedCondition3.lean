import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace closedCondition_4

open Arithmetic.FunctionFieldCurves

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
theorem valuationEqWithZero (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  have h : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [PlaceImpl.valuationIdentity, h, P.R.zero_mem]

theorem valuationIdentityIffExp (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) : P.valuationIdentity 1 = 0 := by
  simpa using hL.ratFunc k F P 1 one_ne_zero

theorem orderIdentity (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := hL.unfoldVAdd k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp hL] at h
  omega

theorem orderIdentity_3 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.valuationIdentity (a ^ n) = n * P.valuationIdentity a := by
  induction n with
  | zero => simp [valuationIdentityIffExp hL]
  | succ n ih =>
    rw [pow_succ, hL.unfoldVAdd k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem ringHomIffBind (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (a : F) : a ∈ P.R ↔ P.oneLeFinrank 0 a :=
  hL.placeCondition_2 k F P a

theorem algebraMapInProof_3 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {m n : ℤ} {a b : F} (ha : P.oneLeFinrank m a)
    (hb : P.oneLeFinrank n b) : P.oneLeFinrank (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases hb0Impl : b = 0
  · left; simp [hb0Impl]
  right
  rw [hL.unfoldVAdd k F P a b ha0 hb0Impl]
  omega

theorem mapLeAdd (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} {a b : F} (ha : P.oneLeFinrank n a)
    (hb : P.oneLeFinrank n b) : P.oneLeFinrank n (a + b) :=
  hL.addValuationWithTop k F P n a b ha hb

omit [IrreducibleSubmoduleCondition k F] in
theorem leTransInProof (P : PlaceImpl k F) {m n : ℤ} {a : F} (ha : P.oneLeFinrank m a) (h : n ≤ m) : P.oneLeFinrank n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem algebraMapInProof_4 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (c : k) : P.oneLeFinrank 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.ratFunc k F P c hc]

theorem algebraMapInProof_43 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} (c : k) {a : F}
    (ha : P.oneLeFinrank n a) : P.oneLeFinrank n (algebraMap k F c * a) := by
  simpa using algebraMapInProof_3 hL P (algebraMapInProof_4 hL P c) ha

theorem unfoldMapNeg (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} {a : F} (ha : P.oneLeFinrank n a) :
    P.oneLeFinrank n (-a) := by
  have h := algebraMapInProof_43 hL P (-1) ha
  simpa using h

theorem subEqAddNeg (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} {a b : F} (ha : P.oneLeFinrank n a)
    (hb : P.oneLeFinrank n b) : P.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]
  exact mapLeAdd hL P ha (unfoldMapNeg hL P hb)

theorem sumMembership (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank n (f i)) : P.oneLeFinrank n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.oneLeFinrank n) (fun _ _ ha hb => mapLeAdd hL P ha hb) (Or.inl rfl) h

theorem addNeValuationIdentity_8 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {t : F} (ht : P.oneLeFinrank 1 t) :
    1 + t ≠ 0 ∧ P.valuationIdentity (1 + t) = 0 := by
  have h1 : P.oneLeFinrank 0 (1 : F) := by simpa using algebraMapInProof_4 hL P (1 : k)
  have hNeInProof : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.ratFunc k F P (-1) (by simp)] at ht
      omega
  refine ⟨hNeInProof, ?_⟩
  have h0 : P.oneLeFinrank 0 (1 + t) := mapLeAdd hL P h1 (leTransInProof P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 hNeInProof
  by_contra hc
  have h2 : P.oneLeFinrank 1 (1 + t) := Or.inr (by omega)
  have h3 : P.oneLeFinrank 1 ((1 + t) - t) := subEqAddNeg hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [valuationIdentityIffExp hL] at h3; omega

theorem detDistinct (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) (h : P.valuationIdentity a = 0) :
    a⁻¹ ∈ P.R := by
  rw [ringHomIffBind hL]
  right
  rw [orderIdentity hL P ha, h]
  simp

theorem zNeAlgebraMap (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuationEqWithZero] at hz; omega
  · rw [hL.ratFunc k F P c hc] at hz; omega

theorem hcoordHderivMem (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.ratFunc_11 k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem fieldSimpAbsurd (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.oneLeFinrank 2 g) : P.oneLeFinrank 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have hz0Impl : z ≠ 0 := by rintro rfl; rw [valuationEqWithZero] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have listHeightLog : h ∈ P.R := by
    rw [ringHomIffBind hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.unfoldVAdd k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ hz0Impl)),
      orderIdentity hL P (pow_ne_zero _ hz0Impl), orderIdentity_3 hL P hz0Impl, hz]
    push_cast
    omega
  have idealSpan_49 : E h ∈ P.R := hcoordHderivMem hL P hz E hE h listHeightLog
  have hPolynomialSupport : P.oneLeFinrank 1 z := Or.inr (le_of_eq hz.symm)
  have hform : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [hform]
  have h1 : P.oneLeFinrank 0 (algebraMap k F 2 * h + z * E h) := by
    refine mapLeAdd hL P (algebraMapInProof_43 hL P 2 ((ringHomIffBind hL P h).mp listHeightLog)) ?_
    simpa using algebraMapInProof_3 hL P (leTransInProof P hPolynomialSupport (by norm_num)) ((ringHomIffBind hL P _).mp idealSpan_49)
  simpa using algebraMapInProof_3 hL P hPolynomialSupport h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F AlgebraicClosureCarrier K]

theorem isAlgebraicInProof_39 : Algebra.IsAlgebraic F AlgebraicClosureCarrier := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem yMemSubmodule_2 (hS : CMFieldPropertiesCentreSmoothCurve) (logHeightInProof_9 : SmoothCurve.IsFunctionFieldImpl F K₀)
    (hadj : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := isAlgebraicInProof_39
  have hP := (hS.fieldInProof F K₀ AlgebraicClosureCarrier K logHeightInProof_9 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F AlgebraicClosureCarrier K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem valuationEqIdeal (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (hNeInProof : W ≠ ⊤) : ∃ P : PlaceImpl AlgebraicClosureCarrier K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := isAlgebraicInProof_39
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hAlgebraMapEqBy_11 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have himgImpl : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (hAlgebraMapEqBy_11 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => himgImpl a ha⟩
    by_contra haW
    have ha0 : a ≠ 0 := by rintro rfl; exact haW W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left haW
    have hu : IsUnit (Subring.inclusion hle ⟨_, hAlgebraMapEqBy_11 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, hvImpl⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val hvImpl
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have algebraMapInProof_153 : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp algebraMapInProof_153
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact haW hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact himgImpl _ (hW c)
  have hQ : ∀ c : AlgebraicClosureCarrier, algebraMap AlgebraicClosureCarrier K c ∈ B := by
    intro c
    obtain ⟨p, hpmImpl, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap AlgebraicClosureCarrier K c) := by
      refine ⟨p.map g, hpmImpl.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap AlgebraicClosureCarrier K).comp (algebraMap F AlgebraicClosureCarrier) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, hAlgebraMapMemR := hQ, ne_top := fun h => hNeInProof ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section localSubring

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F AlgebraicClosureCarrier K]

theorem rangeNonneg [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (P : PlaceImpl AlgebraicClosureCarrier K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : PlaceImpl AlgebraicClosureCarrier K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F AlgebraicClosureCarrier) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap AlgebraicClosureCarrier K (b i : AlgebraicClosureCarrier) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := isAlgebraicInProof_39
  have : IsAlgClosure F AlgebraicClosureCarrier := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F AlgebraicClosureCarrier := IsAlgClosure.normal F AlgebraicClosureCarrier
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] AlgebraicClosureCarrier) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F AlgebraicClosureCarrier K).comp (τ.liftNormal AlgebraicClosureCarrier)) (fun _ _ => mul_comm _ _)
  have hAlgebraMapIdentity_51 : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have hIdealIdentity_7 : ∀ τ (c : AlgebraicClosureCarrier),
      ψ τ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (τ.liftNormal AlgebraicClosureCarrier c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have hRenameIdentity_3 : ∀ τ (c : L), ψ τ (algebraMap AlgebraicClosureCarrier K (c : AlgebraicClosureCarrier)) = algebraMap AlgebraicClosureCarrier K (τ c) := by
    intro τ c
    rw [hIdealIdentity_7]
    congr 1
    have := τ.liftNormal_commutes AlgebraicClosureCarrier c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact hAlgebraMapIdentity_51 τ a
    let Q : PlaceImpl AlgebraicClosureCarrier K :=
      { R := P.R.comap (ψ τ : K →+* K)
        hAlgebraMapMemR := fun c => by
          rw [ValuationSubring.mem_comap]
          have := hIdealIdentity_7 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.hAlgebraMapMemR _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap AlgebraicClosureCarrier K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hRenameIdentity_3, hAlgebraMapIdentity_51]
  have hcard : Fintype.card (L →ₐ[F] AlgebraicClosureCarrier) = n := by
    rw [AlgHom.card F L AlgebraicClosureCarrier, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] AlgebraicClosureCarrier) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F AlgebraicClosureCarrier (⇑b) e
  have hdetImpl : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F AlgebraicClosureCarrier (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F AlgebraicClosureCarrier).injective).mp h)
  let f := algebraMap AlgebraicClosureCarrier K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have hvImpl : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hdetImpl,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hv2Impl : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [hv2Impl, hvImpl]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.hAlgebraMapMemR _)

theorem idealBound_2 [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (P : PlaceImpl AlgebraicClosureCarrier K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : PlaceImpl AlgebraicClosureCarrier K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → AlgebraicClosureCarrier) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap AlgebraicClosureCarrier K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := isAlgebraicInProof_39
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set AlgebraicClosureCarrier)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hAlgebraMapLeT : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, hAlgebraMapLeT j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : AlgebraicClosureCarrier) := by
    intro j
    have := congrArg (fun x : L => (x : AlgebraicClosureCarrier)) (b.sum_repr ⟨c j, hAlgebraMapLeT j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap AlgebraicClosureCarrier K (b i : AlgebraicClosureCarrier) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : AlgebraicClosureCarrier), k', rangeNonneg P hW y hy L b k' hrep, hrep⟩

variable [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem comapDistinct_5 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame AlgebraicClosureCarrier K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : PlaceImpl AlgebraicClosureCarrier K) :
    ∃ Q : PlaceImpl AlgebraicClosureCarrier K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : AlgebraicClosureCarrier, X.x ≠ algebraMap AlgebraicClosureCarrier K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, hAlgebraMap_17, hAlgebraMap_12⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : AlgebraicClosureCarrier, algebraMap K₀ K g₀ ≠ algebraMap AlgebraicClosureCarrier K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : PlaceImpl AlgebraicClosureCarrier K, Q.oneLeFinrank 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.ratFunc_15 AlgebraicClosureCarrier K _ h
    exact hAlgebraMap_12 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← ringHomIffBind hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := hAlgebraMap_17
  rw [← h] at hg
  exact hg

theorem specMapIdentity_3 [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (hL : CardInjectiveSupportMonomialPrimes)
    (hspanImpl : ∀ y : K, y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)))
    (X : Frame AlgebraicClosureCarrier K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : PlaceImpl AlgebraicClosureCarrier K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.valuationIdentity z = 1)
    (E : Derivation AlgebraicClosureCarrier K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.valuationIdentity (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, inrInProof_38⟩ := comapDistinct_5 hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (PlaceImpl AlgebraicClosureCarrier K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact inrInProof_38 rfl
  obtain ⟨y, hyP, hyQ⟩ := hL.placeCondition_3 AlgebraicClosureCarrier K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.oneLeFinrank 2 (y - z) := hyP P (Finset.mem_singleton_self P)
  have hLogLeR_2 : z ∈ P.R := by rw [ringHomIffBind hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : PlaceImpl AlgebraicClosureCarrier K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases hQP' : Q = P
    · rw [hQP']
      have hyyImpl : y = z + (y - z) := by ring
      rw [hyyImpl]
      exact add_mem hLogLeR_2 ((ringHomIffBind hL _ _).mpr (leTransInProof P hyz (by norm_num)))
    · rw [ringHomIffBind hL]
      refine hyQ Q (by simpa using hQP') ?_
      rintro rfl
      exact inrInProof_38 hQ
  obtain ⟨n, β, k', hk', hrep⟩ := idealBound_2 (F := F) P hW y (hspanImpl y) hy
  have hValueEqZero_43 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨hNeInProof, hordImpl⟩ := addNeValuationIdentity_8 hL P (fieldSimpAbsurd hL P hz E hE hyz)
  rw [← hValueEqZero_43] at hNeInProof hordImpl
  by_contra hcon
  push Not at hcon
  have hallImpl : ∀ i, P.oneLeFinrank 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.oneLeFinrank 0 (E (algebraMap K₀ K (k' i))) :=
      (ringHomIffBind hL _ _).mp (hcoordHderivMem hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases hz0Impl : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl hz0Impl
      · right
        have := hcon (k' i) (hk' i) hz0Impl
        omega
  have hgeImpl : P.oneLeFinrank 1 (E y) := by
    rw [hrep, map_sum]
    refine sumMembership hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact algebraMapInProof_43 hL P _ (hallImpl i)
  rcases hgeImpl with h | h
  · exact hNeInProof h
  · omega

theorem rangeEqIdeal (hL : CardInjectiveSupportMonomialPrimes) (hS : CMFieldPropertiesCentreSmoothCurve) (logHeightInProof_9 : SmoothCurve.IsFunctionFieldImpl F K₀)
    (X : Frame AlgebraicClosureCarrier K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    CoeffEvalCondition d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := isAlgebraicInProof_39
  have hP := (hS.fieldInProof F K₀ AlgebraicClosureCarrier K logHeightInProof_9 inferInstance hadj).1
  have hspanImpl := yMemSubmodule_2 hS logHeightInProof_9 hadj
  have hAlgebraMapIffPlace : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : PlaceImpl AlgebraicClosureCarrier K, ∀ z : K, P.valuationIdentity z = 1 →
      P.oneLeFinrank ((w : ℤ) * P.valuationIdentity (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.placeCondition AlgebraicClosureCarrier K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.ratFunc_9 AlgebraicClosureCarrier K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.ratFunc_3 AlgebraicClosureCarrier K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.ratFunc_9 AlgebraicClosureCarrier K X P z hz]
      simpa using this
  rw [hAlgebraMapIffPlace]
  have hEx : ∀ (P : PlaceImpl AlgebraicClosureCarrier K) (z : K), P.valuationIdentity z = 1 → ∃ E : Derivation AlgebraicClosureCarrier K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.frameCondition AlgebraicClosureCarrier K z (zNeAlgebraMap hL P hz)
    have h1 := hL.derivationCondition AlgebraicClosureCarrier K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := hEx P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K]
      exact P.hAlgebraMapMemR _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have hform : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [hform]
    have h2 : P.oneLeFinrank 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (ringHomIffBind hL _ _).mp (mul_mem hc (P.R.pow_mem (hcoordHderivMem hL P hz E hE _ hz₁) _))
    have h1 : P.oneLeFinrank ((w : ℤ) * P.valuationIdentity (X.D z)) (X.D z ^ w) := Or.inr (by rw [orderIdentity_3 hL P hDz])
    simpa using algebraMapInProof_3 hL P h1 h2
  · intro h W hW
    by_cases hWt : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have hd1Impl : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [hWt]; exact ValuationSubring.mem_top _, φ,
        by rw [hWt]; exact ValuationSubring.mem_top _, by rw [hd1Impl]; simp⟩
    obtain ⟨P, hPW⟩ := valuationEqIdeal (K := K) W hW hWt
    obtain ⟨z, hz⟩ := hL.ratFunc_3 AlgebraicClosureCarrier K P
    obtain ⟨E, hE, hDE, hDz⟩ := hEx P z hz
    obtain ⟨z₁, hz₁, hE0, hEord⟩ :=
      specMapIdentity_3 (F := F) hL hspanImpl X hx P (by rw [hPW]; exact hWt) hz E hE
    have hDistStrictBound : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have hSqrtNonneg : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hDistStrictBound
      exact mul_ne_zero hDz hE0 hDistStrictBound.symm
    refine ⟨z₁, by rw [← hPW]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w hSqrtNonneg)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [ringHomIffBind hL]
      by_cases hConstantCoeffEqZero : algebraMap K₀ K φ = 0
      · left; rw [hConstantCoeffEqZero, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 hConstantCoeffEqZero
      right
      rw [div_eq_mul_inv, hL.unfoldVAdd AlgebraicClosureCarrier K P _ _ hConstantCoeffEqZero (inv_ne_zero (pow_ne_zero _ hDz)),
        orderIdentity hL P (pow_ne_zero _ hDz), orderIdentity_3 hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (detDistinct hL P hE0 hEord) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, hDistStrictBound, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← hPW, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end localSubring

end closedCondition_4

theorem closedCondition_4 : ClosedCondition_16 := by
  intro hL hS F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact closedCondition_4.rangeEqIdeal hL hS logHeightInProof_9 X d hadj hx hD w φ

end Arithmetic.Parshin.Scheme
