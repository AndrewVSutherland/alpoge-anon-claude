module
public import P.ThetaIntegralModels.GenericSmoothness.AdjoinRootMaximalIdeal
public import P.ThetaIntegralModels.GenericSmoothness.PolynomialCyclotomicExpConeData
public import P.ThetaIntegralModels.GenericSmoothness.IdealIdentityPos
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomialIdentity
public import P.ThetaIntegralModels.GenericSmoothness.GenRootAlgebraMapWeightedDataZeta
public import P.ThetaIntegralModels.GenericSmoothness.MatrixUpdateGt
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomialAeval3
public import P.ThetaIntegralModels.GenericSmoothness.RankAtStalk
public import P.ThetaIntegralModels.GenericSmoothness.KaehlerDifferentialEqUpdate

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

open MvPolynomial

private theorem mvPolynomialEqAlgebraMap_25 (P : GenRootAlgebraMapWeightedData g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → subalgebraOpens g) (F' : κ → subalgebraOpens g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (F i))
    (hF' : ∀ j, F' j ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.CardCarrier ℤ, (∀ i, (W i).IsWeightedHomogeneous P.expBound d) ∧
      (∀ i, aeval P.cardCarrier (W i) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.CardCarrier ℤ, (∀ j, (D j).IsWeightedHomogeneous P.expBound d') ∧
        ∀ j, aeval P.cardCarrier (D j) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.isWeightedHomogeneousEqAlgebraMap (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.isWeightedHomogeneousEqAlgebraMap (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have argumentInProof_7 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (argumentInProof_7 j)]

private theorem aevalEqAlgebraMap_39 (P : GenRootAlgebraMapWeightedData g M) (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) (h₂ : subalgebraOpens_6 M n₂ ≠ 0)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (hValuationGt : ArithmeticAbelianHeightsCondition_9 σ₀)
    (h₀ : (expInProof_16 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.CardCarrier ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g)) ∧
      (∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n)) ∧
      (∀ k, aeval P.cardCarrier (ch k) ≠ 0) ∧
      (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → (expInProof_16 M σ).1 ≠ 0 → ∃ k,
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1) ∧
      ∃ k₁ k₂, aeval P.cardCarrier (ch k₁) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 ∧
        aeval P.cardCarrier (ch k₂) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) := by
  classical
  let optionInProof_4 : Option {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M //
      ArithmeticAbelianHeightsCondition_9 σ ∧ (expInProof_16 M σ).1 ≠ 0} → (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have hByIdentity_340 : ∀ o σ, optionInProof_4 o σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [optionInProof_4, hs] at h
  have hte : ∀ σ', subalgebraOpens_6 M (optionInProof_4 (some σ')) = (expInProof_16 M σ'.1).1 := by
    intro σ'
    simp [optionInProof_4, subalgebraOpens_6]
  have hnz : ∀ o, subalgebraOpens_6 M (optionInProof_4 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M //
    ArithmeticAbelianHeightsCondition_9 σ ∧ (expInProof_16 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvPolynomialInProof_234 (optionInProof_4 (e.symm k)), fun k => P.mvPolynomialInProof_406 _,
    fun k => ⟨_, hByIdentity_340 _, P.aevalCardCarrier _⟩, fun k => ?_, fun σ hσ algebraMapInProof_146 => ⟨e (some ⟨σ, hσ, algebraMapInProof_146⟩), ?_⟩,
    e (some ⟨σ₀, hValuationGt, h₀⟩), e none, ?_, ?_⟩
  · rw [P.aevalCardCarrier]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier]
    rfl

private theorem ringHomCongrFunEq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem mulMemJ_2 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem idealMembership_16 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem idealEqTop_7 {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem valueNeZero_329 {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem aevalGtAlgebraMap_2 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := AwayLocalizationTheory.mvPolynomialAeval_13 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ringHomCongrFunEq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem algebraMapGt_21 (P : GenRootAlgebraMapWeightedData g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    {Ψ : Type} (U : Ψ → P.adjoinRootMaximalIdeal) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : arithmeticAbelianHeights_4 g => algebraMap P.adjoinRootMaximalIdeal (Localization.Away (U l))
      (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (fr l i)))) :
        MvPolynomial (arithmeticAbelianHeights_4 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {subgroupInProof_15 : MvPolynomial P.CardCarrier ℤ} (evalRingHomInProof_6 : subgroupInProof_15 ∉ P.idealIdentity_3)
    (ht : Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))]
    (f : Frame g M) (hf : W f ∉ P.idealIdentity_3) {subgroupInProof_27 : MvPolynomial P.CardCarrier ℤ} (hIdealIdentityNotMem : subgroupInProof_27 ∉ P.idealIdentity_3)
    (hfu : (aeval fun i : arithmeticAbelianHeights_4 g => algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_27))
      (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f i)))) :
        MvPolynomial (arithmeticAbelianHeights_4 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_27)).toRingHom.Etale) :
    Nonempty (PDerivationLifts.PartDerivationExpandOnFunData ℤ
      (fun s => algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
        (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f s)))))
      (algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (Ideal.Quotient.mk P.idealIdentity_3 (W f)))) := by
  classical
  have hfsImpl : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) := inferInstance
  let ι : P.adjoinRootMaximalIdeal →+* FractionRingSubalgebraOpensCarrier g := Ideal.Quotient.lift P.idealIdentity_3 (aeval P.cardCarrier).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.idealIdentity_3 G) = aeval P.cardCarrier G := fun G => rfl
  have hInjectiveEqIsFractionRing : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hNeInProof : ∀ G, G ∉ P.idealIdentity_3 → aeval P.cardCarrier G ≠ 0 := fun G hG h => hG ((P.idealIffAeval G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) := (hNeInProof subgroupInProof_15 evalRingHomInProof_6).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g)
      (algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [hInjectiveEqIsFractionRing (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : arithmeticAbelianHeights_4 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (FractionRingSubalgebraOpensCarrier g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((derivationInProof_16 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
  have hd : ∀ a r, d a (algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) r) =
      derivationInProof_16 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have hdetImpl : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
        (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f' j)))))).det =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f') := by
    intro f'
    rw [show subalgebraOpens_3 M f' = subalgebraOpens_5 fun s => expInProof_5 M (f' s) from rfl, ← matrixEqAlgebraMap]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hspanImpl : Submodule.span (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
        (algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
          (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl a))))) = ⊤ := by
    have h := AwayLocalizationTheory.submoduleEqTop_8 (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15) U ht
      (fun l i => Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have hAlgebraMapLocalization : algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15))
      (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_27) ≠ 0 := fun h => hNeInProof subgroupInProof_27 hIdealIdentityNotMem (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f) ≠ 0 := fun h =>
    hNeInProof _ hf (by rw [hW, h, mul_zero])
  refine Arithmetic.MatrixConditionSubmonoidSingleData.matrixUpdateGt hinj _
    (fun f' => algebraMap P.adjoinRootMaximalIdeal (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 subgroupInProof_15)) (Ideal.Quotient.mk P.idealIdentity_3 (W f'))) d (c : FractionRingSubalgebraOpensCarrier g) (fun f' => ?_) hspanImpl
    (fun ω hω => @AwayLocalizationTheory.valueEqZero_294 ℤ _ (FractionRingSubalgebraOpensCarrier g) (arithmeticAbelianHeights_4 g) _ _ _ _ _ _ _ _
      hfsImpl _ _ hinj _ _ hAlgebraMapLocalization (aevalGtAlgebraMap_2 _ _ _ hfu) d
      (by have h := hdetImpl f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, hdetImpl]

private theorem polynomialEqZero_13 (hM : 0 < M) :
    Polynomial.aeval (expInProof_7 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : expInProof_7 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [expInProof_7, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem GenRootAlgebraMapWeightedData.existsMvPolynomial_5 (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M) (logHeightLeNum : SubalgebraOpensLinearIndependent g M)
    (hradImpl : ExpIdealCondition g M) (P : GenRootAlgebraMapWeightedData g M)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hValuationGt : ArithmeticAbelianHeightsCondition_9 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ)
    (h₀ : (expInProof_16 M σ₀).1 ≠ 0) (h₂ : subalgebraOpens_6 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
      (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : ConeConeFrameData g M, T.PolynomialCyclotomicExpConeData := by
  classical
  obtain ⟨c, hc, W, etaleInProof_14, hW, D, isHomogeneousTotalDegree_4, hD⟩ := mvPolynomialEqAlgebraMap_25 P (fun f : Frame g M => subalgebraOpens_3 M f)
    (fun E : Fin g → CharZeroDerivationRankGermData g M => subalgebraOpens_4 M E) (arithmeticAbelianHeights_2 g) (g + 2)
    (fun f => ⟨subalgebraOpensMembership M f, subalgebraOpens_18 M f⟩)
    (fun E => ⟨subalgebraOpensMembership_2 M E, subalgebraOpens_16 M E⟩)
  obtain ⟨r, ch, etaleInProof_15, hch, hAway_14, hFactorialMulFactorialDvdFactorialAdd, k₁, k₂, hk₁, hk₂⟩ := aevalEqAlgebraMap_39 P n₂ hn₂ h₂ σ₀ hValuationGt h₀
  obtain ⟨a, m, chartImpl, eqn, Δ, ha, hConeMemRange, hMvPolynomialAlgebraMap, hMatrixGt, hspanImpl, hchart, hChartEqn, het⟩ :=
    P.mvPolynomialNeEqn hfin htrImpl hradImpl hc W etaleInProof_14 hW D isHomogeneousTotalDegree_4 hD ch etaleInProof_15 hch
  obtain ⟨N₁, hN₁, hAway_12⟩ := P.idealIdentityPos hradImpl hc W hW D hD ch hch
  have hNeInProof : ∀ G, G ∉ P.idealIdentity_3 ↔ aeval P.cardCarrier G ≠ 0 := fun G => (P.idealIffAeval G).not
  have hInjectiveEqAlgebraMap_3 : Function.Injective (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.idealIdentity_3 := (hNeInProof _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ hInjectiveEqAlgebraMap_3).2 h₀)
  have hMulMemIdealIdentity_2 : ∀ f : MvPolynomial P.CardCarrier ℤ, ch k₂ * f ∈ P.idealIdentity_3 ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.idealIdentity_3 ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.cardCarrier a' = 0 := (P.idealIffAeval a').1 ha'
    let x₁ : P.ring := ⟨aeval P.cardCarrier (ch k₁), P.aevalMembership_3 _⟩
    let x₂ : P.ring := ⟨aeval P.cardCarrier (ch k₂), P.aevalMembership_3 _⟩
    let y : P.ring := ⟨aeval P.cardCarrier f, P.aevalMembership_3 _⟩
    let z : P.ring := ⟨aeval P.cardCarrier q, P.aevalMembership_3 _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.cardCarrier (ch k₂) * aeval P.cardCarrier f = aeval P.cardCarrier q * aeval P.cardCarrier (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.nNeMvPolynomial_2 w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.idealIffAeval _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : FractionRingSubalgebraOpensCarrier g) * aeval P.cardCarrier (ch k₁) = aeval P.cardCarrier f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, hEvalEqNorm, hSLeUniv⟩ := P.polynomialEqIdeal hRP logHeightLeNum
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.idealIdentity_3))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, etaleInProof_15 k₁, etaleInProof_15 k₂⟩
  obtain ⟨value, arithmeticCondition_167⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, SiegelImpl τ →
      ∀ (G : MvPolynomial P.CardCarrier ℤ) (F : subalgebraOpens g), aeval P.cardCarrier G = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F →
        ∀ x : opensInProof g, x.1 none = 1 → matrixInProof_68 x.1 = τ →
          aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : SiegelImpl τ then (P.mvPolynomialIdentity_10 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.mvPolynomialIdentity_10 hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have hMulPosIdentity_2 : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) hEvalEqNorm
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have hNatAbs : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have hNatAbsEqDvdMulLeft : Nf ∣ N₀ := dvd_mul_left _ _
  have hIdealMembership_4 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.idealIdentity_3 (W f))).radical := fun N hN k =>
    idealMembership_16 _ _ (mulMemJ_2 (hNatAbs N hN) (hAway_12 k).1)
  have hIdealMembership_3 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (D E))).radical := fun N hN k =>
    idealMembership_16 _ _ (mulMemJ_2 (hNatAbs N hN) (hAway_12 k).2)
  have hIdealMembership_2 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → CharZeroDerivationRankGermData g M) =>
        Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.idealIdentity_3 (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have sizesInProof_6 : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [sizesInProof_6, map_mul (Ideal.Quotient.mk P.idealIdentity_3) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.idealIdentity_3 (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.idealIdentity_3 (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.idealIdentity_3 (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, hIdealMembership_4 N hN k⟩, hIdealMembership_3 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨idealQuotient, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k))) :=
    fun N hN k => AwayLocalizationTheory.smoothLocalization _ _ (hIdealMembership_2 N hN k) fun p =>
      AwayLocalizationTheory.smoothInProof_2 _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ∈ P.idealIdentity_3 := by
    intro y
    obtain ⟨q, hq, hq0Impl⟩ := P.integral y
    refine ⟨q, hq, (P.idealIffAeval _).2 ?_⟩
    have hφ : (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M) :=
      MvPolynomial.ringHom_ext (fun n => ringHomCongrFunEq _ _ n)
        (fun a => by simp [GenRootAlgebraMapWeightedData.cardCarrier])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans hq0Impl
  refine ⟨{
      cone :=
        { θ := CharZeroDerivationRankGermData g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.idealIdentity_3,
          submoduleIdentity := fun G hG n => P.weightedHomogeneousComponentMem hG n, integral := hint,
          k₁ := arithmeticAbelianHeights_2 g, W := W, hIsWeightedHomogeneousGt := etaleInProof_14,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((chartImpl α).2.1 i) : P.CardCarrier))ᶜ,
          eqn := eqn, etaleCoordinatesElimMem := hConeMemRange, Δ := Δ, hIsWeightedHomogeneousGt_2 := hMvPolynomialAlgebraMap, hMatrixDivisibility := hMatrixGt, span := hspanImpl }
      hConeEquiv := Equiv.refl _, hConeEquivFrame := Equiv.refl _, value := value, c := c, ofRealPosDef := hc, k₁_eq := rfl,
      cardBoundBGt := ?_, ρ := (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g).toRingHom,
      hRingHomEqCone := rfl, hInlEqAlgebraMap := fun a => aeval_X _ _, hConeEqAlgebraMap := hW, D := D, isWeightedHomogeneousCone_2 := isHomogeneousTotalDegree_4, hAlgebraMapIdentity := hD,
      root := X (Sum.inr P.root), rootIsWeightedHomogeneous := ?_, hRootEqAlgebraMap := (aeval_X _ _).trans P.generalPosition,
      r := r, ch := ch, isWeightedHomogeneousCone := etaleInProof_15, integerInProof_7 := ?_,
      hConeNotMem := fun k => (hNeInProof _).2 (hAway_14 k),
      mvPolynomialCone := fun F hF => P.totalDegreeEqAeval_3 hF, powMemI := ?_,
      mvPolynomialCone_2 := fun G d hG => P.aevalCardCarrier_2 hG,
      N₀ := N₀, hValuePos_11 := hMulPosIdentity_2, smooth := hsmooth,
      existsMatrixElim := fun N hN k => idealEqTop_7 _ (hIdealMembership_4 N hN k),
      submoduleEqTop_4 := fun N hN k => idealEqTop_7 _ (hIdealMembership_3 N hN k), partDerivative := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monicInProof_3 := Polynomial.cyclotomic.monic _ _,
      hPolynomialMemCone := ?_, primeCastRingHom := fun p hp coprimeCard => (hSLeUniv p hp fun h => coprimeCard (h.trans hNatAbsEqDvdMulLeft)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, hConeNotMem_2 := ?_, xMemIdeal := ?_ },
    ⟨rfl, fun σ hσ algebraMapInProof_146 => hFactorialMulFactorialDvdFactorialAdd σ hσ fun h => algebraMapInProof_146 (Subtype.ext h), hMulMemIdealIdentity_2⟩⟩
  · intro τ hτ
    obtain ⟨x₀, hMatrixIdentity_238, hMatrixIdentity_237⟩ := matrixIdentity_48 hτ 1
    have hvImpl : ∀ (G : MvPolynomial P.CardCarrier ℤ) (F : subalgebraOpens g),
        aeval P.cardCarrier G = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F →
        aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ F :=
      fun G F h => arithmeticCondition_167 τ hτ G F h x₀ hMatrixIdentity_237 hMatrixIdentity_238
    have hJImpl : ∀ f, Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (subalgebraOpens_3 M f) = genFinsuppMembership M τ f := fun f => by
      change (subalgebraOpens_3 M f).1 x₀ = _
      rw [subalgebraOpensEqMatrix, hMatrixIdentity_237, hMatrixIdentity_238, one_pow, one_mul]
    have hT : ∀ σ, Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (expInProof_16 M σ).1 = expInProof_27 M τ σ := by
      intro σ
      rw [expInProof_16, SubmonoidClass.coe_finsetProd, map_prod, expInProof_27]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (expInProof_5 M (σ s)).1 x₀ = _
      rw [expEqMatrix, hMatrixIdentity_237, hMatrixIdentity_238, one_mul]
    have hAlgebraMapCoeff : ∀ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (W f) =
        c * genFinsuppMembership M τ f := fun f => by
      rw [hvImpl (W f) ((c : subalgebraOpens g) * subalgebraOpens_3 M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, hJImpl]
    have hDv : ∀ E, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (D E) =
        c * Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (subalgebraOpens_4 M E) := fun E => by
      rw [hvImpl (D E) ((c : subalgebraOpens g) * subalgebraOpens_4 M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.idealIdentity_3, aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = 0 := fun G hG =>
      (hvImpl G 0 (by rw [map_zero]; exact (P.idealIffAeval G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := hradImpl.2 τ hτ
    let φ : subalgebraSubalgebraOpens g M →+* ℂ :=
      (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀).toRingHom.comp (subalgebraSubalgebraOpens g M).val.toRingHom
    have hContinuousOnGt_2 : φ (expInProof_16 M σ) ≠ 0 := by
      change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (expInProof_16 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := valueNeZero_329 φ _ (hradImpl.1 σ hσ).1 hContinuousOnGt_2
    obtain ⟨E, hE⟩ := valueNeZero_329 φ _ (hradImpl.1 σ hσ).2 hContinuousOnGt_2
    change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (subalgebraOpens_3 M f) ≠ 0 at hf
    change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (subalgebraOpens_4 M E) ≠ 0 at hE
    rw [hJImpl] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.idealIdentity_3, aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (W f) = c * genFinsuppMembership M τ f
    refine ⟨hI, ?_, ⟨f, by rw [hAlgebraMapCoeff]; exact mul_ne_zero hc' hf⟩, hAlgebraMapCoeff⟩
    obtain ⟨hKeyIdentity_3, hMulLeCard⟩ := hFactorialMulFactorialDvdFactorialAdd σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra hallImpl
    push Not at hallImpl
    let ψ : MvPolynomial P.CardCarrier ℤ →+* ℂ :=
      (aeval (Sum.elim (expInProof M τ) fun y => value y τ) : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact hallImpl α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (hChartEqn hKeyIdentity_3 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (expInProof M τ) fun y => value y τ) (C a * (ch hKeyIdentity_3 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, hvImpl _ _ hMulLeCard, hT, hDv, hAlgebraMapCoeff] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.hRootEqZero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.CardCarrier)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [subalgebraOpens_6, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.aevalMemIsIntegral G
    obtain ⟨m', hm'⟩ := algebraMapMembership_14 hfin htrImpl hradImpl hn hx hxi
    obtain ⟨F, hF, hSubIdentity_3⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.cardCarrier G * aeval P.cardCarrier (ch k) ^ m' = _
    rw [e, ← hSubIdentity_3]
    rfl
  · intro N hN k f hf
    change W f ∉ P.idealIdentity_3 at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.idealIdentity_3
    · have h0 : (0 : P.adjoinRootMaximalIdeal) ∈ Submonoid.powers (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have hAevalDistinct_9 : aeval P.cardCarrier (ch k) ≠ 0 := fun h =>
        ht ((P.idealIffAeval _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.idealIdentity_3 := by
        by_contra hallImpl
        push Not at hallImpl
        obtain ⟨n, hn⟩ := hIdealMembership_3 N hN k
        have hIdealEqBot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (hallImpl E))
        rw [hIdealEqBot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.idealIffAeval, map_pow] at hn
        exact ht ((P.idealIffAeval _).2 (pow_eq_zero_iff'.1 hn).1)
      have hIdealIdentityNotMem : C a * (ch k * D E * W f) ∉ P.idealIdentity_3 := by
        rw [hNeInProof, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hAevalDistinct_9 ((hNeInProof _).1 hE)) ((hNeInProof _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (FractionRingSubalgebraOpensCarrier g) := charZero_of_injective_algebraMap (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact algebraMapGt_21 P W hW
        (fun p : Frame g M × (Fin g → CharZeroDerivationRankGermData g M) => Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (hIdealMembership_2 N hN k) f hf hIdealIdentityNotMem (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.CardCarrier ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.idealIdentity_3
    rw [P.idealIffAeval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.generalPosition, Polynomial.aeval_algebraMap_apply, polynomialEqZero_13 hM, map_zero]
  · intro p hp coprimeCard kkImpl _ _ ω hω
    obtain ⟨hprime, hnot, hSmulEqBy⟩ := (hSLeUniv p hp fun h => coprimeCard (h.trans hNatAbsEqDvdMulLeft)).2 kkImpl ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, hSmulEqBy⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(chartImpl α).1, (chartImpl α).2.1, (chartImpl α).2.2, (hchart α).1, (hchart α).2.1,
      (dvd_mul_left _ _).trans (hchart α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (hChartEqn k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem GenRootAlgebraMapWeightedData.awayInProof_6 (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M) (logHeightLeNum : SubalgebraOpensLinearIndependent g M)
    (hradImpl : ExpIdealCondition g M) (P : GenRootAlgebraMapWeightedData g M)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hValuationGt : ArithmeticAbelianHeightsCondition_9 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ)
    (h₀ : (expInProof_16 M σ₀).1 ≠ 0) (h₂ : subalgebraOpens_6 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
      (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (ConeConeFrameData g M) :=
  let ⟨T, _⟩ := P.existsMvPolynomial_5 hRP hM h4 hfin htrImpl logHeightLeNum hradImpl σ₀ n₂ hValuationGt hn₂ h₀ h₂ hreg
  ⟨T⟩

end Arithmetic.AbelianHeights
