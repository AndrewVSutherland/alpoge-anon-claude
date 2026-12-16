module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaIntegralModels.GenericSmoothness.AwayLocalization

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

variable {g M : ℕ}

def idealMvPolynomial_38 (P : GenRootAlgebraMapWeightedData g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.CardCarrier k) :=
  P.idealIdentity_3.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def cardCarrier_2 (P : GenRootAlgebraMapWeightedData g M) (f : Frame g M) : Finset P.CardCarrier :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.CardCarrier))ᶜ

structure FrameMvPolynomialCardCarrierAwayData (P : GenRootAlgebraMapWeightedData g M) where
  c : ℕ
  ofRealPosDef : 0 < c
  W : Frame g M → MvPolynomial P.CardCarrier ℤ
  hIsWeightedHomogeneousGt : ∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g)
  hAevalEqAlgebraMap : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f)
  D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ
  isWeightedHomogeneousCone_2 : ∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2)
  hAevalEqAlgebraMap_2 : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.CardCarrier ℤ
  isWeightedHomogeneousCone : ∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g)
  integerInProof_7 : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
    aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n)
  hAevalNeZero_2 : ∀ k, aeval P.cardCarrier (ch k) ≠ 0
  sMembership_2 : ∀ σ, ArithmeticAbelianHeightsCondition_9 σ → (expInProof_16 M σ).1 ≠ 0 → ∃ k,
    aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  chartImpl : Fin m → Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M)
  eqn : ∀ α, cardCarrier_2 P (chartImpl α).2.1 → MvPolynomial P.CardCarrier ℤ
  Δ : Fin m → MvPolynomial P.CardCarrier ℤ
  etaleCoordinatesElimMem : ∀ α i, eqn α i ∈ P.idealIdentity_3
  hIsWeightedHomogeneousGt_2 : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.expBound e
  hMatrixDivisibility : ∀ α, (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 =>
    pderiv (j : P.CardCarrier) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.idealIdentity_3, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  hChartNotMemIdealIdentity : ∀ α, W (chartImpl α).2.1 ∉ P.idealIdentity_3 ∧ D (chartImpl α).2.2 ∉ P.idealIdentity_3 ∧
    C a * (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1) ∣ Δ α
  hMulMemIdealIdentity : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : arithmeticAbelianHeights_4 g => algebraMap P.adjoinRootMaximalIdeal
      (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f i)))) :
    MvPolynomial (arithmeticAbelianHeights_4 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  hValuePos_24 : 0 < N₁
  xMemIdeal : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  hNfPos : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (idealMvPolynomial_38 P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ idealMvPolynomial_38 P k ω) ∧
      (∀ f, W f ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ idealMvPolynomial_38 P k ω) ∧
      (∀ E, D E ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ idealMvPolynomial_38 P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.CardCarrier k ⧸ idealMvPolynomial_38 P k ω)
        [Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure FrameMvPolynomialCardCarrierAwayData.SizedImpl {P : GenRootAlgebraMapWeightedData g M} (d : FrameMvPolynomialCardCarrierAwayData P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : AlgebraicIndependentFamCondition S (Sum.elim (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) (algebraMapSubalgebraOpens M))
  weight : ∀ y, P.wt y ≤ S
  addLtCard : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  formsImpl : (∀ f, Bounded S (d.W f)) ∧ (∀ E, Bounded S (d.D E)) ∧ (∀ k, Bounded S (d.ch k)) ∧
    Bounded S (X (Sum.inr P.root) : MvPolynomial P.CardCarrier ℤ)
  valuationConditionIff : ∃ f : Fin S → MvPolynomial P.CardCarrier ℤ,
    (∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.expBound e) ∧
    (∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.CardCarrier ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ Bounded S Δ ∧
      (Matrix.of fun i j : cardCarrier_2 P (d.chartImpl α).2.1 => pderiv (j : P.CardCarrier) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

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

theorem FrameMvPolynomialCardCarrierAwayData.existsHgoodIdealIdentity {P : GenRootAlgebraMapWeightedData g M} (d : FrameMvPolynomialCardCarrierAwayData P) {S : ℕ} (hd : d.SizedImpl S)
    (hgood : ArithmeticAbelianHeightsCondition_13 g M) : ∃ T : ConeConeFrameData g M, LevelCardFrameConeData T S := by
  classical
  obtain ⟨-, hM, -, hfin, htrImpl, -, -, hradImpl, -⟩ := hgood
  have hNeInProof : ∀ G, G ∉ P.idealIdentity_3 ↔ aeval P.cardCarrier G ≠ 0 := fun G => (P.idealIffAeval G).not
  obtain ⟨value, arithmeticCondition_167⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, SiegelImpl τ →
      ∀ (G : MvPolynomial P.CardCarrier ℤ) (F : subalgebraOpens g), aeval P.cardCarrier G = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F →
        ∀ x : opensInProof g, x.1 none = 1 → matrixInProof_68 x.1 = τ →
          aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : SiegelImpl τ then (P.mvPolynomialIdentity_10 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.mvPolynomialIdentity_10 hτ).choose_spec⟩
  have hMulPosIdentity_2 : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.hValuePos_24) d.hNfPos
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have hNatAbs : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have hNatAbsEqDvdMulLeft : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have hIdealMembership_4 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.idealIdentity_3 (d.W f))).radical := fun N hN k =>
    idealMembership_16 _ _ (mulMemJ_2 (hNatAbs N hN) (d.xMemIdeal k).1)
  have hIdealMembership_3 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (d.D E))).radical := fun N hN k =>
    idealMembership_16 _ _ (mulMemJ_2 (hNatAbs N hN) (d.xMemIdeal k).2)
  have hIdealMembership_2 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → CharZeroDerivationRankGermData g M) =>
        Ideal.Quotient.mk P.idealIdentity_3 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.idealIdentity_3 (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have sizesInProof_6 : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [sizesInProof_6, map_mul (Ideal.Quotient.mk P.idealIdentity_3) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.idealIdentity_3 (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.idealIdentity_3 (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.idealIdentity_3 (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (d.D E))).radical := by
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
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k))) :=
    fun N hN k => AwayLocalizationTheory.smoothLocalization _ _ (hIdealMembership_2 N hN k) fun p =>
      AwayLocalizationTheory.smoothInProof_2 _ (d.etale k p.1 p.2)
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
        { θ := CharZeroDerivationRankGermData g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.idealIdentity_3,
          submoduleIdentity := fun G hG n => P.weightedHomogeneousComponentMem hG n, integral := hint,
          k₁ := arithmeticAbelianHeights_2 g, W := d.W, hIsWeightedHomogeneousGt := d.hIsWeightedHomogeneousGt,
          bound := fun α => cardCarrier_2 P (d.chartImpl α).2.1,
          eqn := d.eqn, etaleCoordinatesElimMem := d.etaleCoordinatesElimMem, Δ := d.Δ, hIsWeightedHomogeneousGt_2 := d.hIsWeightedHomogeneousGt_2,
          hMatrixDivisibility := d.hMatrixDivisibility, span := d.span }
      hConeEquiv := Equiv.refl _, hConeEquivFrame := Equiv.refl _, value := value, c := d.c, ofRealPosDef := d.ofRealPosDef, k₁_eq := rfl,
      cardBoundBGt := ?_, ρ := (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g).toRingHom,
      hRingHomEqCone := rfl, hInlEqAlgebraMap := fun a => aeval_X _ _, hConeEqAlgebraMap := d.hAevalEqAlgebraMap, D := d.D, isWeightedHomogeneousCone_2 := d.isWeightedHomogeneousCone_2,
      hAlgebraMapIdentity := d.hAevalEqAlgebraMap_2, root := X (Sum.inr P.root), rootIsWeightedHomogeneous := ?_,
      hRootEqAlgebraMap := (aeval_X _ _).trans P.generalPosition,
      r := d.r, ch := d.ch, isWeightedHomogeneousCone := d.isWeightedHomogeneousCone, integerInProof_7 := ?_,
      hConeNotMem := fun k => (hNeInProof _).2 (d.hAevalNeZero_2 k),
      mvPolynomialCone := fun F hF => P.totalDegreeEqAeval_3 hF, powMemI := ?_,
      mvPolynomialCone_2 := fun G d hG => P.aevalCardCarrier_2 hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, hValuePos_11 := hMulPosIdentity_2, smooth := hsmooth,
      existsMatrixElim := fun N hN k => idealEqTop_7 _ (hIdealMembership_4 N hN k),
      submoduleEqTop_4 := fun N hN k => idealEqTop_7 _ (hIdealMembership_3 N hN k), partDerivative := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monicInProof_3 := Polynomial.cyclotomic.monic _ _,
      hPolynomialMemCone := ?_, primeCastRingHom := fun p hp coprimeCard => (d.fibre p hp fun h => coprimeCard (h.trans hNatAbsEqDvdMulLeft)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, hConeNotMem_2 := ?_, xMemIdeal := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.addLtCard.1, hd.addLtCard.2.1, hd.addLtCard.2.2.1, (Fintype.card_fin d.m).trans_le hd.addLtCard.2.2.2.1,
      hd.addLtCard.2.2.2.2⟩, hd.formsImpl, hd.valuationConditionIff⟩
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
    have hAlgebraMapCoeff : ∀ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (d.W f) =
        d.c * genFinsuppMembership M τ f := fun f => by
      rw [hvImpl (d.W f) ((d.c : subalgebraOpens g) * subalgebraOpens_3 M f) (by rw [map_mul, map_natCast]; exact d.hAevalEqAlgebraMap f),
        map_mul, map_natCast, hJImpl]
    have hDv : ∀ E, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (d.D E) =
        d.c * Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (subalgebraOpens_4 M E) := fun E => by
      rw [hvImpl (d.D E) ((d.c : subalgebraOpens g) * subalgebraOpens_4 M E) (by rw [map_mul, map_natCast]; exact d.hAevalEqAlgebraMap_2 E),
        map_mul, map_natCast]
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
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.ofRealPosDef.ne'
    change (∀ G ∈ P.idealIdentity_3, aeval (Sum.elim (expInProof M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (expInProof M τ) fun y => value y τ) (d.W f) = d.c * genFinsuppMembership M τ f
    refine ⟨hI, ?_, ⟨f, by rw [hAlgebraMapCoeff]; exact mul_ne_zero hc' hf⟩, hAlgebraMapCoeff⟩
    obtain ⟨hKeyIdentity_3, hMulLeCard⟩ := d.sMembership_2 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra hallImpl
    push Not at hallImpl
    let ψ : MvPolynomial P.CardCarrier ℤ →+* ℂ :=
      (aeval (Sum.elim (expInProof M τ) fun y => value y τ) : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.idealIdentity_3 ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact hallImpl α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.hMulMemIdealIdentity hKeyIdentity_3 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (expInProof M τ) fun y => value y τ) (C d.a * (d.ch hKeyIdentity_3 * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, hvImpl _ _ hMulLeCard, hT, hDv, hAlgebraMapCoeff] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.hRootEqZero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.CardCarrier)
  · intro k
    obtain ⟨n, hn, e⟩ := d.integerInProof_7 k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [subalgebraOpens_6, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.integerInProof_7 k
    obtain ⟨hx, hxi⟩ := P.aevalMemIsIntegral G
    obtain ⟨m', hm'⟩ := algebraMapMembership_14 hfin htrImpl hradImpl hn hx hxi
    obtain ⟨F, hF, hSubIdentity_3⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.cardCarrier G * aeval P.cardCarrier (d.ch k) ^ m' = _
    rw [e, ← hSubIdentity_3]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.idealIdentity_3 at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.idealIdentity_3
    · have h0 : (0 : P.adjoinRootMaximalIdeal) ∈ Submonoid.powers (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have hAevalDistinct_9 : aeval P.cardCarrier (d.ch k) ≠ 0 := fun h =>
        ht ((P.idealIffAeval _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.idealIdentity_3 := by
        by_contra hallImpl
        push Not at hallImpl
        obtain ⟨n, hn⟩ := hIdealMembership_3 N hN k
        have hIdealEqBot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.idealIdentity_3 (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (hallImpl E))
        rw [hIdealEqBot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.idealIffAeval, map_pow] at hn
        exact ht ((P.idealIffAeval _).2 (pow_eq_zero_iff'.1 hn).1)
      have hIdealIdentityNotMem : C d.a * (d.ch k * d.D E * d.W f) ∉ P.idealIdentity_3 := by
        rw [hNeInProof, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hAevalDistinct_9 ((hNeInProof _).1 hE)) ((hNeInProof _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (FractionRingSubalgebraOpensCarrier g) := charZero_of_injective_algebraMap (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact algebraMapGt_21 P d.W d.hAevalEqAlgebraMap
        (fun p : Frame g M × (Fin g → CharZeroDerivationRankGermData g M) =>
          Ideal.Quotient.mk P.idealIdentity_3 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (hIdealMembership_2 N hN k) f hf hIdealIdentityNotMem (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.CardCarrier ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.idealIdentity_3
    rw [P.idealIffAeval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.generalPosition, Polynomial.aeval_algebraMap_apply, polynomialEqZero_13 hM, map_zero]
  · intro p hp coprimeCard kkImpl _ _ ω hω
    exact (d.fibre p hp fun h => coprimeCard (h.trans hNatAbsEqDvdMulLeft)).2 kkImpl ω hω
  · intro α
    exact ⟨(d.chartImpl α).1, (d.chartImpl α).2.1, (d.chartImpl α).2.2, (d.hChartNotMemIdealIdentity α).1, (d.hChartNotMemIdealIdentity α).2.1,
      (dvd_mul_left _ _).trans (d.hChartNotMemIdealIdentity α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.hMulMemIdealIdentity k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (AlgebraicIndependentFamCondition S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (fractionRingSubalgebraOpens g) (aeval_X P.cardCarrier l)
    · rfl

end Arithmetic.AbelianHeights.SizedThetaPresentations
