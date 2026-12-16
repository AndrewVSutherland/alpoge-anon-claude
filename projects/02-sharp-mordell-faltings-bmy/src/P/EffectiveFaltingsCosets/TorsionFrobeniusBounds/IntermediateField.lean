module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ElimAlgOfSize

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm LogForms

variable (S : UltrafilterTendstoTendstoCharZero) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def intermediateFieldInProof_126 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem intermediateFieldIffIsAlgebraic_4 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ intermediateFieldInProof_126 S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem isAlgebraicIntermediateField_15 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (hvImpl : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (hvImpl.option_iff_transcendental x).2 hx
  have h2 := (UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S (L := Ω) _).2 h1
  exact ((((UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S (L := Ω) v).2 hvImpl).option_iff_transcendental x).1 h2) h

theorem polynomialMemO {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem aevalIdentity_89 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (CharZeroMvPolynomialCondition.aevalIdentity_21 f.toIntAlgHom x p).symm

theorem optionEquivLeftEqPolynomial_8 {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem isFiniteMeasureEqStep {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (errInProof_16 : MvPolynomialTotalDegreeCondition_14 G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) (δ : S.G.Point L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (pointSubmodule : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData pointSubmodule) (hxo : pointSubmodule finiteIndexInProof_14 = 1)
    (pointSubmodule_4 : MvPolynomialAevalCondition_3 S.E ζ pointSubmodule) (pointSubmodule_5 : MvPolynomialAevalCondition_3 S.E pointSubmodule ζ) (hTInclusion : t ⊆ T₀)
    (hviImpl : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.Point C)
      (toSubringInProof : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.SrcCompatAevalIffTgtData toSubringInProof ∧ toSubringInProof finiteIndexInProof_14 = 1 ∧ (∀ l, NatDegreeBoundedDegreeCondition (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval pointSubmodule).toRingHom (algebraMap C Ω (toSubringInProof l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (toSubringInProof '' ↑(T₀ \ t))) (toSubringInProof l)) ∧
      δ.Specialises S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := hZImpl.1
  have hZModEqSubgroup := hZImpl.2.1
  have hAlgebraicIndependentGt := hZImpl.2.2.1
  have hbc := hδ.1
  have tendstoInProof_16 := hδ.2.1
  have hrgImpl : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H hH0 boundedDegree_138 cardFinset using hZImpl.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have hMvPolynomialDistinct_3 : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => hH0 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have hBoundedDegreeIdentity_22 : ∀ l, Bounded g (lead l) := fun l => (boundedDegree_138 l).optionEquivLeftEqCoeff _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have hAevalDistinct_20 : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := aevalNeZero_31 hAlgebraicIndependentGt (hMvPolynomialDistinct_3 l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => pointSubmodule s
  have hxi : AlgebraicIndependent S.E u₀ := hviImpl.comp Sum.inl Sum.inl_injective
  have hAlgebraicIndependentIdentity_9 : AlgebraicIndependent ℚ u₀ := (UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S u₀).1 hxi
  have hxs : ∀ l, AlgOfSize g u₀ (pointSubmodule l) := fun l => by
    refine ⟨H l, hH0 l, boundedDegree_138 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := pointSubmodule_4 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact cardFinset l)
    rw [aeval_map_algebraMap, aeval_rename, ← e pointSubmodule] at h1
    exact h1
  let subringMvPolynomial_2 : IntermediateField S.E Ω := intermediateFieldInProof_126 S u₀
  haveI hDetNeZero : IsScalarTower S.k subringMvPolynomial_2 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, pointSubmodule l ∈ subringMvPolynomial_2 := fun l => (intermediateFieldIffIsAlgebraic_4 S u₀ _).2 (isAlgebraicIntermediateField hAlgebraicIndependentIdentity_9 (hxs l))
  let u : T₀ → subringMvPolynomial_2 := fun s => ⟨pointSubmodule s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have hAlgebraicIndependentIdentity_17 : AlgebraicIndependent ℚ y := (UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S y).1 hyi
  obtain ⟨hLocIdentity_2, constantCoeffEqAdd, mvPolynomialBound_2, hAlgOfSizeIdentity_20⟩ := elimAlgOfSize S hG hT hS Z finiteIndexInProof_14 ζ T₀ hZImpl δ o b T hδ i₀ i₁ pointSubmodule hxh hxo hAlgebraicIndependentIdentity_17
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap subringMvPolynomial_2 Ω (u s)) tt
  have hValuationLtOne_3 : AlgebraicIndependent ℚ v := (UltrafilterTendstoTendstoCharZero.algebraicIndependentIff S v).1 hviImpl
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have isPreconnectedInProof_12 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.powBoundInProof_7 g
    have h2 := hG.bLePow 2 g
    have := hG.mulLeMax (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.powLeSize (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, AlgOfSize (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact mvPolynomialBound_2 s
    · exact hLocIdentity_2 s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact polynomialMemO (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have heightLeFinrank : ∀ j, AlgOfSize (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact algOfSize_28 hT.1.2.2.1 hAlgebraicIndependentIdentity_17 hσ hτ hvs (hLocIdentity_2 l) (isAlgebraicIntermediateField_15 S hValuationLtOne_3 (hwa (.inl l)))
    · exact algOfSize_28 hT.1.2.2.1 hAlgebraicIndependentIdentity_17 hσ hτ hvs (constantCoeffEqAdd l) (isAlgebraicIntermediateField_15 S hValuationLtOne_3 (hwa (.inr (.inl l))))
    · exact algOfSize_28 hT.1.2.2.1 hAlgebraicIndependentIdentity_17 hσ hτ hvs (hAlgOfSizeIdentity_20 (lead l) (hBoundedDegreeIdentity_22 l) (hAevalDistinct_20 l))
        (isAlgebraicIntermediateField_15 S hValuationLtOne_3 (hwa (.inr (.inr l))))
  have hCard : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.valuationStrictBound_2 (G^[4] g)
    omega
  have hclos : ∀ z, z ∈ (algebraMap subringMvPolynomial_2 Ω).range ↔ IsAlgebraic (gen fun i => algebraMap subringMvPolynomial_2 Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (intermediateFieldIffIsAlgebraic_4 S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (intermediateFieldIffIsAlgebraic_4 S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, hSubmoduleIdentity_13, hspecInProof⟩ := errInProof_16 (G (G^[4] g)) Ω subringMvPolynomial_2 T₀ t _ u tt w hCard hValuationLtOne_3 hclos heightLeFinrank
  obtain ⟨c, hcle, hc0⟩ := evalNeZero ha0
  obtain ⟨w', hAlgebraicClosure_13, hspec⟩ := hspecInProof (G (G (G^[4] g))) c (hG.valuationStrictBound_2 _).le (fun i => (hcle i).trans hSubmoduleIdentity_13) hc0
  let mapDomainEqDegree : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let hAlgebraMapIdentity_31 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap subringMvPolynomial_2 Ω (Sum.elim (fun i => (c i : subringMvPolynomial_2)) w' j)
  have hspec' : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) subringMvPolynomial_2, aeval mapDomainEqDegree q = 0 → aeval hAlgebraMapIdentity_31 q = 0 := by
    intro q hq
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom subringMvPolynomial_2 subringMvPolynomial_2 Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := subringMvPolynomial_2) mapDomainEqDegree hAlgebraMapIdentity_31 hspec'
  let A : Subalgebra subringMvPolynomial_2 Ω :=
    (aeval mapDomainEqDegree : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) subringMvPolynomial_2 →ₐ[subringMvPolynomial_2] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨mapDomainEqDegree j, X j, aeval_X mapDomainEqDegree j⟩
  let hBoundedDegreeIdentity_2 : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let isFractionRingLift : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have hiE : Function.Injective hBoundedDegreeIdentity_2 := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let commuteInProof_58 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let evalIdentity : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let toSubringInProof : Fin (S.r + 1) → subringMvPolynomial_2 := fun l => w' (.inl l)
  have hCardEqMulLeMul : ∀ l, φ (commuteInProof_58 l) = algebraMap subringMvPolynomial_2 Ω (toSubringInProof l) := fun l => hφ _
  have hCommRingCatIdentity : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (CharZeroMvPolynomialCondition.aevalIdentity_21 (isFractionRingLift.restrictScalars S.k) e p).symm
  have hMvPolynomial_24 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (CharZeroMvPolynomialCondition.aevalIdentity_21 (hBoundedDegreeIdentity_2.restrictScalars S.k) e p).symm
  have hAevalEqSubtype : ∀ i, aeval commuteInProof_58 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [hMvPolynomial_24]
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have hAevalEqSubtype_2 : ∀ i, aeval evalIdentity (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [hMvPolynomial_24]
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have sqrtInProof_22 : ∀ i, aeval toSubringInProof (S.ρ i) = 0 := fun i => by
    apply (algebraMap subringMvPolynomial_2 Ω).injective
    rw [map_zero]
    refine (CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.k subringMvPolynomial_2 Ω) toSubringInProof (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k subringMvPolynomial_2 Ω (toSubringInProof l)) = fun l => φ (commuteInProof_58 l) :=
      funext fun l => (hCardEqMulLeMul l).symm
    rw [e, ← hCommRingCatIdentity, hAevalEqSubtype i, map_zero]
  have hSubtypeIdentity_18 : commuteInProof_58 finiteIndexInProof_14 = 1 := Subtype.ext (by show i₀ (ζ finiteIndexInProof_14) = 1; rw [hZc.2.1, map_one])
  have hToSubringEqOne : toSubringInProof finiteIndexInProof_14 = 1 := (algebraMap subringMvPolynomial_2 Ω).injective (by rw [← hCardEqMulLeMul, hSubtypeIdentity_18, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.Point subringMvPolynomial_2, κ.SrcCompatAevalIffTgtData toSubringInProof :=
    Point.existsPoint S.homogeneous sqrtInProof_22 ⟨finiteIndexInProof_14, hZc.1, by rw [hToSubringEqOne]; exact one_ne_zero⟩
  have hEvalIdentityEqSubtype : evalIdentity o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨hSep_3, hPointEvalIdentity⟩ : ∃ p : S.G.Point Ω, p.SrcCompatAevalIffTgtData fun l => φ (evalIdentity l) :=
    Point.existsPoint S.homogeneous (fun i => by rw [← hCommRingCatIdentity, hAevalEqSubtype_2 i, map_zero])
      ⟨o, hbc.1, by show φ (evalIdentity o) ≠ 0; rw [hEvalIdentityEqSubtype, map_one]; exact one_ne_zero⟩
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell hBoundedDegreeIdentity_2 hiE isFractionRingLift
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).SrcCompatAevalIffTgtData fun l => hBoundedDegreeIdentity_2 (commuteInProof_58 l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hZModEqSubgroup
  have hLe_2 : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData fun l => hBoundedDegreeIdentity_2 (evalIdentity l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ tendstoInProof_16
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k subringMvPolynomial_2 Ω) κ).SrcCompatAevalIffTgtData fun l => isFractionRingLift (commuteInProof_58 l) := by
    have e : (fun l => isFractionRingLift (commuteInProof_58 l)) = fun l => IsScalarTower.toAlgHom S.k subringMvPolynomial_2 Ω (toSubringInProof l) := funext hCardEqMulLeMul
    rw [e]
    exact S.G.pointGtHIdentityGt S.homogeneous _ hκ
  have h1 := J.add_mem ((hJImpl _ _).2 ⟨commuteInProof_58, hZ', hka⟩) ((hJImpl _ _).2 ⟨evalIdentity, hLe_2, hPointEvalIdentity⟩)
  obtain ⟨z₂, hz₂, hHomogeneous_21⟩ := (hJImpl _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap subringMvPolynomial_2 A ⟨pointSubmodule l, hxC l⟩
  have hAlgebraMapIdentity_36 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData fun l => hBoundedDegreeIdentity_2 (z₃ l) := hxh
  have hHomogeneousRestrictScalars_2 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData fun l => isFractionRingLift (z₃ l) := by
    have e : (fun l => isFractionRingLift (z₃ l)) = pointSubmodule := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := pIdentity_38 (hBoundedDegreeIdentity_2.restrictScalars S.k) hiE (isFractionRingLift.restrictScalars S.k) z₂ z₃ hz₂ hAlgebraMapIdentity_36 hHomogeneous_21 hHomogeneousRestrictScalars_2
  have zeroLeCardDistinct : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), toSubringInProof s = (c ⟨s, hs⟩ : subringMvPolynomial_2) := fun s hs => by
    apply (algebraMap subringMvPolynomial_2 Ω).injective
    rw [← hCardEqMulLeMul]
    have e : commuteInProof_58 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have hAevalIdentity_57 : ∀ l, aeval (fun o : Option T₀ => o.elim (commuteInProof_58 l) fun s : T₀ => commuteInProof_58 s) (H l) = 0 := fun l => by
    apply hiE
    rw [map_zero]
    refine (aevalIdentity_89 hBoundedDegreeIdentity_2.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => hBoundedDegreeIdentity_2.toRingHom (o.elim (commuteInProof_58 l) fun s : T₀ => commuteInProof_58 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← aevalIdentity_89, cardFinset l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (toSubringInProof '' ↑(T₀ \ t))) (toSubringInProof l) := by
    intro l
    refine isAlgebraicIntermediateField_6 _ (fun s : T₀ => toSubringInProof s) (fun s => ?_) (toSubringInProof l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [zeroLeCardDistinct s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap subringMvPolynomial_2 Ω).injective
      rw [map_zero, aevalIdentity_89]
      have e : (fun o : Option T₀ => algebraMap subringMvPolynomial_2 Ω (o.elim (toSubringInProof l) fun s : T₀ => toSubringInProof s)) =
          fun o => φ.toRingHom (o.elim (commuteInProof_58 l) fun s : T₀ => commuteInProof_58 s) := by
        funext o
        cases o <;> simp [hCardEqMulLeMul]
      rw [e, ← aevalIdentity_89, hAevalIdentity_57 l, map_zero]
    · intro h0
      have hvImpl : aeval (fun s : T₀ => commuteInProof_58 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply hiE
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (hAevalDistinct_20 l))
        congr 1
        exact (aevalIdentity_89 hBoundedDegreeIdentity_2.toRingHom _ _)
      have h2 := congrArg φ hvImpl
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => commuteInProof_58 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => commuteInProof_58 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => commuteInProof_58 s) (lead l)) from rfl,
          aevalIdentity_89]
        have e : (fun s : T₀ => φ.toRingHom (commuteInProof_58 s)) = fun s : T₀ => algebraMap subringMvPolynomial_2 Ω (toSubringInProof s) :=
          funext fun s => hCardEqMulLeMul s
        rw [e, ← aevalIdentity_89, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' hValuePos_6 hBoundedDegreeIdentity_7 inlInProof_62 using fun l => hAlgebraicClosure_13 (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.powLeSize (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, NatDegreeBoundedDegreeCondition (G^[40] g) (R l) := fun l => by
    have hb := (hBoundedDegreeIdentity_7 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.optionEquivLeftEqCoeff k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have lastInProof_6 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have hAlgebraMapNeZero : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => hValuePos_6 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, optionEquivLeftEqPolynomial_8]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact aevalNeZero_31 hAlgebraicIndependentGt hAlgebraMapNeZero
  have hR : ∀ l, (R l).eval₂ (aeval pointSubmodule).toRingHom (algebraMap subringMvPolynomial_2 Ω (toSubringInProof l)) = 0 := fun l => by
    simp only [R]
    rw [optionEquivLeftEqAeval_4, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap subringMvPolynomial_2 Ω (toSubringInProof l)) pointSubmodule) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap subringMvPolynomial_2 Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← aevalIdentity_89, inlInProof_62 l, map_zero]
  have hδδ' : δ.Specialises S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (Point.aevalEqZero_5 tendstoInProof_16 (S.G.pointGtHIdentityGt S.homogeneous _ tendstoInProof_16) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 i₁ b q).trans (by rw [hq, map_zero])
  have hPointIdentity_6 := Point.specialisesInProof hBoundedDegreeIdentity_2 hiE isFractionRingLift evalIdentity hLe_2 hPointEvalIdentity
  refine ⟨subringMvPolynomial_2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hDetNeZero, κ, toSubringInProof,
    R, hκ, hToSubringEqOne, hRb, lastInProof_6, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans hPointIdentity_6

end Corollaries.LogCotangent.GConditionCondition
