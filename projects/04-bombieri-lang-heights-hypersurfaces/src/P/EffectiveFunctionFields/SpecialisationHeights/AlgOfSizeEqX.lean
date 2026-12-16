import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone.MapRootsLeCardRootsMapEqNatDegreeTheory
open MvPolynomial Module Arithmetic.V.EffectiveForm TupleHeightInequality

private theorem mvPolynomialIdentity_7 {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def polynomialInProof_73 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem polynomialEqAeval_29 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (polynomialInProof_73 H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [polynomialInProof_73, ← Polynomial.coe_evalRingHom, mvPolynomialIdentity_7]
  congr 2
  funext o
  cases o <;> simp

private theorem polynomialIdentity_113 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (polynomialInProof_73 H u).map f = polynomialInProof_73 H (f ∘ u) := by
  rw [polynomialInProof_73, ← Polynomial.coe_mapRingHom, mvPolynomialIdentity_7]
  congr 2
  funext o
  cases o <;> simp

private theorem polynomialEqOptionEquivLeft {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : polynomialInProof_73 H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, mvPolynomialIdentity_7]
  unfold polynomialInProof_73
  congr 2
  funext o
  cases o <;> simp

private theorem polynomialNeZero_31 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    polynomialInProof_73 H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((polynomialEqOptionEquivLeft H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem algOfSizeIff_2 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : AlgOfSize g (f ∘ y) (f x) ↔ AlgOfSize g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize Exceptional
  simp only [he, ← mvPolynomialIdentity_7, map_eq_zero_iff f hf]

private theorem algOfSize_3 {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem intermediateFieldEqTop_7 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem algOfSizeEqX (G : ℕ → ℕ) (hC : CharZeroAlgebraicIndependent G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, AlgOfSize s τ (w i)) ∧
        (∀ a, AlgOfSize s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), AlgOfSize s (ρ ∘ τ) x → ∃ a, AlgOfSize s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let algebraMapFractionRing : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have hIsTranscendenceBasisIdentity_2 : IsTranscendenceBasis ℚ algebraMapFractionRing :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let indepInProof_58 : FieldCharZeroCharZeroQuotData := { K := Ω, τ := Fin n, y := algebraMapFractionRing, indep := hIsTranscendenceBasisIdentity_2.1 }
  have hFinrankIdentity_20 : {f : Ω | AlgOfSize s algebraMapFractionRing f}.Finite := (hC indepInProof_58 s (by simpa [indepInProof_58] using hns)).1
  set W : Set Ω := {f : Ω | AlgOfSize s algebraMapFractionRing f} with hW
  let FractionRingMvPolynomialCarrier : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have hLe_10 : ∀ l, algebraMapFractionRing l ∈ W := fun l => algOfSize_3 algebraMapFractionRing l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → FractionRingMvPolynomialCarrier := fun l => ⟨algebraMapFractionRing l, IntermediateField.subset_adjoin ℚ W (hLe_10 l)⟩
  have hinj : Function.Injective (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω) := FractionRingMvPolynomialCarrier.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp FractionRingMvPolynomialCarrier.val FractionRingMvPolynomialCarrier.val.injective hIsTranscendenceBasisIdentity_2
  have hsize : ∀ a : FractionRingMvPolynomialCarrier, AlgOfSize s τ a ↔ (a : Ω) ∈ W := fun a =>
    (algOfSizeIff_2 (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ FractionRingMvPolynomialCarrier).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, hFinrankIdentity_20.preimage Subtype.val_injective.injOn, intermediateFieldEqTop_7 W⟩
  let matrixInProof_135 : FieldCharZeroCharZeroQuotData := { K := FractionRingMvPolynomialCarrier, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨hAlgebraMapNeNeEq, hMatrix_48⟩ := hC matrixInProof_135 s (by simpa [matrixInProof_135] using hns)
  set weierstrassCurve_30 : Set FractionRingMvPolynomialCarrier := {f : FractionRingMvPolynomialCarrier | AlgOfSize s τ f} with algOfSize_109
  have hSubtypeIdentity_17 : weierstrassCurve_30 = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := hAlgebraMapNeNeEq.toFinset
  refine ⟨FractionRingMvPolynomialCarrier, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : FractionRingMvPolynomialCarrier), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hAlgebraMapNeNeEq]; exact hMatrix_48
  · intro i
    exact (hAlgebraMapNeNeEq.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, hAlgebraMapNeNeEq.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : FractionRingMvPolynomialCarrier)) = Subtype.val ⁻¹' W := by
      rw [← hSubtypeIdentity_17]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (hAlgebraMapNeNeEq.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, hAlgebraMapNeNeEq.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact intermediateFieldEqTop_7 W
  · intro L _ ρ x hx
    obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
    have hp0 : polynomialInProof_73 H τ ≠ 0 := polynomialNeZero_31 H τ hbasis.1 hH0
    have hRangeEqBy_20 : ∀ y ∈ ((polynomialInProof_73 H τ).map (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω)).roots, y ∈ (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, polynomialIdentity_113, polynomialEqAeval_29] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, hH0, boundedDegree_138, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (polynomialInProof_73 H τ).roots = (polynomialInProof_73 H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω)) hinj (polynomialInProof_73 H τ)
      rw [Multiset.filter_eq_self.2 hRangeEqBy_20] at h1
      rw [← Multiset.card_map (FractionRingMvPolynomialCarrier.val : FractionRingMvPolynomialCarrier →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have kInProof : (polynomialInProof_73 H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (polynomialInProof_73 H τ).roots.map ρ = ((polynomialInProof_73 H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le kInProof) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((polynomialInProof_73 H τ).map ρ).roots := by
      rw [Polynomial.mem_roots kInProof, Polynomial.IsRoot, polynomialIdentity_113, polynomialEqAeval_29]
      exact hAevalIdentity_5
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, hH0, boundedDegree_138, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, polynomialEqAeval_29] at ha
    exact ha

end Arithmetic.MilnorWood.Cone.MapRootsLeCardRootsMapEqNatDegreeTheory
