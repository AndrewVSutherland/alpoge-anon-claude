import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace EqOfSubsetOfCardLeHimageTheory

open MvPolynomial

def mvPolynomialInProof_990 {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ finitePlaceEqFinrank a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem mvPolynomialIdentity_425 {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    finsuppEqAdd a b c = mvPolynomialInProof_990 a b c := rfl

theorem mvPolynomialIdentity_654 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (mvPolynomialInProof_990 a b c) = mvPolynomialInProof_990 a b (fun p => φ (c p)) := by
  simp [mvPolynomialInProof_990, map_sum]

theorem mvPolynomialIdentity_370 {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ finitePlaceEqFinrank a b, c p = c' p) : mvPolynomialInProof_990 a b c = mvPolynomialInProof_990 a b c' := by
  unfold mvPolynomialInProof_990
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem evalIdentity_141 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def mvPolynomialInProof_714 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem mvPolynomialIdentity_486 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (mvPolynomialInProof_714 P o) = mvPolynomialInProof_714 (map φ P) o := by
  cases o <;> simp [mvPolynomialInProof_714, pderiv_map]

theorem evalIff_52 {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    MvPolynomialEvalCondition_17 f p ↔ ∀ o, eval p (mvPolynomialInProof_714 f o) = 0 := by
  simp [MvPolynomialEvalCondition_17, Option.forall, mvPolynomialInProof_714]


theorem hcardInfiniteMap (hPG : PlaceCoprimeCondition) {k F : Type} [Field k] [Field F] [Algebra k F]
    [IrreducibleSubmoduleCondition k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : PlaceImpl k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : CoeffConditionCondition F a b c x y P) :
    {p : Fin 2 → k | MvPolynomialEvalCondition_17 (finsuppEqAdd a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem isAlgebraicInProof_91 (hSub : CharZeroIntermediateFieldCondition_25) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | MvPolynomialEvalCondition_17 f p}.Finite) {p : Fin 2 → Ω} (hp : MvPolynomialEvalCondition_17 f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (evalIff_52 _ _).2 fun o => ?_
    have h1 := evalIdentity_141 (σ : Ω →+* Ω) s (mvPolynomialInProof_714 f o)
    rw [(evalIff_52 _ _).1 hs o, map_zero, mvPolynomialIdentity_486, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have hHimage : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (hHimage σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have hAevalGtElim : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => hAevalGtElim (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem isAlgebraicInProof_90 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have locInProof_63 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, locInProof_63 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, hq0Impl, hIsAlgebraic_2⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 hq0Impl, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hIsAlgebraic_2
  exact hA.restrictScalars (R := E)

abbrev PlaceCarrier (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(finitePlaceEqFinrank a b) ⊕ (↥Z × Fin 2)

abbrev ModelTranscendentalCondition (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def mvPolynomialInProof_230 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (PlaceCarrier a b Z) ℂ :=
  if h : p ∈ finitePlaceEqFinrank a b then X (Sum.inl ⟨p, h⟩) else 0

def kerEqIdeal (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : ModelTranscendentalCondition Z) : MvPolynomial (PlaceCarrier a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (mvPolynomialInProof_714 (mvPolynomialInProof_990 a b (mvPolynomialInProof_230 a b Z)) l.2)

def baseInProof_12 (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : PlaceCarrier a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun existsEqNegOfNatSmul => existsEqNegOfNatSmul.1.1 existsEqNegOfNatSmul.2)

theorem evalIdentity_339 {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (PlaceCarrier a b Z) ℂ →+* S) (l : ModelTranscendentalCondition Z) :
    φ (kerEqIdeal a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (mvPolynomialInProof_714 (mvPolynomialInProof_990 a b fun p => φ (mvPolynomialInProof_230 a b Z p)) l.2) := by
  rw [kerEqIdeal, evalIdentity_141, mvPolynomialIdentity_486, mvPolynomialIdentity_654]

theorem kMembership_8 {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ finitePlaceEqFinrank a b := by
  simp [finitePlaceEqFinrank]
  omega

end EqOfSubsetOfCardLeHimageTheory

open EqOfSubsetOfCardLeHimageTheory MvPolynomial in
theorem hpreimageSubHcard : ArithmeticSubringConditionCondition_4 := by
  classical
  intro hpreimageSub_4 hpreimageSub_8 hpreimageSub hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, hZImpl, hHcard_7⟩ := hpreimageSub_4 a b ha hb hab
  obtain ⟨Z', hHimage_2, hHimage_3⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (baseInProof_12 a b c₀ Z') (kerEqIdeal a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (evalIff_52 _ _).1 (hHcard_7 z (hHimage_2 z.2)) o
    rw [evalIdentity_339, mvPolynomialIdentity_370 a b (c' := c₀) fun p hp => by
      simp [mvPolynomialInProof_230, hp, baseInProof_12]]
    simp only [eval_X, baseInProof_12, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, htrImpl, hRangeEqBy_3⟩ :=
    hpreimageSub_8 (PlaceCarrier a b Z') (ModelTranscendentalCondition Z') (kerEqIdeal a b Z') (baseInProof_12 a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ finitePlaceEqFinrank a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (mvPolynomialInProof_230 a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ finitePlaceEqFinrank a b <;> simp [mvPolynomialInProof_230, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have hsingImpl : ∀ z, MvPolynomialEvalCondition_17 (finsuppEqAdd a b c) (q z) := by
    intro z
    refine (evalIff_52 _ _).2 fun o => ?_
    have h1 := evalIdentity_339 (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [baseInProof_12, sub_eq_zero] using h1
  have hcneImpl : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), kMembership_8 ha⟩)) (by simpa [c, kMembership_8 ha] using h0)
    exact hc₀ (by simpa [baseInProof_12] using h1)
  obtain ⟨F, _, _, _, algebraMapIdentity_13, fractionRingSubring, P, hP⟩ := hpreimageSub Ω a b c ha hb hab hcneImpl
  have hsmoothInProof := hPG Ω F a b c algebraMapIdentity_13 fractionRingSubring P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact hsingImpl z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at hsmoothInProof
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at hRangeEqBy_3
  set E := IntermediateField.adjoin ℂ (c '' finitePlaceEqFinrank a b)
  have hMulLeJ : ∀ p ∈ finitePlaceEqFinrank a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := hcardInfiniteMap hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, hMulLeJ j.1 j.2⟩ : E)
    · refine isAlgebraicInProof_91 hSub E (finsuppEqAdd a b c) (fun σ hσ => ?_) hfin (hsingImpl z) i
      rw [mvPolynomialIdentity_425, mvPolynomialIdentity_654]
      exact mvPolynomialIdentity_370 a b fun p hp => hσ _ (hMulLeJ p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, algebraMapIdentity_13, fractionRingSubring,
    P, s, hP, ?_, htrImpl, ?_, isAlgebraicInProof_90 E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end Arithmetic.FunctionFieldCurves.FieldOfModuli
