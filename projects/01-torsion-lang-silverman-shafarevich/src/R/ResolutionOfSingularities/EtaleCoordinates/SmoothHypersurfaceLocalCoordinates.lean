import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def shiftIndex (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def subschemeInProof (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem injectiveShiftIndex {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (shiftIndex f) := by
  intro i i' hii
  simp only [shiftIndex] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem injectiveInProof_237 : Function.Injective subschemeInProof := by
  intro i i' hii
  simp only [subschemeInProof] at hii
  split_ifs at hii <;> omega

private theorem injectiveIdentity_12 {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, hHfinj⟩ := ih
      refine ⟨shiftIndex f, injectiveShiftIndex hfinj, ?_⟩
      intro i
      simp only [shiftIndex]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using hHfinj j
  | swap _u _v _t =>
      refine ⟨subschemeInProof, injectiveInProof_237, ?_⟩
      intro i
      simp only [subschemeInProof]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans subschemeInProof_2 subschemeInProof_8 ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem inStrictNormalCrossingPositionAt (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : InStrictNormalCrossingPositionAt p E x) : InStrictNormalCrossingPositionAt p E' x := by
  obtain ⟨f, hfinj, hHfinj⟩ := injectiveIdentity_12 h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.exists_etaleChart
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := hHfinj i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have hkeyImpl : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := hHfinj i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine inStrictNormalCrossingPositionAt_of_exists_etaleChart ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti htjImpl
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti htjImpl)
  · intro i hi ha
    rw [hkeyImpl i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [hkeyImpl i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem inStrictNormalCrossingPosition_2 (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : InStrictNormalCrossingPosition p E) : InStrictNormalCrossingPosition p E' := by
  obtain ⟨hsmImpl, hpos⟩ := (inStrictNormalCrossingPosition_iff p E).mp hE
  exact (inStrictNormalCrossingPosition_iff p E').mpr
    ⟨fun D hD => hsmImpl D (h.mem_iff.mpr hD), fun x => inStrictNormalCrossingPositionAt p h x (hpos x)⟩

private theorem iIdentity_15 {α : Type*} {l l' : List α} (permInProof_11 : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction permInProof_11 with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, hG0Impl, hMvPolynomialEqZero⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hG0Impl]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hgjImpl := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [hMvPolynomialEqZero j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hG0Impl, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hMvPolynomialEqZero j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases h0Impl : i' = 0
        · rw [h0, h0Impl]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, hG0Impl, hMvPolynomialEqZero j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases h0Impl : i' = 0
        · rw [h0Impl, hG0Impl, hMvPolynomialEqZero j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [hMvPolynomialEqZero j, hMvPolynomialEqZero j'] at he
          have hjj := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b swapInProof_8 =>
    obtain ⟨G, hG0Impl, hG1Impl, hMvPolynomialEqZero⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have liftInProof_38 : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [hG0Impl, hG1Impl]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [hG1Impl, hG0Impl]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [hMvPolynomialEqZero j, hMvPolynomialEqZero j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hG0Impl]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [hG1Impl]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [hMvPolynomialEqZero j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hG0Impl, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [hG1Impl, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [hMvPolynomialEqZero j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← liftInProof_38 i, he, liftInProof_38 i']
  | trans subschemeInProof_3 subschemeInProof_7 ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, hA3⟩ := ih₁
    obtain ⟨g₂, hB1, hB2, frameInProof_3⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (hB2 i hi)
    · exact frameInProof_3 i i' hi hi' (hA3 (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem hasStrictNormalCrossingsWith_4 (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hZImpl : HasStrictNormalCrossingsWith p Z E) : HasStrictNormalCrossingsWith p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := iIdentity_15 h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hZImpl x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti htjImpl
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti htjImpl)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem ker_ideal_eq_ker_appLE {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem ker_appLE_congr {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem subschemeEqIdeal (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩) := by
  have hqcZ : QuasiCompact Z.subschemeι := inferInstance
  have hqcf : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (ker_ideal_eq_ker_appLE (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (ker_appLE_congr (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (ker_ideal_eq_ker_appLE Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem comp_app_applyImpl {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem subschemeEqZero_2 {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have hptImpl : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [hptImpl, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem hLeSubscheme (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [comp_app_applyImpl Z.subschemeι H.subschemeι U.1 x,
    subschemeEqZero_2 H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem subschemeEqIdeal_2 (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleChart p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : restrictIdeal H U = c.coordIdeal {j₀})
    (hZImpl : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.coordImpl '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have hHspan : H.ideal ⟨U, hU⟩ = Ideal.span {c.coordImpl j₀} := by
    rw [c.ideal_eq_span_coord hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := subschemeEqIdeal H Z hU
  rw [hZImpl] at key
  have himgImpl : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coordImpl '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have hmapImpl : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.coordImpl '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coordImpl '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, himgImpl, ← hmapImpl, Ideal.comap_map_of_surjective _ hsurj, hcomap, hHspan,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section ArithmeticRelativeFormCarrier

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem etaleChart_numCoords_eq (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : EtaleChart p U m) (c' : EtaleChart p U m') : m = m' := by
  let instk : Algebra k Γ(X, U) := sectionsAlgebra k p U
  let instc : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let instc' : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have instt : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.isScalarTowerImpl
  have instt' : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.isScalarTowerImpl
  have instfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formallyEtale hU
  have instfe' : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.algebra_formallyEtale hU
  have instnt : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (EtaleCoordinates_3.basisKaehlerImpl k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (EtaleCoordinates_3.basisKaehlerImpl k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end ArithmeticRelativeFormCarrier

section subschemeInProof_5

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem etaleChart_numCoords_add_one_of_hypersurface (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleChart p U n) (j₁ : Fin n)
    (hH : restrictIdeal H U = c.coordIdeal {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : EtaleChart (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have hymemImpl : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, hWmem, hyWImpl, hWleImpl⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens hymemImpl
  have hW : IsAffineOpen W := hWmem
  have hle1 : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans hWleImpl inf_le_left
  have hle2 : W ≤ V := le_trans hWleImpl inf_le_right
  have key := etaleChart_numCoords_eq (H.subschemeι ≫ p) hW y hyWImpl
    ((c.restrictToSubscheme hU H {j₁} hH).restrictImpl hle1) (c'.restrictImpl hle2)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def HasLocalCoordsOnSmoothHypersurface (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : EtaleChart p U n)
      (j₀ : Fin n) (lab : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      restrictIdeal H U = c.coordIdeal {j₀} ∧
      (∀ i, ∀ hi : i < N.length, lab i = none → restrictIdeal (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, lab i = some j →
        restrictIdeal (N[i]'hi) U = c.coordIdeal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        lab i = some j → lab i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, isAffineOpenSubscheme H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j)) ''
              (S : Set (Fin n)))

private theorem comp_presheaf_map_comp_map {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.presheaf_map_eq_of_parallel (g₁ ≫ g₂) g₃]

private theorem appLE_eq_appLE_comp_presheaf_map {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (comp_presheaf_map_comp_map (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem appLEEqTopIso {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.presheaf_map_eq_of_parallel _ _

private theorem appLEIdentity_2 {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [appLE_eq_appLE_comp_presheaf_map V.ι V e1 htop le_top, appLEEqTopIso V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.presheaf_map_eq_of_parallel _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem ofIdealTop_ideal_top {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem appLEIdentity_4 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : EtaleChart q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (affineSpaceFin K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.coordImpl j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [EtaleChart.coord_def]
  exact appLEIdentity_2 U c.map e1 e2 _

private theorem restrictIdeal_eq_coordIdeal_of_ideal_eq_span {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : EtaleChart q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.coordImpl '' (S : Set (Fin m)))) :
    restrictIdeal I U = c.coordIdeal S := by
  have hAaff : IsAffine (affineSpaceFin K m) := inferInstance
  have hcoord : (coordSubspaceIdeal K m S).ideal ⟨⊤, isAffineOpen_top (affineSpaceFin K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [coordSubspaceIdeal_eq_ofIdealTop_span_coord]
    exact ofIdealTop_ideal_top _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have eW : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have eW' : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (affineSpaceFin K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((coordSubspaceIdeal K m S).comap c.map).ideal W
  rw [I.comap_ideal_eq_map_appLE U.ι ⟨U, hU⟩ W eW,
    (coordSubspaceIdeal K m S).comap_ideal_eq_map_appLE c.map
      ⟨⊤, isAffineOpen_top (affineSpaceFin K m)⟩ W eW',
    h, hcoord, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact appLEIdentity_4 c eW eW' j

theorem hasStrictNormalCrossingsWith_5 (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (hdata : HasLocalCoordsOnSmoothHypersurface p H N Z) :
    HasStrictNormalCrossingsWith p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, lab, S, h1, h2, h3, h4, h5⟩ := hdata x hx
  refine ⟨U, hxU, n, c, lab, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti htjImpl
    exact h4 i j hi hj t hti htjImpl
  · exact restrictIdeal_eq_coordIdeal_of_ideal_eq_span c hU _ (insert j₀ S)
      (subschemeEqIdeal_2 p H Z hU c j₀ S h1 h5)

private theorem ideal_ne_top_of_mem_support {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have hkerImpl : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have hmem1Impl : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [hkerImpl, htop]
    exact Submodule.mem_top
  have hzeroImpl : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp hmem1Impl
    rwa [map_one] at h'
  exact one_ne_zero hzeroImpl

private theorem idealEqTop_2 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrictIdeal I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have hVaff : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.comap_ideal_eq_map_appLE V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [appLEEqTopIso V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have honeImpl : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, hfaImpl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp honeImpl
  have ha1Impl : a = 1 := hinj (by rw [hfaImpl, map_one])
  exact ha1Impl ▸ haI

private theorem restrictIdeal_eq_top_of_le {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : restrictIdeal I U = ⊤) : restrictIdeal I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem restrictIdeal_eq_coordIdeal_restrict {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : EtaleChart q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal I U = c.coordIdeal S) :
    restrictIdeal I V = (c.restrictImpl hVU).coordIdeal S := by
  have h' : I.comap U.ι = (coordSubspaceIdeal K m S).comap c.map := by
    rw [← restrictIdealEqComap, h, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal]
  rw [restrictIdealEqComap, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, EtaleChart.restrict_mapImpl,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem mem_span_X_of_mul_X_mem {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, hMvPolynomialEqAlgebraMap, hMvPolynomial_39, hAlgebraMapIdentity_86⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have hXjmem : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, hMvPolynomialEqAlgebraMap]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [hMvPolynomial_39, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hXjmem).symm
      · rw [hAlgebraMapIdentity_86 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, hMvPolynomial_39, zero_mul]
  rw [map_mul, hAlgebraMapIdentity_86 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have hRenameIdentity_3 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, hRenameIdentity_3, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem quotient_span_X_mul_X_cancel {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mem_span_X_of_mul_X_mem hjs (a' - b') h)

private theorem mem_map_of_mul_mem_of_etale {PrImpl A : Type u} [CommRing PrImpl] [CommRing A]
    {f : PrImpl →+* A} (hf : f.Etale) (I : Ideal PrImpl) (w : PrImpl)
    (hw : ∀ a b : PrImpl ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    etale_quotientMap hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let algInstImpl : Algebra (PrImpl ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have instEt : Algebra.Etale (PrImpl ⧸ I) (A ⧸ Ideal.map f I) := hg
  have instFlat : Module.Flat (PrImpl ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (PrImpl ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hregA : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hsmulImpl : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hregA hsmulImpl)

private theorem span_coord_eq_top_of_mem_span {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : EtaleChart q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.coordImpl s ∈ Ideal.span {c.coordImpl j}) :
    Ideal.span {c.coordImpl j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have hmapspan : Ideal.map c.homogeneousLocalizationAway
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.coordImpl j} := by
    rw [Ideal.map_span, Set.image_singleton, c.coordRingHom_X]
  have hjuImpl : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => quotient_span_X_mul_X_cancel hjuImpl a b h
  have hx' : c.homogeneousLocalizationAway (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.homogeneousLocalizationAway
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [hmapspan, c.coordRingHom_X, mul_one]
    exact hmem
  have hfin := mem_map_of_mul_mem_of_etale (c.coordRingHom_etale hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [hmapspan] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem hasStrictNormalCrossingsWith_ker_cons_of_hasLocalCoordsOnSmoothHypersurface [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : InStrictNormalCrossingPosition p (H :: N))
    (hasStrictNormalCrossingsWith_6 : HasStrictNormalCrossingsWith (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (hdata : HasLocalCoordsOnSmoothHypersurface p H N Z) :
    HasStrictNormalCrossingsWith p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, lab, S, h1, h2, h3, h4, h5⟩ := hdata x hx
  obtain ⟨-, hNpos⟩ := (inStrictNormalCrossingPosition_iff p (H :: N)).mp hN
  have hclash : ∀ i : ℕ, i < N.length → lab i ≠ some j₀ := by
    intro i hi hlabi
    obtain ⟨U', hxUImpl, m', c', a', hinjImpl, hnone', hsome'⟩ := (hNpos x).exists_etaleChart
    obtain ⟨V, hVbImpl, hxV, hVleImpl⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, hxUImpl⟩)
    have hV : IsAffineOpen V := hVbImpl
    have hVU : V ≤ U := le_trans hVleImpl inf_le_left
    have hVU' : V ≤ U' := le_trans hVleImpl inf_le_right
    have hEqU : restrictIdeal (N[i]'hi) U = restrictIdeal H U := by
      rw [h3 i hi j₀ hlabi, h1]
    have hEqV : restrictIdeal (N[i]'hi) V = restrictIdeal H V :=
      restrictIdeal_eq_of_le_of_eq hVU hEqU
    have hKneImpl : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      ideal_ne_top_of_mem_support _ hV hxV hx
    have hproper : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := hLeSubscheme H Z ⟨V, hV⟩
      rw [htop] at hle
      exact hKneImpl (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have hleni : i + 1 < (H :: N).length := by simpa using hi
    cases hopImpl : a' 0 with
    | none =>
      have hHtop : restrictIdeal H U' = ⊤ := by simpa using hnone' 0 hlen0 hopImpl
      exact hproper (idealEqTop_2 H hV
        (restrictIdeal_eq_top_of_le H hVU' hHtop))
    | some t₀ =>
      cases hop1Impl : a' (i + 1) with
      | none =>
        have hNtop : restrictIdeal (N[i]'hi) U' = ⊤ := by
          simpa using hnone' (i + 1) hleni hop1Impl
        have hVtop : restrictIdeal (N[i]'hi) V = ⊤ := restrictIdeal_eq_top_of_le _ hVU' hNtop
        rw [hEqV] at hVtop
        exact hproper (idealEqTop_2 H hV hVtop)
      | some t₁ =>
        have hNeInProof : t₀ ≠ t₁ := by
          intro hteqImpl
          have h00Impl := hinjImpl 0 hlen0 (i + 1) hleni t₀ hopImpl (by rw [hop1Impl, hteqImpl])
          exact absurd h00Impl (by omega)
        have hHU' : restrictIdeal H U' = c'.coordIdeal {t₀} := by
          simpa using hsome' 0 hlen0 t₀ hopImpl
        have hNU' : restrictIdeal (N[i]'hi) U' = c'.coordIdeal {t₁} := by
          simpa using hsome' (i + 1) hleni t₁ hop1Impl
        have hHV1 : restrictIdeal H V = (c'.restrictImpl hVU').coordIdeal {t₀} :=
          restrictIdeal_eq_coordIdeal_restrict hVU' c' H {t₀} hHU'
        have hHV2 : restrictIdeal H V = (c'.restrictImpl hVU').coordIdeal {t₁} := by
          rw [← hEqV]
          exact restrictIdeal_eq_coordIdeal_restrict hVU' c' (N[i]'hi) {t₁} hNU'
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrictImpl hVU').coordImpl t₀} := by
          simpa using (c'.restrictImpl hVU').ideal_eq_span_coord hV H {t₀} hHV1
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrictImpl hVU').coordImpl t₁} := by
          simpa using (c'.restrictImpl hVU').ideal_eq_span_coord hV H {t₁} hHV2
        have hmem : (c'.restrictImpl hVU').coordImpl t₁
            ∈ Ideal.span {(c'.restrictImpl hVU').coordImpl t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact hproper (hA.trans (span_coord_eq_top_of_mem_span hV (c'.restrictImpl hVU') hNeInProof hmem))
  obtain ⟨a, ha0, hasImpl⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = lab i :=
    ⟨fun i => if i = 0 then some j₀ else lab (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else lab (i + 1 - 1)) = lab i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htjImpl
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [hasImpl j'] at htjImpl
        rw [← heq] at htjImpl
        exact absurd htjImpl (hclash j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at htjImpl
          exact Option.some.inj htjImpl
        rw [hasImpl i'] at hti
        rw [← heq] at hti
        exact absurd hti (hclash i' (by simpa using hi))
      | succ j' =>
        rw [hasImpl i'] at hti
        rw [hasImpl j'] at htjImpl
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti htjImpl
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [hasImpl i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [hasImpl i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact restrictIdeal_eq_coordIdeal_of_ideal_eq_span c hU _ (insert j₀ S)
      (subschemeEqIdeal_2 p H Z hU c j₀ S h1 h5)

end subschemeInProof_5

end FunctorialResolution
