module
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalConditionGt
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.CardIdentity
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.NatDegreeEqAeval
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AlgOfSize
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.NatDegreeEqZ
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalNeZero
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.ConjHomogeneous
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.JNePow
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AlgebraicIndependentLeCard
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraicClosureIntermediateField
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsEtaleChart

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm


private theorem algOfSize_6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  exact ⟨H, hH0, boundedDegree_138.mono h, hAevalIdentity_5⟩

private theorem mvPolynomialIdentity_7 {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem renameEqEval_2 {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem powEqZ_3 {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [CorollariesLogCotangentCondition_2.powIdentity_324]
  exact Function.iterate_fixed h c

private theorem aevalDFunLikeGt {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : MvPolynomialAevalCondition_3 E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← CharZeroMvPolynomialCondition.aevalIdentity_21, ZeroMemClass.coe_zero]
    exact hp
  rw [CharZeroMvPolynomialCondition.aevalIdentity_21 φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem isAlgebraicGt {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, hoverImpl, -⟩ := GConditionCondition.algebraicIndependentLeCard (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 linearIndependentInProof_55.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [linearIndependentInProof_55.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := hoverImpl x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem subNeCard {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hdescInProof_3 : CharZeroIsAlgClosedCondition_51 G) (S : UltrafilterTendstoTendstoCharZero)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (Xb : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hspec : MvPolynomialAevalCondition_3 S.E W Xb)
    (hAevalNeZero_3 : ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval W h ≠ 0 → aeval Xb h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, Xb (b j) = σ (Xb (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (finiteIndexInProof_25 : Fin q → N) (heVImpl : ∀ t, e t ∈ V)
    (sumApply : ∀ t t', e t (finiteIndexInProof_25 t') = if t = t' then 1 else 0) (hspanImpl : ∀ v ∈ V, v = ∑ t, v (finiteIndexInProof_25 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, Bounded (G^[20] m) A ∧ Bounded (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (finiteIndexInProof_49 : Fin (S.r + 1) → ι) (pointInProof_18 : S.G.Point Ω₁) (hGt_29 : pointInProof_18.SrcCompatAevalIffTgtData fun l => W (finiteIndexInProof_49 l)) {o : Fin (S.r + 1)}
    (specCommRingCat_9 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.Point Ω₁) (inrInProof_38 : Q₀.SrcCompatAevalIffTgtData specCommRingCat_9) (aevalCondition_11 : S.ω.AevalCondition o specCommRingCat_9)
    (H : AddSubgroup (S.G.Point S.E)) (supportMatrix_5 : S.supportMatrix (pointInProof_18 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (hAlgebraicIndependentGt_2 : AlgebraicIndependent ℚ fun t : T₀ => W (finiteIndexInProof_49 t)) {g : ℕ} (hgm : g ≤ m)
    (hAlgOfSizeGt_2 : ∀ l, AlgOfSize g (fun t : T₀ => W (finiteIndexInProof_49 t)) (specCommRingCat_9 l))
    (hIsAlgebraicGt : ∀ l, IsAlgebraic (gen fun tiImpl : Fin q × N => e tiImpl.1 tiImpl.2) (specCommRingCat_9 l)) (x : S.G.Point S.E)
    (hx : x.SrcCompatAevalIffTgtData fun l => Xb (finiteIndexInProof_49 l)) :
    ∃ (mvPolynomialGtEval : S.G.Point S.E) (M : ℕ), x - mvPolynomialGtEval ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.arithmeticActionImpl σ ^ M) mvPolynomialGtEval = mvPolynomialGtEval := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let matrixCard_11 := A
  choose A B hAb hBBound_6 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun tiImpl => e tiImpl.1 tiImpl.2
  have hAlgOfSizeEqBy_39 : ∀ tiImpl, AlgOfSize (G^[21] m) y (Z tiImpl) := by
    intro tiImpl
    have h := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 toSInProof hind (W ∘ a) (fun j => algOfSize_6 (hG.bLePow 20 m) (hsize (a j)))
      (hAb tiImpl.1 tiImpl.2) (hBBound_6 tiImpl.1 tiImpl.2) (hB0 tiImpl.1 tiImpl.2)
    have he : Z tiImpl = aeval (W ∘ a) (A tiImpl.1 tiImpl.2) / aeval (W ∘ a) (B tiImpl.1 tiImpl.2) :=
      eq_div_of_mul_eq (hB0 tiImpl.1 tiImpl.2) (by rw [mul_comm]; exact hAB tiImpl.1 tiImpl.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have hCardEqBy_84 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have hCardEqBy_113 : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have hAlgOfSizeEqBy_23 : ∀ l, AlgOfSize (G^[21] m) y (specCommRingCat_9 l) := by
    intro l
    have h := algOfSize_35 hG hT y hind (fun t : T₀ => W (finiteIndexInProof_49 t)) hAlgebraicIndependentGt_2 (m := 2 * m) (by omega)
      (fun t => algOfSize_6 (by omega) (hsize (finiteIndexInProof_49 t))) (specCommRingCat_9 l) (hAlgOfSizeGt_2 l)
    refine algOfSize_6 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.add_memInProof (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.powBoundInProof_32 4 h2).trans (hG.powLeSize (by norm_num) le_rfl)
  obtain ⟨t, htcard, hoverImpl⟩ := isAlgebraicGt y Z fun tiImpl =>
    CharZeroCardCondition_2.isAlgebraicIntermediateField (E := ℚ) hind (hAlgOfSizeEqBy_39 tiImpl)
  have hOneBound_23 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.valuationStrictBound_2 m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.add_memInProof h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.powLeSize (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 hDegreeLeMul hRb hAevalIdentity_82 htcardInProof using fun l => natDegreeEqAeval_2 hT (κ := t) y hind (G^[21] m) hOneBound_23
    (fun s : t => Z s) (fun s => hAlgOfSizeEqBy_39 s) (specCommRingCat_9 l) (hAlgOfSizeEqBy_23 l) (hoverImpl (specCommRingCat_9 l) (hIsAlgebraicGt l))
  have eqnsInProof_3 : ∀ p : MvPolynomial κ ℤ, aeval (Xb ∘ b) p = σ (aeval (Xb ∘ a) p) := fun p => by
    rw [mvPolynomialIdentity_7 σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [mvPolynomialIdentity_7 s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have hOneLePow : ∀ t i, aeval (Xb ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact hAevalNeZero_3 _ (((hBBound_6 t i).rename a).mono (hG.powLeSize (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun tiImpl => rename a (A tiImpl.1 tiImpl.2)) fun tiImpl => rename b (A tiImpl.1 tiImpl.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun tiImpl => rename a (B tiImpl.1 tiImpl.2)) fun tiImpl => rename b (B tiImpl.1 tiImpl.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun tiImpl => s (Z tiImpl)
  have hb : ∀ j, aeval Xb (b' j) ≠ 0 := by
    rintro (tiImpl | tiImpl)
    · change aeval Xb (rename a _) ≠ 0
      rw [aeval_rename]
      exact hOneLePow _ _
    · change aeval Xb (rename b _) ≠ 0
      rw [aeval_rename, eqnsInProof_3]
      exact (map_ne_zero σ).2 (hOneLePow _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (tiImpl | tiImpl)
    · change aeval W (rename a _) * e tiImpl.1 tiImpl.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e tiImpl.1 tiImpl.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have hLeadingCoeffEqRename : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have e22 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have memComplSingletonIff : G^[20] m ≤ G^[22] m := hG.powLeSize (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (hCardEqBy_84.trans (hG.bLePow 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [e22]
      exact hG.add_memInProof memComplSingletonIff le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.add_memInProof h1 hc
    exact (hG.powBoundInProof_4 h2).trans (hG.powLeSize (by norm_num) le_rfl)
  have hMvPolynomialDistinct_3 : ∀ l, aeval (fun s : t => aeval Xb (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval Xb (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    GPointConditionCondition_2.aevalNeZero_14 hG hMb W Xb hAevalNeZero_3 _ _
      (fun s => ⟨(hAb _ _).rename a, (hBBound_6 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (htcardInProof l)
  have hlead : ∀ l, aeval (fun j => aeval Xb (a' j) / aeval Xb (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [hLeadingCoeffEqRename, aeval_rename]
    exact hMvPolynomialDistinct_3 l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (specCommRingCat_9 l) = 0 := fun l => by
    rw [renameEqEval_2]
    exact hAevalIdentity_82 l
  obtain ⟨A', φ, hAMembership, hwA, algebraMapInProof_165, hEqInProof_52, hφw, hRangeMembership⟩ :=
    GPointConditionCondition_2.hwEqZero (E := S.E) W Xb hspec a' b' w hb hw specCommRingCat_9 R' hR' hlead
  have hToRingEquivDistinct : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, iooCarrier_5⟩ := CorollariesLogCotangentCondition_2.jNePow σ z
    exact ⟨j, hj, by rw [CorollariesLogCotangentCondition_2.powIdentity_324]; exact iooCarrier_5⟩
  have hvalImpl : ∀ tiImpl, φ ⟨Z tiImpl, hwA (Sum.inl tiImpl)⟩ =
      aeval (Xb ∘ a) (A tiImpl.1 tiImpl.2) / aeval (Xb ∘ a) (B tiImpl.1 tiImpl.2) := fun tiImpl => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl tiImpl)
  have hInrEqInl_2 : ∀ tiImpl, φ ⟨s (Z tiImpl), hwA (Sum.inr tiImpl)⟩ = σ (φ ⟨Z tiImpl, hwA (Sum.inl tiImpl)⟩) := fun tiImpl => by
    rw [hvalImpl, map_div₀, ← eqnsInProof_3, ← eqnsInProof_3, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr tiImpl)
  have hfix : ∀ tiImpl, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z tiImpl, hwA (Sum.inl tiImpl)⟩) =
      φ ⟨Z tiImpl, hwA (Sum.inl tiImpl)⟩ := fun tiImpl => by
    exact cardIdentity_130 hdescInProof_3 σ.toRingEquiv hToRingEquivDistinct s matrixCard_11 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e finiteIndexInProof_25
      heVImpl sumApply hspanImpl (fun t i => hwA (Sum.inl (t, i))) (fun t i => hwA (Sum.inr (t, i))) (fun t i => hInrEqInl_2 (t, i))
      tiImpl.1 tiImpl.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, hwA (Sum.inl s)⟩
  have hToRingEquivIdentity : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨specCommRingCat_9 l, algebraMapInProof_165 l⟩) = φ ⟨specCommRingCat_9 l, algebraMapInProof_165 l⟩ := by
    intro l
    set subalgebraInProof_9 := (R l).map (aeval c).toRingHom with lastInProof_6
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval Xb (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval Xb (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact hMvPolynomialDistinct_3 l
    have hSubalgebraDistinct_4 : subalgebraInProof_9 ≠ 0 := fun h => hlc (by
      have h' : subalgebraInProof_9.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have oneLeExpExp : subalgebraInProof_9.IsRoot (φ ⟨specCommRingCat_9 l, algebraMapInProof_165 l⟩) := by
      have h := hRangeMembership l
      rw [renameEqEval_2] at h
      rw [Polynomial.IsRoot, lastInProof_6, Polynomial.eval_map]
      exact h
    have hcoefImpl : ∀ k, (σ.toRingEquiv ^ J) (subalgebraInProof_9.coeff k) = subalgebraInProof_9.coeff k := fun k => by
      rw [lastInProof_6, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [mvPolynomialIdentity_7]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := natDegreeEqZ (σ.toRingEquiv ^ J) subalgebraInProof_9 hSubalgebraDistinct_4 hcoefImpl oneLeExpExp
    have hd : subalgebraInProof_9.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((hDegreeLeMul l).trans ?_)
      exact (hG.powBoundInProof_4 (le_refl (G^[21] m))).trans (hG.powLeSize (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact powEqZ_3 _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨specCommRingCat_9 l, algebraMapInProof_165 l⟩
  have hξ : S.ω.AevalCondition o ξ := aevalCondition_2 S aevalCondition_11 (aevalDFunLikeGt A' φ specCommRingCat_9 algebraMapInProof_165)
  obtain ⟨mvPolynomialGtEval, hPointExistsPoint_2⟩ : ∃ P : S.G.Point S.E, P.SrcCompatAevalIffTgtData ξ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.arithmeticActionImpl σ ^ (J * F)) mvPolynomialGtEval = mvPolynomialGtEval := by
    rw [arithmeticActionIdentity_30]
    have h := arithmeticActionGtRep S (σ ^ (J * F)) hPointExistsPoint_2
    have hHomogeneous : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := hToRingEquivIdentity l
      rw [CorollariesLogCotangentCondition_2.powIdentity_324] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [hHomogeneous] at h
    exact LogForms.Point.SrcCompatAevalIffTgtData.ext h hPointExistsPoint_2
  obtain ⟨CoprimeSupportSupMatrixToEData, hMulIdentity_10, -⟩ := UltrafilterTendstoTendstoCharZero.realEqCell S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (pointInProof_18, x) ∈ CoprimeSupportSupMatrixToEData := by
    refine (hMulIdentity_10 _ _).2 ⟨fun l => ⟨W (finiteIndexInProof_49 l), hAMembership (finiteIndexInProof_49 l)⟩, hGt_29, ?_⟩
    have hXs : (fun l => φ ⟨W (finiteIndexInProof_49 l), hAMembership (finiteIndexInProof_49 l)⟩) = fun l => Xb (finiteIndexInProof_49 l) := funext fun l => hEqInProof_52 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, mvPolynomialGtEval) ∈ CoprimeSupportSupMatrixToEData := (hMulIdentity_10 _ _).2 ⟨fun l => ⟨specCommRingCat_9 l, algebraMapInProof_165 l⟩, inrInProof_38, hPointExistsPoint_2⟩
  have h3 : (pointInProof_18 - Q₀, x - mvPolynomialGtEval) ∈ CoprimeSupportSupMatrixToEData := CoprimeSupportSupMatrixToEData.sub_mem h1 h2
  obtain ⟨z, hz1Impl, hz2⟩ := (hMulIdentity_10 _ _).1 h3
  have hspImpl := LogForms.Point.specialisesInProof (E := S.E) A'.val Subtype.val_injective φ z hz1Impl hz2
  have hmem : x - mvPolynomialGtEval ∈ H := by
    rw [← SetLike.mem_coe, ← supportMatrix_5]
    exact hspImpl
  exact ⟨mvPolynomialGtEval, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end Corollaries.LogCotangent.GPointConditionCondition_3
