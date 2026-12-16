module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Frames
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open MvPolynomial Module AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

namespace HframesCardLeOneTheory

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (mulLePow_3 hG _)

private theorem powLeSize {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (bLePow hG k b)

private theorem finsuppLeCard {G : ℕ → ℕ} (hG : ValuationCondition G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have realInProof_58 : m ≤ G m := mulLePow_3 hG m
  have hX1 : 1 ≤ G m := by omega
  have ecInProof_2 : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have hpowImpl : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 realInProof_58)
  have h6Impl : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul h6Impl (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem cardBound_257 {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem imageLeCard_4 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem imageIff_5 {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem unionIff_2 {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem addBound_114 {G : ℕ → ℕ} (hG : ValuationCondition G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (boundedDegree_2 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem algOfSize_41 {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize (G (G^[k] m)) y x) : AlgOfSize (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, (boundedDegree_2 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((boundedDegree_2 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  have hL := boundedDegree_2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (boundedDegree_2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def valueImpl (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def genInProof_10 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := valueImpl W (T₀.equivFin.symm s)

private theorem genIdentity_24 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    imLmEqReLm W (cardInProof_19 T₀ s) = genInProof_10 W T₀ s :=
  Subtype.ext (by simp [imLmEqReLm, cardInProof_20, cardInProof_19, genInProof_10, valueImpl, corollariesLogCotangent_2, h0 (T₀.equivFin.symm s)])

private theorem equivFinIdentity_5 (W : ι → C) (i : ι) (h : W i ≠ 0) :
    imLmEqReLm W (Fintype.equivFin ι i).succ = valueImpl W i :=
  Subtype.ext (by simp [imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, h, valueImpl])

private theorem algebraicIndependentGen (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (genInProof_10 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem mvPolynomialIdentity_3 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem algOfSizeGen_2 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (hmgImpl : m ≤ g) (i : ι)
    (h : AlgOfSize m (fun t : T₀ => W t) (W i)) : AlgOfSize g (genInProof_10 W T₀) (valueImpl W i) := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => hH0 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (boundedDegree_2 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 hmgImpl
      ((boundedDegree_2 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _)
  · apply Subtype.val_injective
    rw [aeval_rename, mvPolynomialIdentity_3]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [genInProof_10, valueImpl]

private def indepInProof_4 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : FieldCharZeroCharZeroQuotData where
  K := gen W
  τ := Fin T₀.card
  y := genInProof_10 W T₀
  indep := algebraicIndependentGen W T₀ hind

private theorem algOfSizeGen {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (aevalEqPolynomial : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (hSpanGtWithLp : HeightBounds.ArithmeticEffectiveFormCondition (rootSharpMordellConjecture_2 W aevalEqPolynomial) (cardInProof_19 T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, AlgOfSize (G^[4] m) (genInProof_10 W T₀) (β i)) :
    AlgOfSize (G^[7] m) (genInProof_10 W T₀) ((rootSharpMordellConjecture_2 W aevalEqPolynomial).matrixDet β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hmkImpl : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (bLePow hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (bLePow hG 4 m)
  have hfam : ∀ s, (indepInProof_4 W T₀ hind).FamImpl (G^[4] m) fun l => aevalEqPolynomial s ((indepInProof_4 W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (hmkImpl 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (hmkImpl 4), fun l => ?_⟩
    have h := hSpanGtWithLp l s
    change aevalEqPolynomial s (imLmEqReLm W (cardInProof_19 T₀ l)) = _ at h
    change AlgOfSize _ (genInProof_10 W T₀) (aevalEqPolynomial s (genInProof_10 W T₀ l))
    rw [← genIdentity_24 W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact algOfSize_5 _ h2
    · exact algOfSize_2 _ (by omega)
  have hD : ∀ i s, AlgOfSize (G^[5] m) (genInProof_10 W T₀) (aevalEqPolynomial s (β i)) := fun i s =>
    algOfSize_41 (hL.2.2.2.2.2.2.2.1 (indepInProof_4 W T₀ hind) (G^[4] m) (aevalEqPolynomial s) (β i) (hfam s) (hβ i))
  have hI : ∀ i, AlgOfSize (G^[5] m) (genInProof_10 W T₀) (β i)⁻¹ := fun i =>
    algOfSize_41 (hL.1 (indepInProof_4 W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, AlgOfSize (G^[6] m) (genInProof_10 W T₀) (aevalEqPolynomial s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact algOfSize_41 (hL.1 (indepInProof_4 W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact algOfSize_41 ((hL.2.1 (indepInProof_4 W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => aevalEqPolynomial j (β i) / β i) (by simpa using hmkImpl 6) fun i j => hE i j)

end HframesCardLeOneTheory

namespace HframesCardLeOneTheory

variable (S : UltrafilterTendstoTendstoCharZero) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem aevalIdentity_37 {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (GeneratedCotangent.specialise t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent.specialise]
  | add p q hp hq => simp_all [GeneratedCotangent.specialise]
  | mul_X p o hp => cases o <;> simp_all [GeneratedCotangent.specialise]

private theorem quotOfSizeFinsuppMembership (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    QuotOfSize 2 (imLmEqReLm (finsuppMembership θ lam y)) (sizeZMod S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun symInProof => (Fintype.equivFin _ (some (Sum.inr symInProof))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : Bounded 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.2.1 _ hε
  have honeImpl : Bounded 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (boundedDegree_2 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have hMulEqAlgebraMap : sizeZMod S θ lam y j b l ε =
        aeval (imLmEqReLm (finsuppMembership θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [sizeZMod, valuationIdentity_4, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (boundedDegree_2 σ σ 0 2 _ 0).1 (by norm_num) hC, honeImpl, by simp,
      by rw [map_one, one_mul, hMulEqAlgebraMap]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : imLmEqReLm (finsuppMembership θ lam y) (e (j, l)) = valuationIdentity_4 S θ lam y j l := equivFinIdentity_5 _ _ hl
    have hxb : imLmEqReLm (finsuppMembership θ lam y) (e (j, b)) = valuationIdentity_4 S θ lam y j b := equivFinIdentity_5 _ _ hb
    have hb' : valuationIdentity_4 S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, Bounded 1 (X v : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 1 1 0 0).2.2.1
    have hCX : Bounded 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (boundedDegree_2 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (boundedDegree_2 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (boundedDegree_2 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [sizeZMod, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem algOfSizeGen_3 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t) {m : ℕ}
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    AlgOfSize (G^[2] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (valuationIdentity_4 S θ lam y j l / valuationIdentity_4 S θ lam y j b) := by
  have hptImpl : ∀ l, AlgOfSize m (genInProof_10 (finsuppMembership θ lam y) T₀) (valuationIdentity_4 S θ lam y j l) := fun l =>
    algOfSizeGen_2 _ T₀ le_rfl (some (.inr (j, l))) (heightLeFinrank _)
  have hinv : AlgOfSize (G m) (genInProof_10 (finsuppMembership θ lam y) T₀) (valuationIdentity_4 S θ lam y j b)⁻¹ :=
    (hL.1 (indepInProof_4 _ T₀ hind) m _ _ (hptImpl b) (hptImpl b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact algOfSize_41 (k := 1) (hL.1 (indepInProof_4 _ T₀ hind) (G m) _ _ (algOfSize (hptImpl l) (mulLePow_3 hG m)) hinv).2.1

private theorem algOfSizeGen_5 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t) {m : ℕ}
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : AlgOfSize (G^[4] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (sizeZMod S θ lam y j b l ε) := by
  have hq := algOfSizeGen_3 S θ lam y hL hG T₀ hind heightLeFinrank j b l
  have hε : AlgOfSize (G^[3] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (finsuppMembership θ lam y)) :=
    algOfSize_41 ((hL.1 (indepInProof_4 _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : AlgOfSize (G^[4] m) (genInProof_10 (finsuppMembership θ lam y) T₀)
      (valuationIdentity_4 S θ lam y j l / valuationIdentity_4 S θ lam y j b + (((ε : ℕ) : ℤ) : gen (finsuppMembership θ lam y))) :=
    algOfSize_41 (hL.1 (indepInProof_4 _ T₀ hind) (G^[3] m) _ _ (algOfSize hq (mulLePow_3 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem algOfSizeGen_4 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {g : ℕ} (hS : S.GenCardCondition g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    AlgOfSize (G^[3] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (genFinsuppMembership_3 S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb hqe using fun a => hD.2.2.2.2.2.2.2 a b l
  have hLe_66 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (finsuppMembership θ lam y) := Sum.elim (fun a => genFinsuppMembership_2 S θ lam y (i, a))
    fun o => o.elim (genFinsuppMembership_4 S θ lam y hθ) fun l' => valuationIdentity_4 S θ lam y j l' / valuationIdentity_4 S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), Bounded (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (boundedDegree_2 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((boundedDegree_2 κ κ 1 1 0 0).2.2.1 _)
      ((boundedDegree_2 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : Bounded (1 + g + S.ω.g) P := by
    simpa using ((boundedDegree_2 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ htermImpl).1
  have hMulLtN : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((addBound_114 hG m).trans (mulLePow_3 hG _))
  have hP : Bounded (G^[2] m) P := (boundedDegree_2 κ κ _ _ P 0).1 hMulLtN hP0
  have honeImpl : Bounded (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (boundedDegree_2 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hm2Impl : m ≤ G^[2] m := bLePow hG 2 m
  have hw : ∀ v, AlgOfSize (G^[2] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact algOfSizeGen_2 _ T₀ hm2Impl (some (.inl (i, a))) (heightLeFinrank _)
    · exact algOfSizeGen_2 _ T₀ hm2Impl none (heightLeFinrank _)
    · exact algOfSizeGen_3 S θ lam y hL hG T₀ hind heightLeFinrank j b l'
  have hMvPolynomialEqZero_2 : aeval w P = genFinsuppMembership_3 S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [mvPolynomialIdentity_3]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hqe a, aevalIdentity_37]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, genFinsuppMembership_4, valuationIdentity_4]
  exact algOfSize_41 ((hL.2.1 (indepInProof_4 _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, honeImpl, by simp, by rw [map_one]; exact (one_mul _).trans hMvPolynomialEqZero_2.symm⟩)

end HframesCardLeOneTheory

open Classical HframesCardLeOneTheory in
theorem framesBound {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k)
    (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (hlam : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i))
    (aevalEqPolynomial : Basis (Fin T₀.card) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (hSpanGtWithLp : HeightBounds.ArithmeticEffectiveFormCondition (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial) (cardInProof_19 T₀)) :
    (frames S θ lam y aevalEqPolynomial).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y aevalEqPolynomial, ∀ i, QuotOfSize 2 (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x (β i)) ∧
      Field.FormsNcardCondition (G^[20] m) ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x ∘ cardInProof_19 T₀) (finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hLogBound : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have hMBound : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have hMulLeMulOfNonnegLeftIdentity_13 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have hEncodeBoundEqBy : (encodeBound S θ lam y).card ≤ m ^ 3 := by
    unfold encodeBound
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hLogBound hr)
      _ ≤ m ^ 3 := hMulLeMulOfNonnegLeftIdentity_13
  have hframes : (frames S θ lam y aevalEqPolynomial).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hEncodeBoundEqBy _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have memComplSingletonIff : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => powLeSize hG hk m
  have hx : (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x ∘ cardInProof_19 T₀ = genInProof_10 (finsuppMembership θ lam y) T₀ :=
    funext (genIdentity_24 _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y aevalEqPolynomial, ∀ i, ∃ j b l ε, sizeZMod S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold encodeBound at h
    obtain ⟨q, -, hq⟩ := imageIff_5.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(finsuppLeCard hG hm (by linarith [hframes])).trans (memComplSingletonIff 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact quotOfSizeFinsuppMembership S θ lam y j b l ε
  · refine (finsuppLeCard hG hm ?_).trans (memComplSingletonIff 2 (by norm_num))
    unfold finrankEqLogHeight
    refine (cardBound_257 _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hEncodeBoundEqBy ?_)
        ((imageLeCard_4 _ _).trans ?_)) 1) ((imageLeCard_4 _ _).trans ?_)) ((imageLeCard_4 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := imageIff_5.1 ha
          obtain ⟨q', -, rfl⟩ := imageIff_5.1 hb
          apply Subtype.ext
          simp [genFinsuppMembership_3]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (imageLeCard_4 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hLogBound hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans hLogBound
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v hvImpl
    unfold finrankEqLogHeight at hvImpl
    rcases unionIff_2.1 hvImpl with hvImpl | hvImpl
    swap
    · obtain ⟨β, hβ, rfl⟩ := imageIff_5.1 hvImpl
      refine algOfSize (algOfSizeGen hL hG _ T₀ hind aevalEqPolynomial hSpanGtWithLp hcard β fun i => ?_) (memComplSingletonIff 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact algOfSizeGen_5 S θ lam y hL hG T₀ hind heightLeFinrank j b l ε
    rcases unionIff_2.1 hvImpl with hvImpl | hvImpl
    swap
    · obtain ⟨ia, -, rfl⟩ := imageIff_5.1 hvImpl
      exact algOfSizeGen_2 _ T₀ (bLePow hG 20 m) (some (.inl ia)) (heightLeFinrank _)
    rcases unionIff_2.1 hvImpl with hvImpl | hvImpl
    swap
    · obtain rfl := Finset.mem_singleton.1 hvImpl
      exact algOfSizeGen_2 _ T₀ (bLePow hG 20 m) none (heightLeFinrank none)
    rcases unionIff_2.1 hvImpl with hvImpl | hvImpl
    swap
    · obtain ⟨j, -, rfl⟩ := imageIff_5.1 hvImpl
      have h1 : AlgOfSize m (genInProof_10 (finsuppMembership θ lam y) T₀) 1 := algOfSize_5 _ hm
      have hn : AlgOfSize (G^[1] m) (genInProof_10 (finsuppMembership θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (finsuppMembership θ lam y)) :=
        algOfSize_41 (k := 0) ((hL.1 (indepInProof_4 _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := algOfSize_41 (k := 1) (hL.1 (indepInProof_4 _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact algOfSize h (memComplSingletonIff 2 (by norm_num))
    rcases unionIff_2.1 hvImpl with hvImpl | hvImpl
    · unfold encodeBound at hvImpl
      obtain ⟨q, -, rfl⟩ := imageIff_5.1 hvImpl
      exact algOfSize (algOfSizeGen_5 S θ lam y hL hG T₀ hind heightLeFinrank _ _ _ _) (memComplSingletonIff 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := imageIff_5.1 hvImpl
      exact algOfSize (algOfSizeGen_4 S θ lam y hL hG hS hθ T₀ hind hgm heightLeFinrank _ _ _ _) (memComplSingletonIff 3 (by norm_num))

end Corollaries.LogCotangent.GPointConditionCondition
