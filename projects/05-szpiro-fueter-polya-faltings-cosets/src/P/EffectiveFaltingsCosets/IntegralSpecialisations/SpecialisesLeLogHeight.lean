module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.OrderReductionHypotheses
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : MvPolynomialDenCondition r p γ K)

def cardInProof (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev CorollariesLogCotangentCarrier_3 : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def aevalMatrixDependent (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.CorollariesLogCotangentCarrier_3 => Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def specialisesLeLogHeight (hX : X.OrderReductionHypotheses g) (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.evalEqZero hX aevalEqPolynomial).n + 1) → (X.evalEqZero hX aevalEqPolynomial).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev indepInProof_4 (hX : X.OrderReductionHypotheses g) : FieldCharZeroCharZeroQuotData := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem subtypeIdentity (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem cardLeG (hX : X.OrderReductionHypotheses g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem cardLeG_3 (hX : X.OrderReductionHypotheses g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem cardLeG_2 (hX : X.OrderReductionHypotheses g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem algOfSize_22 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : AlgOfSize (G^[i] g) X.v x) : AlgOfSize (G^[j] g) X.v x :=
  AlgOfSize.mono (hG.powLeSize hij le_rfl) h

private theorem algOfSize_57 (hG : ValuationCondition G) (hX : X.OrderReductionHypotheses g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    AlgOfSize (G^[k] g) X.v (X.W i) :=
  algOfSize_22 hG (Nat.zero_le k) (hX.size i)

private theorem algOfSize_19 (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (G^[1] g) X.v (m : K) :=
  (hL.1 (indepInProof_4 hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem algOfSize_18 (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) {x : K} (hx : x = 0 ∨ x = 1) :
    AlgOfSize (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using algOfSize_19 hL hX 0 (by simp)
  · simpa using algOfSize_19 hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem algOfSize_55 (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) {k : ℕ} {x y : K}
    (hx : AlgOfSize (G^[k] g) X.v x) (hy : AlgOfSize (G^[k] g) X.v y) :
    AlgOfSize (G^[k + 1] g) X.v (x + y) ∧ AlgOfSize (G^[k + 1] g) X.v (x * y) ∧
      AlgOfSize (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (indepInProof_4 hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem algOfSizeDet_3 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, AlgOfSize (G^[k] g) X.v (M i j)) : AlgOfSize (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (indepInProof_4 hX) _ ι).2 M (hc.trans (hG.bLePow k g)) hM

private theorem algOfSize_105 (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, AlgOfSize (G^[k] g) X.v (w l)) (hx : QuotOfSize (G^[k] g) w x) :
    AlgOfSize (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (indepInProof_4 hX) _ ι).1 w x hw hx

private theorem algOfSize_42 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize (G^[k] g) X.v x) : AlgOfSize (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.bLePow k g
  have hfam : (indepInProof_4 hX).FamImpl (G^[k] g) fun a => D ((indepInProof_4 hX).y a) :=
    ⟨(cardLeG hX).trans hg, (cardLeG hX).trans hg,
      fun a => algOfSize_22 hG hk (algOfSize_18 hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (indepInProof_4 hX) _ D x hfam hx

private theorem inrIdentity_34 (hX : X.OrderReductionHypotheses g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.submonoidEndRes t') = 0 ∨ X.D t (X.submonoidEndRes t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem inrIdentityEq (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial)
    (a c : X.U ⊕ X.T) : aevalEqPolynomial a (X.v c) = 0 ∨ aevalEqPolynomial a (X.v c) = 1 := by
  rcases a with j | t
  · rw [hderImpl.1 j c]
    split_ifs <;> simp
  · rw [hderImpl.2 t]
    exact inrIdentity_34 hX t c

private theorem algOfSizeEffectiveForm (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (b l : Fin (r + 1)) :
    AlgOfSize (G^[2] g) X.v (X.matrixIdentity_3 b l) := by
  have hb : AlgOfSize (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (algOfSize_55 hL hX (algOfSize_57 hG hX 0 (.inr b)) (algOfSize_57 hG hX 0 (.inr b))).2.2
  rw [matrixIdentity_3, div_eq_mul_inv]
  exact (algOfSize_55 hL hX (algOfSize_57 hG hX 1 (.inr l)) hb).2.1

private theorem algOfSizeSizeZMod (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : AlgOfSize (G^[3] g) X.v (X.sizeZMod b ε l) := by
  have h1 : AlgOfSize (G^[2] g) X.v 1 :=
    algOfSize_22 hG (show 1 ≤ 2 by norm_num) (algOfSize_18 hL hX (Or.inr rfl))
  unfold sizeZMod
  split_ifs
  · exact (algOfSize_55 hL hX h1 (algOfSizeEffectiveForm hG hL hX b l)).1
  · exact algOfSize_22 hG (show 2 ≤ 3 by norm_num) (algOfSizeEffectiveForm hG hL hX b l)

private theorem algOfSizeFieldIdentity (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    AlgOfSize (G^[3] g) X.v (X.fieldIdentity b ε φ a) := by
  rcases a with j | t
  · exact algOfSize_57 hG hX 3 _
  · exact algOfSizeSizeZMod hG hL hX b ε _

private theorem algOfSizeGtFieldIdentity (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g)
    {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    AlgOfSize (G^[6] g) X.v (Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity b ε φ)) := by
  have hNormLeX : ∀ a i, AlgOfSize (G^[5] g) X.v (aevalEqPolynomial a (X.fieldIdentity b ε φ i) / X.fieldIdentity b ε φ i) := by
    intro a i
    have hu := algOfSizeFieldIdentity hG hL hX b ε φ i
    have hd := algOfSize_42 hG hL hX (aevalEqPolynomial a) (inrIdentityEq hX hderImpl a) (show 1 ≤ 3 by norm_num) hu
    have hi := (algOfSize_55 hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (algOfSize_55 hL hX hd hi).2.1
  unfold Arithmetic.V.matrixDet_2
  exact algOfSizeDet_3 hG hL hX _ (cardLeG hX) fun a i => hNormLeX a i

private theorem algOfSizeValuation (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (i : Fin p) (t : X.T) :
    AlgOfSize (G^[3] g) X.v (X.valuationInProof_2 i t) := by
  have hD : ∀ l, AlgOfSize (G^[2] g) X.v (X.D t (X.submonoidEndRes l)) := fun l =>
    algOfSize_42 hG hL hX (X.D t) (inrIdentity_34 hX t) le_rfl (algOfSize_57 hG hX 1 (.inr l))
  refine algOfSize_105 (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.submonoidEndRes l)) ?_ ?_
  · rintro (j | l)
    · exact algOfSize_57 hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, boundedDegreeMvPolynomial_2 _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Bounded (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (boundedDegreeMvPolynomial _)
    refine (Bounded.mprInProof _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.add_memInProof (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.bLePow 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.add_memInProof (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [valuationInProof_2, aeval_rename, map_sum]

private theorem algOfSize_71 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) (s : Option X.T) :
    AlgOfSize (G^[4] g) X.v (X.f s) :=
  algOfSizeDet_3 hG hL hX _ (cardLeG_3 hX) fun t t' => algOfSizeValuation hG hL hX _ _

private theorem algOfSize_36 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : AlgOfSize (G^[1] g) X.v (X.imLmEqReLm b) := by
  induction b using Fin.cases with
  | zero => exact algOfSize_18 hL hX (Or.inr (by simp [GPointConditionCondition.cardInProof_20]))
  | succ b =>
    show AlgOfSize _ _ (GPointConditionCondition.cardInProof_20 X.W b.succ)
    rw [GPointConditionCondition.cardInProof_20, Fin.cons_succ]
    unfold GPointConditionCondition.corollariesLogCotangent_2
    split_ifs
    · exact algOfSize_18 hL hX (Or.inr rfl)
    · exact algOfSize_57 hG hX 1 _

private theorem quotOfSize_19 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize (G^[k] g) X.v x) : QuotOfSize (G^[k + 1] g) X.imLmEqReLm x := by
  have hlt : g < G^[1] g := hG.valuationStrictBound_2 g
  have hPowEqOneLePow_4 : G^[1] g ≤ G^[k] g := hG.powLeSize hk le_rfl
  have hfam : (indepInProof_4 hX).FamImpl (G^[k] g) X.imLmEqReLm :=
    ⟨(cardLeG hX).trans (hG.bLePow k g), by have := cardLeG_2 hX; simp only [Fintype.card_fin]; omega,
      fun b => algOfSize_22 hG hk (algOfSize_36 hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.imLmEqReLm) = ⊤ :=
    (GPointConditionCondition.intermediateFieldEqGen X.W).trans hX.genEqAdjoin
  have hmem : x ∈ gen X.imLmEqReLm := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.imLmEqReLm)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (indepInProof_4 hX) _ _ X.imLmEqReLm x hfam hx hmem

private theorem indexIdentity_4 (hX : X.OrderReductionHypotheses g) (a : X.U ⊕ X.T) : X.imLmEqReLm (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [subtypeIdentity] at h0 ⊢
  simp [index, GPointConditionCondition.cardInProof_20, GPointConditionCondition.corollariesLogCotangent_2, h0]

private theorem algOfSize_100 {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : AlgOfSize m y x) : AlgOfSize m (y ∘ e.symm) x := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH0 ?_, boundedDegree_138.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem cardLePow_73 (hG : ValuationCondition G) (hX : X.OrderReductionHypotheses g) : Fintype.card X.CorollariesLogCotangentCarrier_3 ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.derivIdealSheafIterate_pow_le (i := 0) le_rfl le_rfl
  have hpowImpl : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.powLeExp (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have hprodImpl : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.mulLeMax htwo hpowImpl
  have hr2Impl : r + 1 ≤ G^[2] g := hr.trans (hG.bLePow 2 g)
  have hc : Fintype.card X.CorollariesLogCotangentCarrier_3 = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [CorollariesLogCotangentCarrier_3, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.mulLeMax hr2Impl hprodImpl

private theorem univLeCard_26 {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have c3Impl := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have ofNatCond := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have mulLePow := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 mulLePow
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hX : X.OrderReductionHypotheses g)
  {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial)
include hG hL hX hderImpl

theorem cardInProof_87 : Field.FormsNcardCondition (cardInProof G g) X.v (X.aevalMatrixDependent aevalEqPolynomial) := by
  have hOrderBound : ∀ {k}, k ≤ 40 → G^[k] g ≤ cardInProof G g := fun hk => hG.powLeSize hk le_rfl
  refine And.intro ?_ fun x hx => AlgOfSize.mono (hOrderBound (show 6 ≤ 40 by norm_num)) ?_
  · have hF := cardLePow_73 hG hX
    have hV := cardLeG_2 hX
    have hT := cardLeG_3 hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.valuationStrictBound_2 g; have := hG.powLeSize (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.mulLeMax h5 le_rfl
    have hc : (X.aevalMatrixDependent aevalEqPolynomial).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.CorollariesLogCotangentCarrier_3 + Fintype.card (Option X.T) + 1 := univLeCard_26 X.W (fun i => (X.W i)⁻¹)
      (fun β : X.CorollariesLogCotangentCarrier_3 => Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (hOrderBound (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [aevalMatrixDependent, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact algOfSize_57 hG hX 6 i
    · exact algOfSize_22 hG (show 1 ≤ 6 by norm_num)
        (algOfSize_55 hL hX (algOfSize_57 hG hX 0 i) (algOfSize_57 hG hX 0 i)).2.2
    · exact algOfSizeGtFieldIdentity hG hL hX hderImpl _ _ _
    · exact algOfSize_22 hG (show 4 ≤ 6 by norm_num) (algOfSize_71 hG hL hX s)
    · exact algOfSize_22 hG (show 5 ≤ 6 by norm_num)
        (algOfSize_55 hL hX (algOfSize_71 hG hL hX none) (algOfSize_71 hG hL hX none)).2.2

theorem quotOfSizeCard_8 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.evalEqZero hX aevalEqPolynomial).n) : QuotOfSize (cardInProof G g) (X.evalEqZero hX aevalEqPolynomial).x (X.botTop hX aevalEqPolynomial b ε φ i) :=
  QuotOfSize.mono (hG.powLeSize (show 4 ≤ 40 by norm_num) le_rfl)
    (quotOfSize_19 hG hL hX (show 1 ≤ 3 by norm_num) (algOfSizeFieldIdentity hG hL hX b ε φ _))

theorem indexInProof : AlgebraicIndependentAlgOfSize (cardInProof G g) (X.evalEqZero hX aevalEqPolynomial) (X.cardInProof_19 hX aevalEqPolynomial) := by
  have hx : (X.evalEqZero hX aevalEqPolynomial).x ∘ X.cardInProof_19 hX aevalEqPolynomial = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => indexIdentity_4 hX _
  have hCardEqLeRfl : G^[1] g ≤ cardInProof G g := hG.powLeSize (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => boundedDegreeMvPolynomial_2 _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ cardInProof G g
    have := cardLeG_2 hX
    have : g < G^[1] g := hG.valuationStrictBound_2 g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact algOfSize_100 _ (AlgOfSize.mono hCardEqLeRfl (algOfSize_36 hG hL hX b))

theorem quotOfSizeCard_9 (i : Fin ((X.evalEqZero hX aevalEqPolynomial).n + 1)) :
    QuotOfSize (cardInProof G g) (X.evalEqZero hX aevalEqPolynomial).x (X.specialisesLeLogHeight hX aevalEqPolynomial i / X.specialisesLeLogHeight hX aevalEqPolynomial 0) := by
  have h0 : X.specialisesLeLogHeight hX aevalEqPolynomial 0 = 1 := by simp [specialisesLeLogHeight]
  rw [h0, div_one]
  refine QuotOfSize.mono (hG.powLeSize (show 7 ≤ 40 by norm_num) le_rfl)
    (quotOfSize_19 hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact algOfSize_22 hG (show 1 ≤ 6 by norm_num) (algOfSize_18 hL hX (Or.inr h0))
  | succ i =>
    simp only [specialisesLeLogHeight, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact algOfSize_57 hG hX 6 _
    · show AlgOfSize _ _ (X.f (some s) / X.f none)
      have hi := (algOfSize_55 hL hX (algOfSize_71 hG hL hX none) (algOfSize_71 hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (algOfSize_55 hL hX (algOfSize_22 hG (show 4 ≤ 5 by norm_num) (algOfSize_71 hG hL hX (some s))) hi).2.1

theorem cardBound_147 : Fintype.card X.CorollariesLogCotangentCarrier_3 ≤ cardInProof G g :=
  (cardLePow_73 hG hX).trans (hG.powLeSize (show 3 ≤ 40 by norm_num) le_rfl)

end Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
