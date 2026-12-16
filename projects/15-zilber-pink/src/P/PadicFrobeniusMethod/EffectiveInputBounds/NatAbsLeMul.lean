import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimuraBounds.Y
variable [MvPolynomialCarrier_2] {S : EncArrTopEncData} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [Bd S (subringInProof_5 (Fintype.card α + Fintype.card β)) i] : Bd S (subringInProof_5 (Fintype.card (α ⊕ β))) i :=
  .evalIdentity_31 (T := subringInProof_5 (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [Bd S (subringInProof_5 (Fintype.card α * Fintype.card β)) i] : Bd S (subringInProof_5 (Fintype.card (α × β))) i :=
  .evalIdentity_31 (T := subringInProof_5 (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [Bd S (subringInProof_5 (Fintype.card β ^ Fintype.card α)) i] : Bd S (subringInProof_5 (Fintype.card (α → β))) i :=
  .evalIdentity_31 (T := subringInProof_5 (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem relativeInequalityAtSubring_2 {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : RelativeInequalityAt (subringInProof_5 b) (subringInProof_5 M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem relativeInequalityAtSubring_3 {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) : RelativeInequalityAt (subringInProof_5 n) (subringInProof_5 H.wt) 0 := ⟨fun _ e i j => ((subalgebraInProof_2.heightLogHeight σ i).2 j).le.trans e⟩
theorem matrixGtUpperBounds_2 {j : ℕ} {α : Type 1} [SizedImpl α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, Bd S (subringInProof_5 a) i)
    [h : ∀ a, Bd (S.depGt (subringInProof_5 a)) (subringInProof_5 (c a)) j] : matrixInProof_7 S (Nat.add j i) subringInProof_5 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (rBound_3 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (addIdentity_45 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem inrAevalIff {k : ℕ} {β : Type 1} {F : β → EncArrTopEncData} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : matrixInProof_7 S k F P :=
  .subringLinearMap o fun R s => (h _ (xMemIntegralBound R) (S.mono s (rBound_3 2 R))).imp fun c h => ⟨(F c).mono h.1 ((powBoundInProof_5 j R).trans (monotoneInProof_5 Le.le le_rfl)), h.2⟩
omit [MvPolynomialCarrier_2] in
theorem natAbsLeMul_2 {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((subalgebraInProof_2.heightLogHeight σ a).2 k).le ((subalgebraInProof_2.heightLogHeight σ a).2 k').le)).trans_eq (by simp))
end PureShimuraBounds.EffectiveWitnesses
