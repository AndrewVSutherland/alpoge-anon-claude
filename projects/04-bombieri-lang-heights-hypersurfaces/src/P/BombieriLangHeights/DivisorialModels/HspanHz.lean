module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.BombieriLangHeights.DivisorialModels.LogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace DerivationConditionCondition

theorem algOfSize_3 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem algebraicIndependentGtElim_2 {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem algOfSize_40 {G : ℕ → ℕ} (hD : SizeCalculus.InrInlCarrier G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, AlgOfSize m b (y l)) {x : K} (hx : AlgOfSize m b x) : AlgOfSize (G m) y x := by
  let E : FieldCharZeroCharZeroQuotData := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (algebraicIndependentGtElim_2 ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end DerivationConditionCondition

theorem hspanHz : DerivationConditionCondition := by
  intro hS G G' hL logHeightInProof_12 g K _ _ n z z' hspanImpl hz' hHdet_6
  have hD : SizeCalculus.InrInlCarrier G := logHeightInProof_12.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hspanImpl
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, AlgOfSize m z x → AlgOfSize (G m) z' x := fun m hgm hnm x hx =>
    DerivationConditionCondition.algOfSize_40 hD hb hz hnm (fun l => ExplicitHeights.LiftLangCondition.algOfSize hgm (hHdet_6 l)) hx
  have hzzImpl : ∀ l, AlgOfSize (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (ExplicitHeights.LiftLangCondition.algOfSize (by omega) (DerivationConditionCondition.algOfSize_3 z l))
  have hDerivativeIdentity_2 : ∀ b, b + 2 ≤ G b := hG.addBound_4
  have hG1Impl : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := hDerivativeIdentity_2 h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => ExplicitHeights.LiftLangCondition.algOfSize (hG1Impl g) (fwd (g + 1) (by omega) (by omega) (w l)
      (ExplicitHeights.LiftLangCondition.algOfSize (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact ExplicitHeights.LiftLangCondition.algOfSize (hG1Impl h)
      (fwd (h + 1) (by omega) (by omega) x (ExplicitHeights.LiftLangCondition.algOfSize (by omega) hx))
  · have hh1Impl : h + 1 ≤ G (h + 1) := by have := hDerivativeIdentity_2 (h + 1); omega
    have hback := DerivationConditionCondition.algOfSize_40         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => ExplicitHeights.LiftLangCondition.algOfSize     (hG.1 (by omega)) (hzzImpl l))
      (ExplicitHeights.LiftLangCondition.algOfSize              (by omega) hx)
    refine ExplicitHeights.LiftLangCondition.algOfSize          ?_ hback
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := hDerivativeIdentity_2 h; omega)))
      (by norm_num)

end Arithmetic.DivisorialModels
