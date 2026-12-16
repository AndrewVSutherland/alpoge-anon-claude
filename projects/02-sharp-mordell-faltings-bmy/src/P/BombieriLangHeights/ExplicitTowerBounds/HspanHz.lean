module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.ExplicitTowerBounds.ArithmeticCondition
public import P.BombieriLangHeights.DivisorialModels.HspanHz

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.ExplicitHeights.LiftLangCondition

namespace DerivationConditionCondition

theorem isTranscendenceBasisInProof_2 {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem algOfSize_40 {a : ℕ} {G : ℕ → ℕ} (hG : lamInProof a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, AlgOfSize g z (y l)) {x : K} (hx : AlgOfSize g z x) : AlgOfSize (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end DerivationConditionCondition

theorem hspanHz : DerivationConditionCondition := by
  intro a G G' stepsInProof g K _ _ n z z' hspanImpl hz' hHdet_6
  have hG : lamInProof a G := stepsInProof.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hspanImpl
  have hb : IsTranscendenceBasis ℚ z' := DerivationConditionCondition.isTranscendenceBasisInProof_2 hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, AlgOfSize h z x → AlgOfSize (G h) z' x := fun h hgh x hx =>
    DerivationConditionCondition.algOfSize_40 hG hz hn hb (fun l => algOfSize hgh (hHdet_6 l)) hx
  have hzzImpl : ∀ l, AlgOfSize (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (algOfSize (by omega) (DivisorialModels.DerivationConditionCondition.algOfSize_3 z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from stepsInProof.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => algOfSize (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => algOfSize (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have hh1Impl : h + 1 ≤ G (h + 1) := hG.bLePow 1 (h + 1)
  have hback : AlgOfSize (G (G (h + 1))) z x :=
    DerivationConditionCondition.algOfSize_40 hG hb hn hb' (g := G (h + 1))
      (fun l => algOfSize (hG.mono (by omega)) (hzzImpl l)) (algOfSize (by omega) hx)
  have hupImpl : h + 1 ≤ G h := by have := hG.add_memInProof h; omega
  exact algOfSize ((hG.mono (hG.mono hupImpl)).trans (show G^[3] h ≤ G' h from stepsInProof.le (by norm_num) le_rfl))
    hback

end Arithmetic.TowerFactorials
