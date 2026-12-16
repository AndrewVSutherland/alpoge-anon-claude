module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.LogNonneg
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights.LiftLangCondition Real

namespace LiftCondition_47

theorem maximalIdealInProof_2 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : OrthonormalCondition g P T u) : OrthonormalCondition g' P T u :=
  ⟨fun l => algOfSize h (hu.1 l), hu.2⟩

theorem boundedDegree_81 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : AlgOfSizeValuationSubringCondition g P T e t b) : AlgOfSizeValuationSubringCondition g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := hr
  exact ⟨boundedDegree_9 h h1, h2, h3.trans h, h4.trans h, fun j => algOfSize h (h5 j),
    algOfSize h h6Impl, h7, h8Impl⟩

theorem liftCondition_20 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : PointImpl K F} (h : e ≤ e')
    (hz : AlgOfSizeCondition e' y z) : AlgOfSizeCondition e y z :=
  fun f hf => hz f (algOfSize h hf)

theorem boundEqOne_3 (hP : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (factorial b) = 1) : w.bound (factorial a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : factorial b = factorial a * ⟨c, hcpos⟩ := PNat.eq (by simp only [factorial, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (factorial a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end LiftCondition_47

open LiftCondition_47 in
theorem keyMatrixDet : LiftCondition_47 := by
  intro hP G G' hJImpl hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := hJImpl.1
  have lamTop : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.powLeJump_2 (hj.trans (hG.bLePow 99 g))).trans (by simpa using hJImpl.2 g)
  have key : ∀ j ≤ L, ∃ u', OrthonormalCondition (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.matrixDet u')) ^ e ∨
        exp (j * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u)) ≤ w (z.val (P.matrixDet u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hvImpl, hv1, aMemB⟩ := ih (by omega)
      have hOrderEqBy : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.powLeSize (by omega) le_rfl
      rcases aMemB with hstop | hValueNonneg_35
      · exact ⟨v, maximalIdealInProof_2 hmono hvImpl, hv1, Or.inl hstop⟩
      · have hGj : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := hGj ▸ lamTop (j + 1) hOrderEqBy
        have hgjImpl : g ≤ G^[j] g := hG.bLePow j g
        obtain ⟨v', hv', hHv, submoduleInProof_281⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (boundedDegree_81 hgjImpl hreg) hvImpl F z w (liftCondition_20 hle hz)
          (boundEqOne_3 hP _ hle hw) ht hv1
        refine ⟨v', hGj ▸ hv', hHv, ?_⟩
        rcases submoduleInProof_281 with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u))
              = exp (((1 : ℕ) : ℝ) * Place.logNorm (.inr w)) *
                  (exp ((j : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDet v)) :=
                mul_le_mul_of_nonneg_left hValueNonneg_35 (exp_pos _).le
            _ ≤ w (z.val (P.matrixDet v')) := h
  obtain ⟨u', hu', hAlgOfSizeIdentity_2, aMemB⟩ := key L le_rfl
  exact ⟨u', maximalIdealInProof_2 (lamTop L hL) hu', hAlgOfSizeIdentity_2, aMemB⟩

end Arithmetic.DivisorialModels
