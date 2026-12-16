import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.UniformPoints
set_option autoImplicit false

noncomputable section
namespace UniformPoints.DetIsEmptyFindMinTheory.W
open IntermediateField GT UniformBoundedness.ReductionModP.J Set Module UniformBounds UniformBounds.TrdegEqZeroIffSpanEqTheory
open UniformPoints.ComputableAdjoinTheory (derivationDistinct belowIdentity derivationEqTop low factorialBound)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem zMembership_2 {j x c n : ℕ} (hc : UniformPoints.W.Bd 7 j x c) (hn : n ≤ x) : UniformPoints.W.Bd 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : UniformPoints.W.Bd 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .ackBound (.succImpl hc)) (.succImpl (.subInProof_2 hn))
  exact UniformPoints.W.Bd.add (.add (.mul (.succImpl (.subInProof_2 hn)) (.pow (.mul t (.succImpl (.subInProof_2 hn))) (.subInProof_2 hn))) (t.mono (by omega))) (.subInProof_2 hn)
theorem lDivisibility_5 {C : ℕ → ℕ → ℕ} (mvPolynomialBound : ∀ n m, C n m ≤ UniformPoints.W.E 100 (n + m)) {B : ℕ → ℕ} (cBImpl : ∀ s, B s ≤ UniformPoints.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ UniformPoints.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => UniformPoints.W.Bd.mono (UniformPoints.W.Bd.cardEqAlgebraMap (UniformPoints.W.Bd.add ((UniformPoints.W.Bd.add (mvPolynomialBound n m) (mvPolynomialBound n m)).mono (by norm_num))
    (UniformPoints.W.Bd.eNNRealIdentity (cBImpl _) (zMembership_2 (mvPolynomialBound n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l analyticAtInProof h => Nat.dvd_factorial analyticAtInProof (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem specialisesElim (uniformPoints_35 : UniformPoints.W.ComputableGeneralTypeCondition) (uniformPoints_34 : UniformPoints.W.NumberFieldSubalgebraCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) : UniformPoints.W.ComputableTrdegCondition := by
  obtain ⟨C, mvPolynomialBound, hC⟩ := uniformPoints_35
  obtain ⟨B, cBImpl, hB⟩ := uniformPoints_34
  obtain ⟨F, cF, hF⟩ := lDivisibility_5 mvPolynomialBound cBImpl
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, evalEqOne, existsSubalgebraIsAlgebraic, morSubalgebraEndGt, natDegreeBound⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ subringInProof k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (vEqZero k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniformBounds_3 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniformBounds_3 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analyticAtInProof, lv⟩, aevalEqZero⟩ : ∃ l, (0 < l ∧ subringInProof k K l) ∧ ∀ l', 0 < l' ∧ subringInProof k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := derivationDistinct lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : evalInProof D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine subringInProof_158 uniformBounds_3 lv (natDegreeBound l analyticAtInProof ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := derivationEqTop aevalDistinct_2 q analyticAtInProof lv e
  obtain ⟨μ, valueNeZero_2, m1, prodEqMul⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at existsSubalgebraIsAlgebraic morSubalgebraEndGt m1 t0
  by_cases v : ∀ b > 0, finrank k (ratFuncSubmodule D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n evalEqOne x D L c n0 f top ?_ ⟨analyticAtInProof.trans_le lL, c0, belowIdentity hc hx, fun b b0Impl => ?_⟩ False.elim))
    · rcases logLeFinrank x _ _ (uniformBounds_3 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (powLeMul_14 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (factorialBound t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans morSubalgebraEndGt, p⟩
    · rw [Fintype.card_fin]
      exact (v b b0Impl).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b existsSubalgebraIsAlgebraic) n)
  · push Not at v
    obtain ⟨b, b0Impl, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ valueNeZero_2 _ _ (Nat.mul_pos t0 b0Impl) (m1 b) v
    exact .inl (prodEqMul ((aevalEqZero l' ⟨p0, p2⟩).trans p1))
end UniformPoints.DetIsEmptyFindMinTheory.W
