import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.AevalRenameCardEqFintypeCard
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EffectiveElimination.B
open MvPolynomial EffectiveEliminationInputs.EffectiveForm EffectiveEliminationInputs.PolynomialElimination Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.matrixEqFinitePlace (h : 3 * g + 5 ≤ k) : arithmeticInProof_13 (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : arithmeticInProof_13 (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem FamImpl.algebraMapMemEval (F : FamImpl g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, EffectiveEliminationInputs.EffectiveForm.Bounded k (p i) ∧ constantCoeff (p i) = 0) (f : AtTopHQCondition fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, EffectiveEliminationInputs.EffectiveForm.Bounded (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.algebraMapMemEval i
  obtain ⟨P, o, s, e⟩ := F.mvPolynomialEqZero (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, b1Impl, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := matrixEqFinitePlace h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : EffectiveEliminationInputs.EffectiveForm.Bounded K P := boundedDegree_10 s
  have rootsInProof_2 : EffectiveEliminationInputs.EffectiveForm.Bounded (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (supportLeCard o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, boundedDegree_10 ((fromBlocksIdentity _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 rootsInProof_2 p fun i => (b i).1) ?_, (polynomialIdentity_3 (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := xBound_2 0 K
  have : k ≤ T 0 K := cardLeMinpoly 0
  have : Nat.card (Option σ) ≤ T 0 K := cardLeMinpoly 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine cMFieldProperties 8 0 ?_
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem FamImpl.sMemEval (F : FamImpl g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, EffectiveEliminationInputs.EffectiveForm.Bounded k (p i) ∧ constantCoeff (p i) = 0) → (AtTopHQCondition fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, EffectiveEliminationInputs.EffectiveForm.Bounded (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := matrixEqFinitePlace h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := algebraicIndependentGt_3 (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.algebraMapMemEval (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, boundedDegree_10 r (unfoldContainsSpecialLinearLe le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.mvPolynomialEqZero (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, b0Impl, b1Impl, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := mvPolynomialEqAeval o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨boundedDegree_10 (boundedDegree_17 (boundedDegree_10 (b i).1)
        (boundedDegree_11 (boundedDegreeMvPolynomial_6 (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem evalGt : CharZeroFamCondition_2 := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.sMemEval _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨boundedDegree_10 (mvPolynomialBound_3 i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, boundedDegree_10 b (boxInProof (addBound_16 (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
  exact cMFieldProperties 10 0 (.pow (.add (.mul .ackBound x) .ackBound) (.pow (.add (.mul .ackBound (.pow (.add (.mul .ackBound x) .ackBound) .ackBound)) .ackBound) (.subInProof_2 (cardLeMinpoly 0))))

end EffectiveElimination.B
