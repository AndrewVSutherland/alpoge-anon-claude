module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.AlgebraicIndependentElim

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

private theorem aevalIdentity_886 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (x : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply,
      Finset.mul_sum]
    simp [mul_ite, apply_ite (aeval x), add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  have hidImpl : id ≤ G := fun b => by
    have := hG.1.2 b
    have : b < (b + 2) ^ (b + 2) := by
      calc b < b + 2 := by omega
        _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    simp only [id]; omega
  have h1 : g + 1 ≤ G g := by
    have := hG.1.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1.1 h1
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hidImpl (by norm_num) g
    _ ≤ G' g := hG.2 g

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

private theorem valueNeZero_36 {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℚ K K) {u : Fin s → K} (hu : matrixDet_2 D u ≠ 0) (i : Fin s) : u i ≠ 0 :=
  fun h0 => hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

theorem liftCondition_8 : LiftCondition_89 := by
  intro G G' hG bGt g X τ γ ι _ _ _ y c w hS η η' i₀ heightLeFinrank hη existsCongr heq
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, τ, y, hS.indep⟩
  have hcard := hS.card_le
  have hc : E.FamImpl (g + 1) c := ⟨by change Fintype.card τ ≤ g + 1; omega, by omega,
    fun j => algOfSize (by omega) (hS.size.1 j)⟩
  have hzf : E.FamImpl (g + 1) z := ⟨by change Fintype.card τ ≤ g + 1; omega,
    by simp only [Fintype.card_option, Fintype.card_fin]; omega, fun o => by
      cases o with
      | none => exact algOfSize (by omega) (heightLeFinrank i₀).2
      | some i => exact algOfSize (by omega) (heightLeFinrank i).1⟩
  have hDepPos_3 : ¬ AlgebraicIndependent (gen c) z := by
    intro hind
    rw [← hS.base] at hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin]
      at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  obtain ⟨P, hPb, hP0, j, hj⟩ := bGt.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc hzf hDepPos_3
  have logHeightLeFinrank : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, derivationInProof_2 c z Q = aeval (Sum.elim c z) Q :=
    fun _ => rfl
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have h := aevalIdentity_886 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at h
    have hc0 : ∀ k, X.D a (c k) = 0 := fun k =>
      X.vertical a _ (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hc0, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h.symm
  obtain ⟨hidImpl, hzeroImpl⟩ := MvPolynomialPolynomialRootClsData.matrixMulVecEq X.D η η' i₀ hη existsCongr heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (hzeroImpl h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hidImpl
    exact hnone ((mul_eq_zero.mp hidImpl).resolve_left
      (mul_ne_zero existsCongr (valueNeZero_36 X.D existsCongr i₀)))
  refine ⟨P, boundedDegree (leAddRightLeSelfPowLe hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [logHeightLeFinrank]; exact hP0
  · rw [logHeightLeFinrank]; exact hnone
  · rw [logHeightLeFinrank]; exact hsome
  · rw [logHeightLeFinrank, logHeightLeFinrank]; exact hidImpl

end Arithmetic.V.EffectiveForm.Field
