module
public import P.SmallPlaneModels.AdmissibleFamilies.DenMinpolyCondition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem InfiniteGoodLinesPivotData.prodIdentity_34 {s : BasisBranchData} (inf good : Bool) {L : Set s.ArithmeticCarrierCarrier}
    {c : Fin (branchInProof s.σ.g 4) → s.ArithmeticCarrierCarrier} (hc : ∀ l, c l ∈ L)
    {γ : Fin (branchInProof s.σ.g 4) → Fin (branchInProof s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.irredInProof * s.β.d)
    {i : Fin (branchInProof s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.logInProof_14) :
    ∃ t : InfiniteGoodLinesPivotData s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : BranchCarrierCarrier s.σ.g → K) l,
        ∏ j, u j ^ (t.eeInProof l j : ℕ) = ∏ a, u (s.inlTwoLe a) ^ γ l a := by
  let e : Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.inlTwoLe a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.irredInProof * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            eeInProof := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            contDiffEqFderiv := fun l a j => ⟨e l j + if j = s.inlTwoLe a then 1 else 0, by
              have := he l j
              show _ < s.σ.irredInProof * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            coneInProof_12 := hc
            hAddIdentity_4 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.inlTwoLe a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem InfiniteGoodLinesPivotData.univLeAdd {s : BasisBranchData} (inf good : Bool) {L : Set s.ArithmeticCarrierCarrier}
    {c : Fin (branchInProof s.σ.g 4) → s.ArithmeticCarrierCarrier} (hc : ∀ l, c l ∈ L) {γ : Fin (branchInProof s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.irredInProof * s.β.d) {i : Fin (branchInProof s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.logInProof_14) :
    ∃ t : InfiniteGoodLinesPivotData s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : BranchCarrierCarrier s.σ.g → K) l, ∏ j, u j ^ (t.eeInProof l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.irredInProof * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            eeInProof := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            contDiffEqFderiv := fun l a j => ⟨e l j + if j = s.inlTwoLe a then 1 else 0, by
              have := he l j
              show _ < s.σ.irredInProof * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            coneInProof_12 := hc
            hAddIdentity_4 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem BasisBranchData.mulLeLog_3 (s : BasisBranchData) :
    s.σ.irredInProof * s.β.d * (4 * s.irredInProof_3) ≤ s.logInProof_14 ∧
      4 * s.irredInProof_3 + s.σ.irredInProof * s.β.d ≤ s.logInProof_14 ∧
      s.σ.irredInProof * s.β.d * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) ≤ s.logInProof_14 := by
  have hk : 1 ≤ Fintype.card (BranchCarrierCarrier s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.irredInProof := by
    have := s.σ.two_le
    unfold DepTauCardDepData.irredInProof
    omega
  have hy : 1 ≤ s.irredInProof_3 := by
    have : 1 ≤ s.σ.irredInProof ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold BasisBranchData.irredInProof_3
    omega
  have hW : 4 * s.irredInProof_3 ≤ (8 * s.σ.irredInProof + 2) * s.irredInProof_3 := Nat.mul_le_mul_right _ (by omega)
  show s.σ.irredInProof * s.β.d * (4 * s.irredInProof_3) ≤ Fintype.card (BranchCarrierCarrier s.σ.g) * (s.σ.irredInProof * s.β.d + 1) *
      ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) ∧
    4 * s.irredInProof_3 + s.σ.irredInProof * s.β.d ≤ Fintype.card (BranchCarrierCarrier s.σ.g) * (s.σ.irredInProof * s.β.d + 1) *
      ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) ∧
    s.σ.irredInProof * s.β.d * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) ≤
      Fintype.card (BranchCarrierCarrier s.σ.g) * (s.σ.irredInProof * s.β.d + 1) * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3)
  generalize (8 * s.σ.irredInProof + 2) * s.irredInProof_3 = W at hW ⊢
  generalize s.σ.irredInProof * s.β.d = x
  generalize s.irredInProof_3 = y at hy hW ⊢
  generalize Fintype.card (BranchCarrierCarrier s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) {f : BranchCarrier s.σ.g → X.K}

theorem fieldIdentityIdentity_5 (hf : ∀ i, f i ∈ X.bijectiveKer i.1.1) (t : InfiniteGoodLinesPivotData s) (sc : BranchCarrierCarrier s.σ.g → X.F)
    (l a : Fin (branchInProof s.σ.g 4)) :
    C.matrixInProof_319 f t sc l a = ((C.fieldIdentity (t.line l)).aevalIdentityTrace
      ((C.fieldIdentity (t.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.eeInProof l c : ℕ))).coeff (t.index l) * sc (s.inlTwoLe a) := by
  have hprodImpl : ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.contDiffEqFderiv l a c : ℕ) =
      sc (s.inlTwoLe a) • ((C.fieldIdentity (t.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.eeInProof l c : ℕ)) := by
    simp_rw [t.hAddIdentity_4, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.fieldIdentity (t.line l)).RelIndexCondition ((C.fieldIdentity (t.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.eeInProof l c : ℕ)) :=
    ((C.fieldIdentity_4 hf (t.line l) (s.inlTwoLe a)).mul
      (Frame.sumMulUniv (fun c => (C.fieldIdentity_4 hf (t.line l) c).smul (sc c)) _)).1
  show ((C.fieldIdentity (t.line l)).aevalIdentityTrace (∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.contDiffEqFderiv l a c : ℕ))).coeff
    (t.index l) = _
  rw [hprodImpl, Frame.aevalAevalCEq hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem mulIdentity_424 (hf : ∀ i, f i ∈ X.bijectiveKer i.1.1) (t : InfiniteGoodLinesPivotData s) {sc : BranchCarrierCarrier s.σ.g → X.F}
    (hscImpl : ∀ a, sc (s.inlTwoLe a) ≠ 0) {M : Matrix (Fin (branchInProof s.σ.g 4)) (Fin (branchInProof s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.fieldIdentity (t.line l)).aevalIdentityTrace
      ((C.fieldIdentity (t.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.eeInProof l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.matrixInProof_319 f t sc = 1 ∧ ∀ a j, sc (s.inlTwoLe a) * N a j = M a j := by
  have htwImpl : C.matrixInProof_319 f t sc = (Matrix.of fun l a => ((C.fieldIdentity (t.line l)).aevalIdentityTrace
      ((C.fieldIdentity (t.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.eeInProof l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (branchInProof s.σ.g 4)) (Fin (branchInProof s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.inlTwoLe a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.fieldIdentityIdentity_5 hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.inlTwoLe a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [htwImpl, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hscImpl a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hscImpl a), one_mul]

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
