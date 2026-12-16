import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11
open Matrix MvPolynomial PureShimura PureShimura.Dt ValInvImpTheory PureShimuraBounds.K
open PureShimura.HeckeWronskians (idealEqFinrank)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem aevalEqCoeff (h : IsAlgebraicSubringCondition R a) : IsAlgebraicSubringCondition (A j R) a := coeffGtLePow h (powIdentity_2 le_rfl)
theorem auImpl (h : IsAlgebraicSubringCondition (A j R) a) (e : j ≤ k := by decide) : IsAlgebraicSubringCondition (A k R) a := coeffGtLePow h (monotoneIterateOfIdLeLtAckRightLe e)
theorem inrGtEqMatrix {P : MvPolynomial σ ℂ} (h : matrixInProof_9 (A j R) P) (e : j ≤ k := by decide) : matrixInProof_9 (A k R) P := AckLeAckLtAckRightTheory.matrixInProof_46 h (monotoneIterateOfIdLeLtAckRightLe e)
theorem intermediateFieldBound (B : ContainsSpecialLinearImpl (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (cardGt B).mvPolynomialInProof_3 i ≤ A (j + 1) R := (cardGtMvPolynomial B i h).trans_eq addEqAck.symm
section
variable (B : ContainsSpecialLinearImpl R)
include B
theorem polynomialEqMatrix (p : IsAlgebraicSubringCondition (A j R) a) (q : IsAlgebraicSubringCondition (A j R) b) : IsAlgebraicSubringCondition (A (j + 1) R) (a * b) :=
  coeffGtLePow (AckLeAckLtAckRightTheory.subringCard_2 p q (coeffEqSupport B (by decide))) (((cardGt (factorialBound B (j := j))).mulEqDiagonal 0 4).trans (intermediateFieldBound _ 1))
theorem addLtR (p : IsAlgebraicSubringCondition (A j R) a) (q : IsAlgebraicSubringCondition (A j R) b) : IsAlgebraicSubringCondition (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ polynomialEqMatrix B p (AckLeAckLtAckRightTheory.subringFderivIdentity q)
theorem cardGtFactorialBound (p : IsAlgebraicSubringCondition (A j R) a) (q : IsAlgebraicSubringCondition (A j R) b) : IsAlgebraicSubringCondition (A (j + 1) R) (a - b) := by
  have : CsImpl ℂ (cardGt (factorialBound B (j := j))) a 0 := ⟨fun _ => p⟩
  have : CsImpl ℂ (cardGt (factorialBound B (j := j))) b 0 := ⟨fun _ => q⟩
  exact coeffGtLePow ((PureShimuraBounds.K.integralBound (K := ℂ) (cardGt (factorialBound B (j := j))) 30 (b := a - b) :) ()) (intermediateFieldBound _ 30)
theorem matrixInProof_44 (p : IsAlgebraicSubringCondition (A j R) a) (q : n ≤ A j R) : IsAlgebraicSubringCondition (A (j + 1) R) (a ^ n) := by
  have := AckLeAckLtAckRightTheory.prodIffFilter (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact coeffGtLePow this (((cardGt (factorialBound B (j := j))).mulEqDiagonal 0 4).trans (intermediateFieldBound _ 1))
theorem evalIdentity_12 {P : MvPolynomial σ ℂ} (p : IsAlgebraicSubringCondition (A j R) a) (q : matrixInProof_9 (A j R) P) : matrixInProof_9 (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ polynomialEqMatrix B p (q.2 m)⟩
theorem finiteDimensionalNeIsIntegral {x : σ → ℂ} (h : CanonicalModels.expAevalIdentity R x) (i i' : σ) : IsAlgebraicSubringCondition (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ addLtR B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem aevalEqSupport {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : matrixInProof_9 (A j R) P) (q : ∀ i, IsAlgebraicSubringCondition (A j R) (v i)) : IsAlgebraicSubringCondition (A (j + 1) R) (eval v P) := by
  classical
  have : mulIdentity (cardGt (factorialBound B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : CsImpl ℂ (cardGt (factorialBound B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt (factorialBound B (j := j))) p
  exact coeffGtLePow ((PureShimuraBounds.K.integralBound (K := ℂ) (cardGt (factorialBound B (j := j))) 30 (b := eval v P) :) ()) (intermediateFieldBound _ 30)
theorem polynomialInProof [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, IsAlgebraicSubringCondition (A j R) (M i l)) : IsAlgebraicSubringCondition (A (j + 1) R) M.det := by
  have : mulIdentity (cardGt (factorialBound B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : CsImpl ℂ (cardGt (factorialBound B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact coeffGtLePow ((PureShimuraBounds.K.integralBound (K := ℂ) (cardGt (factorialBound B (j := j))) 30 (b := M.det) :) ()) (intermediateFieldBound _ 30)
end
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem submoduleCardGt (h : mvPowerSeries_3 D R) (q : MvPolynomialMatrixCondition ℝ R y) (i l) : IsAlgebraicSubringCondition (A 2 R) (D.natDegreeNeEval_2 y i l) ∧ IsAlgebraicSubringCondition (A 2 R) (D.pm y i l) := by
  have : submoduleInProof_25 (cardGt h.1) D.L 0 := ⟨h.2.1⟩
  have : CsImpl ℝ (cardGt h.1) y 0 := ⟨q⟩
  exact ⟨(ForAllDataInProof.algebraicIndependentAlgebraic_2.2.2 _ _ (factorialBound h.1 (j := 1))).2 fun x => AckLeAckLtAckRightTheory.subringMono ((PureShimuraBounds.K.integralBound (K := ℝ) (cardGt h.1) 30 (b := D.natDegreeNeEval_2 y) :) (i, l, x)) (cardGtMvPolynomial _ 30),
    (ForAllDataInProof.algebraicIndependentAlgebraic_2.2.2 _ _ (factorialBound h.1 (j := 1))).2 fun x => AckLeAckLtAckRightTheory.subringMono ((PureShimuraBounds.K.integralBound (K := ℝ) (cardGt h.1) 30 (b := D.pm y) :) (i, l, x)) (cardGtMvPolynomial _ 30)⟩
theorem detInProof_11 (h : mvPowerSeries_3 D R) (q : MvPolynomialMatrixCondition ℝ R y) {α : FlipCondition D.n ℚ} (s : subalgebraInProof_3 R α) : IsAlgebraicSubringCondition (A 3 R) (1 + (idealEqFinrank α - 1) * D.pm y).det := by
  have B := factorialBound h.1 (j := 2)
  have : mulIdentity (cardGt B) D.n 0 := ⟨powIdentity_2 h.2.1.1⟩
  have : CsImpl ℂ (cardGt B) (D.pm y) 0 := ⟨fun i => (submoduleCardGt h q i.1 i.2.1).2⟩
  have : CsImpl ℂ (cardGt B) (idealEqFinrank α) 0 := ⟨fun i => aevalEqCoeff (P.algebraMapIff_2 (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact coeffGtLePow ((PureShimuraBounds.K.integralBound (K := ℂ) (cardGt B) 30 (b := (1 + (idealEqFinrank α - 1) * D.pm y).det) :) ()) (intermediateFieldBound _ 30)

theorem existsEqOfNatOfZeroLeSumNonneg (e : R ≤ R') : FractionRingMvPolynomialCarrier R ≤ FractionRingMvPolynomialCarrier R' := IntermediateField.adjoin.mono _ _ _ fun _ h => coeffGtLePow h e
theorem MatrixLogIsOfFinAddOrderCondition.up {K} (h : MatrixLogIsOfFinAddOrderCondition K R) (e : R ≤ R') : MatrixLogIsOfFinAddOrderCondition K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem matrixInProof_16.up {K K' q} {α g : FlipCondition n ℚ} (h : matrixInProof_16 K q α g) (e : K ≤ K') : matrixInProof_16 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem castLeMatrix (h : mvPowerSeries_3 D R) (e : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => AckLeAckLtAckRightTheory.subringMono (h.2.2 i) e⟩
theorem subgroupEquiv_23 (h : CanonicalModels.subgroupEquiv_3 D R y) (e : R ≤ R') : CanonicalModels.subgroupEquiv_3 D R' y := ⟨h.1, fun i => AckLeAckLtAckRightTheory.subringMono (h.2 i) e⟩

def addSubgroupInProof_6 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem addSubgroupInProof_6.const (n : ℕ) : addSubgroupInProof_6 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem addSubgroupInProof_6.idImpl : addSubgroupInProof_6 1 fun X => X := fun _ _ => (pow_one _).ge
theorem addSubgroupInProof_6.mul (h : addSubgroupInProof_6 c f) (h' : addSubgroupInProof_6 c' g) : addSubgroupInProof_6 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem addSubgroupInProof_6.add (h : addSubgroupInProof_6 c f) (h' : addSubgroupInProof_6 c' g) : addSubgroupInProof_6 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem addSubgroupInProof_6.pow (h : addSubgroupInProof_6 c f) (n : ℕ) : addSubgroupInProof_6 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end PureShimuraBounds.submoduleInProof_11
