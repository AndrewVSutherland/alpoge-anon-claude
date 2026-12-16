import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinearImpl Z) {P : MvPolynomial σ ℂ}
include z
theorem aevalInProof_7 (l : Fintype.card σ ≤ Z) (p : matrixInProof_9 Z P) {x : σ → ℂ} (s : ∀ i, IsAlgebraicSubringCondition Z (x i)) : IsAlgebraicSubringCondition (A 1 Z) (eval x P) := by
  classical
  have : mulIdentity (cardGt z) (Fintype.card σ) 0 := ⟨l⟩
  have : CsImpl ℂ (cardGt z) x 0 := ⟨fun i => s i.1⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt z) p
  exact impOfNatLe (K.integralBound (K := ℂ) (cardGt z) 99 (b := eval x P) (by decide) ()) (cardGtMvPolynomial z 99)
theorem aevalEqPderiv (p : matrixInProof_9 Z P) (o : σ) : matrixInProof_9 (A 1 Z) (pderiv o P) :=
  AckLeAckLtAckRightTheory.matrixInProof_46 (primePadicAlgCl_2.matrixDerivative p (le_trans (by decide) z) o) (((cardGt z).mulEqDiagonal 0 4).trans (cardGtMvPolynomial z 1))
theorem mulIdentityCardGt_4 (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, IsAlgebraicSubringCondition Z (b i)) : IsAlgebraicSubringCondition (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : mulIdentity (cardGt z) n 0 := ⟨l⟩
  have : mulIdentity (cardGt z) w 0 := ⟨l'⟩
  have : ∀ i, CsImpl ℂ (cardGt z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact impOfNatLe (K.integralBound (K := ℂ) (cardGt z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (cardGtMvPolynomial z 99)
theorem detInProof_6 (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, IsAlgebraicSubringCondition Z (a i k)) : IsAlgebraicSubringCondition (A 1 Z) (a.det ^ w) := by
  have : mulIdentity (cardGt z) n 0 := ⟨l⟩
  have : mulIdentity (cardGt z) w 0 := ⟨l'⟩
  have : CsImpl ℂ (cardGt z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact impOfNatLe (K.integralBound (K := ℂ) (cardGt z) 99 (b := a.det ^ w) (by decide) ()) (cardGtMvPolynomial z 99)
theorem polynomialMonomial (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : IsAlgebraicSubringCondition Z u) (e : t ^ w = u) : IsAlgebraicSubringCondition (A 2 Z) t := by
  have : mulIdentity (cardGt z) w 0 := ⟨l⟩
  have : CsImpl ℂ (cardGt z) u 0 := ⟨fun _ => s⟩
  have evalIdentity_4 : addSubmonoidInProof ℂ ((cardGt z).mvPolynomialInProof_3 99) fun p : Unit × ℂ => p.2 ^ w - u := natDegreeNeEval_2 _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact impOfNatLe (ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit ℂ _ ((cardGt z).factorialBoundIdentity 99) (Nat.zero_le _) (subgroupEquivEval _ _ 99) () t (·.elim) (polynomialNotForall evalIdentity_4 (sub_eq_zero.2 e) n) ())
    ((monotoneInProof_9 1 (cardGtMvPolynomial z 99)).trans_eq (addIdentity_20 1 1 Z))
omit [Fintype κ] in
theorem powBoundInProof_433 (l : w ≤ Z) {x : κ → ℂ} (h : expAevalIdentity Z x) : expAevalIdentity (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := detInProof_6 z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
