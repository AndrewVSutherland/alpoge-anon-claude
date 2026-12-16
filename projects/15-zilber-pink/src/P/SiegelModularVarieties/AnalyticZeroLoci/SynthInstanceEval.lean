import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.Z.LtAckRightIdLeIterateOfIdLeTheory
open MvPolynomial PureShimuraBounds.K AckLeAckLtAckRightTheory
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : subringInProof_17 S N) : subringInProof_17 κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def EvalSubtypeCondition_2 (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev subringMvPolynomial_2 (κ τ : Type) (N : ℕ) := (subringInProof_17 κ N → ℂ) × (subringInProof_17 κ N → ℂ) × (τ → Fin N → subringInProof_17 κ N → ℂ)
theorem mulIdentityCardGtGt (o : ContainsSpecialLinearImpl N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : ElimCardValuationSubringCondition N V) {g : MvPolynomial κ ℂ}
    (hg : matrixInProof_9 N g) (S : Set κ) (t : τ) : ElimCardValuationSubringCondition (A 1 N) fun p : Unit × subringMvPolynomial_2 κ τ N =>
      EvalSubtypeCondition_2 V g (valuationLtOne_3 p.2.1) (valuationLtOne_3 p.2.2.1) S fun i => valuationLtOne_3 (p.2.2.2 t i ∘ ext S) := by
  have : mulIdentity (cardGt o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : mulIdentity (cardGt o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (logDet.subringLinearMap (s := cardGt o) hV).comp
  have := valuationSubringInProof.aevalEqEval (s := cardGt o) hg
  unfold EvalSubtypeCondition_2
  exact addSubmonoidImp o
theorem evalLeMul_2 (o : ContainsSpecialLinearImpl N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : ElimCardValuationSubringCondition N V) :
    (ElimCardValuationSubringCondition (A 1 N) fun p : Unit × subringMvPolynomial_2 κ τ N => ∃ y, V y ∧ ¬ eval y (valuationLtOne_3 p.2.1) * eval y (valuationLtOne_3 p.2.2.1) = 0) ∧ contDiffAtEqFderiv ℂ (subringMvPolynomial_2 κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : mulIdentity (cardGt o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : mulIdentity (cardGt o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (logDet.subringLinearMap (s := cardGt o) hV).comp
  exact ⟨addSubmonoidImp o, containsSpecialLinearIntermediate o _, containsSpecialLinearIntermediate o _⟩
theorem sMemEval (o : ContainsSpecialLinearImpl N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : ElimCardValuationSubringCondition N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, matrixInProof_9 N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, EvalSubtypeCondition_2 V (g t) a b (S t) (e t)) :
    ∃ a b, matrixInProof_9 (A 4 N) a ∧ matrixInProof_9 (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, matrixInProof_9 (A 4 N) (e i)) ∧ EvalSubtypeCondition_2 V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := evalLeMul_2 o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, contDiffAtEqFderiv ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, x2Impl⟩, r⟩, -⟩ := ForAllDataInProof.intermediateFieldInProof_10 Unit (subringMvPolynomial_2 κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (valuationLtOne_3 p.2.1) * eval y (valuationLtOne_3 p.2.2.1) = 0) ∧ ∀ t, EvalSubtypeCondition_2 V (g t) (valuationLtOne_3 p.2.1) (valuationLtOne_3 p.2.2.1) (S t) fun i => valuationLtOne_3 (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => mulIdentityCardGtGt o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (finsuppAntidiagIffDegree μ), fun μ => b.coeff (finsuppAntidiagIffDegree μ), fun t i μ => (e t i).coeff (finsuppAntidiagIffDegree fun j => μ j.1)) (by
      have : ∀ t i, valuationLtOne_3 ((fun μ : subringInProof_17 κ N => (e t i).coeff (finsuppAntidiagIffDegree fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg valuationLtOne_3 (funext fun μ => congrArg (fun ν => (e t i).coeff (finsuppAntidiagIffDegree ν)) (funext fun j => dif_pos j.2))).trans (subringEqP (he t i))
      simp only [subringEqP ha, subringEqP hb, this]
      exact ⟨n, h⟩)
  have s : MvPolynomialMatrixCondition ℂ (A 4 N) x := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit (subringMvPolynomial_2 κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, matrixInProof_211 (fun μ => s (.inl (μ, ()))) k, matrixInProof_211 (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => matrixInProof_211 (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), x2Impl t⟩⟩

end PureShimuraBounds.Z.LtAckRightIdLeIterateOfIdLeTheory
