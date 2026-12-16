import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.RangeIsAlgClosedCondition
open MvPolynomial ValInvImpTheory PureShimuraBounds.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem elimBound {β : Type} [LstSubgroupCondition ℂ β] (B : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ R) {S : β → Prop} (h : ElimCardValuationSubringCondition R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ MvPolynomialMatrixCondition ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, contDiffAtEqFderiv ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (ForAllDataInProof.intermediateFieldInProof_10 _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ (factorialBound B) (c0 _) (powIdentity_2 c) _ _ nofun k.2⟩
def IsSymmSubCondition (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem subIsSymm {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : ContainsSpecialLinearImpl R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : ElimCardValuationSubringCondition R Z) (a : ∀ t, IsAlgebraicSubringCondition R (p₀ t))
    (u : ∀ f t, matrixInProof_9 R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : IsSymmSubCondition Z p₀ φ b P Q) :
    ∃ P Q, (matrixInProof_9 (A 4 R) P ∧ ∀ t r, matrixInProof_9 (A 4 R) (Q t r)) ∧ IsSymmSubCondition Z p₀ φ b P Q := by
  have : mulIdentity (cardGt B) (Fintype.card ι) 0 := ⟨n⟩
  have : mulIdentity (cardGt B) N 0 := ⟨n'⟩
  have : mulIdentity (cardGt B) j 0 := ⟨l⟩
  obtain ⟨x, x1, x2Impl⟩ := elimBound (β := Option (ι × Fin (N + 1)) → subringInProof_17 ι j → ℂ) (factorialBound B) (containsSpecialLinearIntermediate B _)
    (S := fun x => IsSymmSubCondition Z p₀ φ b (valuationLtOne_3 (x none)) fun t r => valuationLtOne_3 (x (some (t, r)))) (by
      have := (logDet.subringLinearMap (s := cardGt B) h).comp
      have : CsImpl ℂ (cardGt B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => valuationSubringInProof.aevalEqEval (s := cardGt B) (u f t)
      unfold IsSymmSubCondition
      exact addSubmonoidImp B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (finsuppAntidiagIffDegree m)) (by
        simpa only [Option.elim, subringEqP d.1, fun t r => subringEqP (d.2 t r)] using s)
  rw [addIdentity_4, addIdentity_4] at x2Impl
  have psImpl : ∀ o, matrixInProof_9 (A 4 R) (valuationLtOne_3 (x o)) := fun o => matrixInProof_211 (fun m => x2Impl (o, m, ())) (evalGtIdentity B (powIdentity_2 n) (powIdentity_2 l))
  exact ⟨_, _, ⟨psImpl none, fun _ _ => psImpl _⟩, x1⟩
end PureShimuraBounds.submoduleInProof_11.RangeIsAlgClosedCondition
