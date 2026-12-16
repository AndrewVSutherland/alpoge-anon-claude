import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem atomSup : ArithmeticRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) ∧ y.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) := hx
    have hw' : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y ≤ w := hw
    have hok : (submoduleInProof_6.inf x y).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) ∧ y.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (submoduleInProof_6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inlInProof_59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) ∧ y.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) := hx
    have hw' : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y ≤ w := hw
    have hok : (submoduleInProof_6.sup x y).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) ∧ y.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (submoduleInProof_6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inlInProof_59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem hxSubmodule : ArithmeticCondition_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : submoduleInProof_6 (RelativeInequalityAt T), y.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) → y.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (submoduleInProof_6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) ∧ x'.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (submoduleInProof_6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) ∧ x'.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((subalgebraMvPolynomial_2 x : ℝ) + (subalgebraMvPolynomial_2 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end Arithmetic.E.AtomRulesTheory.filterInProof
