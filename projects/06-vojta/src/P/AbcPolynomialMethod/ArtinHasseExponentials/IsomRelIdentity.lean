import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_80

def isomRelIdentity {α : Type} : submoduleInProof_6 α → List α
  | .atom a => [a]
  | .sup x y => isomRelIdentity x ++ isomRelIdentity y
  | .inf x y => isomRelIdentity x ++ isomRelIdentity y

theorem forAllDataMembership {α : Type} (x : submoduleInProof_6 α) : x.ForAllDataInProof (· ∈ isomRelIdentity x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end PrimeNeZeroCondition_80

open PrimeNeZeroCondition_80 in
theorem depTransport (h₁ : PrimeNeZeroCondition_67) (h₂ : SubmoduleLatticeHomCondition) : PrimeNeZeroCondition_80 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hZImpl hw
  obtain ⟨E, hE, isOpenMemTarget⟩ := hc.transport (τ := fun _ : Fin (isomRelIdentity x).length => G.matrixInProof_2 dep) Z (Matrix.of w)
    (fun i => matrixMatrix_11 dep ((isomRelIdentity x).get i).y)
    (fun i => G.wt dep ((isomRelIdentity x).get i).s ((isomRelIdentity x).get i).t) hZImpl hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixMatrix_11 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.finrankIdentity dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := isOpenMemTarget ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (forAllDataMembership x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((isomRelIdentity x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
