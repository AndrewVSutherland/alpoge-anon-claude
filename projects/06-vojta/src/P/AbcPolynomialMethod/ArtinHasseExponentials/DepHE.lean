import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm

private theorem evalIdentity_480 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : submoduleInProof_6 α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [submoduleInProof_6.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [submoduleInProof_6.eval, ih, ih', hinf]

theorem depHE (h : PrimeNeZeroCondition_67) : PrimeNeZeroCondition_73 := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hEImpl
  obtain ⟨g, hg⟩ := ResidueGeometry.LevelLift.algebraicNumbersEqConj hE hEImpl
  have hLocIdentity_60 : (fun α => moveVar g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.DepTightData dep (ι → WittVectorSubfieldCarrier p), subInProof_29 ξ E' (matrixDep_12 dep) σ a =
      (W.act.hom g).app Unit (subInProof_29 ξ E (matrixDep_12 dep) σ a) := by
    intro a
    have frame : OrthonormalCondition (Matrix.of (G.finrankIdentity dep a.y (matrixDep_12 dep))) := (h p dep a.y (matrixDep_12 dep)).1
    simp only [subInProof_29]
    rw [← hLocIdentity_60, ← hc.matrixNeZero.zMod_5 E _ _ g hE frame]
    rfl
  have word : x.eval (subInProof_29 ξ E' (matrixDep_12 dep) σ) =
      (W.act.hom g).app Unit (x.eval (subInProof_29 ξ E (matrixDep_12 dep) σ)) := by
    rw [← evalIdentity_480 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.rank_act g Unit _).symm

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
