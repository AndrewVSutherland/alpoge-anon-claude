import P.AbcPolynomialMethod.AtomRules.EvalIdentity
import P.AbcPolynomialMethod.AtomRules.SumCondition3
import P.AbcPolynomialMethod.AtomRules.RulesForAllData
import P.AbcPolynomialMethod.AtomRules.LeTransPushNeg
import P.AbcPolynomialMethod.AtomRules.RuleUnfold
import P.AbcPolynomialMethod.AtomRules.HokRelativeInequalityAt
import P.AbcPolynomialMethod.AtomRules.RuleForAllData

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable {T : FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : ResidueGeometry.ResidueGaussianGeometry p} {A : Type} [Fintype A]

theorem rulesInProof_8 (L : RelativeInequalityAtArithmeticData T s m dp w ε) (hH : OrderReductionHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : SubmoduleZModCarrier W T.n) (Z : A → MixedSampleSpace → ZMod (p ^ T.n))
    (wr : G.matrixInProof_2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalInProof_33 : ∀ x ∈ uniformMordellCountSharpEqRoot T s, |RealValuedLattice.val (x.eval L.val) -
      RealValuedLattice.val ((x.map (G.DepTightData.map fun v : Pt T => Y v.1)).eval (subInProof_29 ξ Z wr σ))| ≤
        subalgebraMvPolynomial_2 x * ε) :
    ∀ r ∈ T.rules,
      |RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S) (subInProof_57 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) -
          RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S) (subInProof_57 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S)
            (subInProof_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hOneBound_44⟩ := filterInProof.rulesForAllData cardDep relativeInequalityAtDistCondition hokRelativeInequalityAt ruleUnfold filterInProof.ruleForAllData T s m hH
  have heightLeFinrank : ∀ x ∈ uniformMordellCountSharpEqRoot T s, (subalgebraMvPolynomial_2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : submoduleInProof_6 (IhCases T.ι T.V)), up T s b u ∈ uniformMordellCountSharpEqRoot T s →
      (up T s b u ⊓ up T s b' u') ∈ uniformMordellCountSharpEqRoot T s →
      |RealValuedLattice.rel (L.ev T b u) (L.ev T b' u') -
          RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y u) (subInProof_57 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [evalIdentity_255 ξ Z wr σ s Y hY b u, evalIdentity_255 ξ Z wr σ s Y hY b' u']
    exact (relAbsSub _ _ _ _ (w * ε) (w * ε) ((evalInProof_33 _ h₁).trans (heightLeFinrank _ h₁))
      ((evalInProof_33 _ h₂).trans (heightLeFinrank _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hplImpl⟩ := hOneBound_44 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hplImpl f hf).1, key _ _ _ _ hS (hplImpl f hf).2⟩⟩

end Arithmetic.AllDegreesForm
