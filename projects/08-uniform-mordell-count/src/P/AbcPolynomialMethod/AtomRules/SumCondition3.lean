import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem relMulLeMulOfNonnegRight (hVolumeBound : ArithmeticPrimeCondition_2) (isOpenInProof_31 : ArithmeticOrderReductionHypotheses_2) (injectiveAlgebraMap_27 : LatticeRelCondition) {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RelativeInequalityAtArithmeticData T s m dp w ε) (hH : OrderReductionHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} (ζ : Ultralimits.BotStepLinesCases W T.n)
    (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hRed : L.DepForAllDataCondition_2 T (uniformMordellCountSharpEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) (h₁ : up T s b u ∈ uniformMordellCountSharpEqRoot T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ uniformMordellCountSharpEqRoot T s) :
    |RealValuedLattice.rel (L.ev T b u) (L.ev T b' u') - RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' u) (G.subInProof_4 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have univInvFun := (isOpenInProof_31 T s m hH).1
  have heightLeFinrank : ∀ x ∈ uniformMordellCountSharpEqRoot T s, (subalgebraMvPolynomial_2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (univInvFun x hx).2 hw) hε
  have e₁ := le_trans (hRed _ h₁) (heightLeFinrank _ h₁)
  have e₂ := le_trans (hRed _ h₂) (heightLeFinrank _ h₂)
  rw [hVolumeBound T s p W ζ σ E y' hy b u, hVolumeBound T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (injectiveAlgebraMap_27 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem sumCondition_4 : SumCondition_4 := by
  intro hVolumeBound isOpenInProof_31 injectiveAlgebraMap_27 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy hRed r hr
  have hmem := (isOpenInProof_31 T s m hH).2.2 r hr
  have key := relMulLeMulOfNonnegRight hVolumeBound isOpenInProof_31 injectiveAlgebraMap_27 L hH hε hw ζ σ E y' hy hRed
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end Arithmetic.E.AtomRulesTheory.filterInProof
