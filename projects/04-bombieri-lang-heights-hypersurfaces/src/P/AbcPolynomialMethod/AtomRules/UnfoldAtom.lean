import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RealValuedLattice 𝔏] {a b : 𝔏} (hab : a ≤ b) : RealValuedLattice.rel a b = 0 := by
  simp [RealValuedLattice.rel, inf_eq_left.mpr hab]

theorem unfoldAtom : ArithmeticOrderReductionHypotheses_9 := by
  unfold ArithmeticOrderReductionHypotheses_9 ArithmeticOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneIdentity_19 epInProof_3 _ atomInProof_2 hRS hW ruleInProof_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubmodule_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixIdentity_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflIdentity_9 : subalgebraMvPolynomial_2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := epInProof_3 T s m hH f.P hMatrixIdentity_10
  have hAtomIdentity := epInProof_3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have heightLeFinrank : subalgebraMvPolynomial_2 (up T s false f.P) + subalgebraMvPolynomial_2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomInProof_2 T s m hH false f.P
    have h2 := atomInProof_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : subalgebraMvPolynomial_2 (submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * subalgebraMvPolynomial_2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflIdentity_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBound_25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBound_2 r hr f hf (P ⊓ O) K
  have hValueIdentity_4 : P ⊓ O ≤ K := (ruleInProof_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueIdentity_4, mul_zero] at e2
  have e3Impl := L.valuationPrimesLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBound_25 r hr f hf S aevalMemSubmodule_2 O
  have e5 := L.finBound_2 r hr f hf S P
  have e6 := L.finBound_2 r hr f hf S aevalMemSubmodule_2
  have e7Impl := hOneIdentity_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomIdentity heightLeFinrank
  change L.ixImpl r f S (P ⊓ O) ≤ L.ixImpl r f S P + L.ixImpl r f S O + L.io P O at e3Impl
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixImpl r f S K ≤ c * (RealValuedLattice.rel S P + RealValuedLattice.rel S aevalMemSubmodule_2) + 10 * w * ε
  rw [mul_add]
  linarith

end Arithmetic.E.AtomRulesTheory
