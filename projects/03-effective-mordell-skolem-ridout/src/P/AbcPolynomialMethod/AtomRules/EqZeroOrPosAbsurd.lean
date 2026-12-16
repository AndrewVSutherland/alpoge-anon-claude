import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem RelativeInequalityAtArithmeticData.valueNonpos_33 (L : RelativeInequalityAtArithmeticData T s m dp w ε) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixImpl r f S S' ≤ 0 := by
  have h0 : RealValuedLattice.rel S S' = 0 := by simp [RealValuedLattice.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBound_2 r hr f hf S S'

theorem eqZeroOrPosAbsurd_2 : ArithmeticOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argumentInProof_2 atomInProof_2 atomInProof_3 ihxInProof_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneIdentity_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : submoduleInProof_6 (RelativeInequalityAt T) := G.UltrafilterTendstoAtTopRepData.M T.dep s (V := Pt T)
  set O : submoduleInProof_6 (RelativeInequalityAt T) := G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s (V := Pt T)
  set Y : submoduleInProof_6 (RelativeInequalityAt T) := .atom (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : submoduleInProof_6 (RelativeInequalityAt T) := .atom (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxInProof_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T none a) :=
    argumentInProof_2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomInProof_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : subalgebraMvPolynomial_2 (M ⊓ Y) + subalgebraMvPolynomial_2 O ≤ w := by
    have h : subalgebraMvPolynomial_2 (M ⊓ Y) + subalgebraMvPolynomial_2 O ≤ 7 * m ^ 2 * 1 := atomInProof_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : subalgebraMvPolynomial_2 M + subalgebraMvPolynomial_2 Y' ≤ w := by
    have h : subalgebraMvPolynomial_2 M + subalgebraMvPolynomial_2 Y' + subalgebraMvPolynomial_2 O ≤ 7 * m ^ 2 * 1 :=
      atomInProof_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixImpl r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valuationPrimesLeAdd_2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valuationPrimesLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submoduleMemSupRightMem := L.addBound_25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBound_25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [submoduleInProof_6.evalIdentity_20, submoduleInProof_6.evalIdentity_23] at cardBound_14 cardBound_43 split meet
  have hLeTransIdentity_51 : ε ≤ w * ε := by nlinarith
  show L.ixImpl r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end Arithmetic.E.AtomRulesTheory
