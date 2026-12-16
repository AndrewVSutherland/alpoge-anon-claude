module

public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
import P.Framework.PointHyperplaneModels.SL2Representations.TorJoin
import P.Framework.PointHyperplaneModels.SL2Representations.ComputableGtTail
import P.Framework.PointHyperplaneModels.SL2Representations.AdjoinRootMaximalIdeal
import P.Framework.PointHyperplaneModels.SL2Representations.MatrixIdentity

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
theorem SubalgebraEndUZeroStabData.stepLePow (S : SubalgebraEndUZeroStabData M) : ∃ S' : SpecialLinearGroupSubalgebraEndOne M, S'.toSubalgebraEndUZeroStabData = S := by
  obtain ⟨ρ, hu, hvImpl, hd⟩ := S.idealBound_2
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (hvImpl β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem SubalgebraEndUZeroStabData.isFiniteMeasureIdentity (S : SubalgebraEndUZeroStabData M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.DerivationIntermediateFieldCondition O ∧ FiniteMassSubmoduleSystem.rank O ≤ ε ∧ S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank n ≤ O ∧ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.existsEventuallyGeAtTopAnd hε
  exact ⟨S.computableGtTail N, N, S.iciIdentityIioIdentity N, hN, S.iciIdentityISupLe N, S.iioIdentityISupLe N⟩

namespace SpecialLinearGroupSubalgebraEndOne
variable (S : SpecialLinearGroupSubalgebraEndOne M)
omit [Infinite K]

private theorem unitsMorGtEq (α : K) : S.ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α := Units.ext (S.hRangeIdentity_2 α)
private theorem morGtIdentity_19 (β : K) : S.ρ (specialLinearGroup β) = S.morGt β := Units.ext (S.hRangeIdentity β)
private theorem valuationIdentity_208 {u : M.toSubmoduleSystem.subalgebraEndˣ} (h : u • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.w₀) :
    subalgebraEndStep u S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 = S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 := xIdentity_29 fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem stabInProof_9 {T : M.Sub Unit} (h : S.DerivationIntermediateFieldCondition T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.ackMembership]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (subgroupClosure (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, unitsMorGtEq, morGtIdentity_19, SubalgebraEndUZeroStabData.mvPolynomialEqDet, SubalgebraEndUZeroStabData.morGt, ← SubalgebraEndSignDegStabData.unitsEq]
    exacts [⟨h.stabInProof_17 α, h.stabInProof_17 (-α)⟩, ⟨h.stabInProof_14 α, h.stabInProof_14 (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem valuationIdentity_37 : S.isWeightedHomogeneousIffFilter (0 : K) = S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 :=
  (congrArg (subalgebraEndStep · _) (S.unitsMorGtEq 0)).trans (S.valuationIdentity_208 (S.wIdentity_24 _))

theorem onePointIdentity_13 : S.isWeightedHomogeneousIffFilter OnePoint.infty = S.toSubalgebraEndIdemSupportIdentityData_2.w' := L2Filtration.ext (funext fun a => by
  rw [isWeightedHomogeneousIffFilter, stepIdentity_6, onePointInfty_6]
  simp only [addLeMax_2, map_mul, unitsMorGtEq, morGtIdentity_19]
  exact congrFun (S.morGtEqMatrix one_ne_zero) _)

theorem stepEqSub_4 (a : ℝ) : (S.isWeightedHomogeneousIffFilter (1 : K)).step a = (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank ⌈a - 1 / 2⌉).subInProof_3 (S.u 1) := by
  rw [isWeightedHomogeneousIffFilter, stepIdentity_6]; exact congrArg (SubmoduleSystem.Sub.subInProof_3 · _) (S.hRangeIdentity_2 1)

theorem valuationEqMatrixIdentity (g : SpecialLinearGroup (Fin 2) K) :
    subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 = S.isWeightedHomogeneousIffFilter (matrixIdentity_3 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := gEqMul _ (matrixIdentityEqZero g)
  have hd : S.ρ (specialLinearGroup_2 t) = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := Units.ext (S.hIcoIdentity t)
  conv_lhs => rw [← mul_inv_cancel_left (specialLinearGroup_4 (matrixIdentity_3 (g 0 0) (g 1 0))) g, map_mul, mulIdentity_313]
  rw [S.valuationIdentity_208 (by rw [hb, map_mul, mul_smul, morGtIdentity_19, S.morGtIdentity_3, hd, SubalgebraEndIdemSupportIdentityData_2.torIdentity_5]), isWeightedHomogeneousIffFilter]

private theorem algebraMapEqMatrixDependent {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.isWeightedHomogeneousIffFilter s = subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ∧ S.isWeightedHomogeneousIffFilter s' = subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.w' := by
  obtain ⟨g, hs, hs'⟩ := matrixIdentityIdentity_7 h
  refine ⟨g, by rw [valuationEqMatrixIdentity, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * specialLinearGroup_4 OnePoint.infty
  have e : matrixIdentity_3 (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', onePointInfty_7, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← valuationEqMatrixIdentity, map_mul, mulIdentity_313]; exact congrArg _ S.onePointIdentity_13

theorem valuationSub {s s' : OnePoint K} (h : s ≠ s') : L2Filtration.IsOpposite (S.isWeightedHomogeneousIffFilter s) (S.isWeightedHomogeneousIffFilter s') := by
  obtain ⟨g, hs, hs'⟩ := S.algebraMapEqMatrixDependent h
  rw [hs, hs']; exact stabInProof_18 _ S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_9

theorem matrixIdentityStab {T : M.Sub Unit} (hT : S.DerivationIntermediateFieldCondition T) {s s' : OnePoint K} (h : s ≠ s') :
    L2Filtration.PairingsCancelAt (S.isWeightedHomogeneousIffFilter s) (S.isWeightedHomogeneousIffFilter s') T := by
  obtain ⟨g, hs, hs'⟩ := S.algebraMapEqMatrixDependent h
  rw [hs, hs']; exact matrixIdentity_358 (S.stabInProof_9 hT g) ((S.toSubalgebraEndIdemSupportIdentityData_2.sEqStep_2 T).2 hT.1)

theorem aevalDistinct_4 {O : M.Sub Unit} (hO : S.DerivationIntermediateFieldCondition O) {n : ℕ} (h₁ : S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank n ≤ O)
    (h₂ : S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-n) ≤ O) :
    ∃ S' : SpecialLinearGroupSubalgebraEndOne (sNeMass ⊤ O le_top), S'.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 n ∧ (∀ s, S'.isWeightedHomogeneousIffFilter s = constantCoeffMemRange ⊤ O le_top (S.isWeightedHomogeneousIffFilter s)) ∧
      ∀ T, S.DerivationIntermediateFieldCondition T → S'.DerivationIntermediateFieldCondition (finrankBound ⊤ O le_top Unit T) :=
  ⟨S.adjoinRootMaximalIdeal hO (S.stabInProof_9 hO), S.toSubalgebraEndIdemSupportIdentityData_2.iioIci hO.1 h₁ h₂, S.leTopIdentity hO (S.stabInProof_9 hO),
    fun _ hT => SubalgebraEndUZeroStabData.DerivationIntermediateFieldCondition.adjoinRootMaximalIdeal hO hT⟩

end SpecialLinearGroupSubalgebraEndOne
end ArithmeticProofFramework.ResidueGeometry
