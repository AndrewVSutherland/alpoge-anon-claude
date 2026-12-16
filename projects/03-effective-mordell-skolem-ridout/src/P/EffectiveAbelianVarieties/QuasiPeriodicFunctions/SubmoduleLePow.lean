import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

theorem submoduleLePow_4 {N g : ℕ} (inlInr_2 : N ≠ 0) : {y : ZmultiplesCarrier (Fin g) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin g) | N • y = 0}.Finite ∧
    {y : ZmultiplesCarrier (Fin g) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : ZmultiplesCarrier (Fin g) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin g) | N • y = 0} ⊆
      Set.range fun b : toLexInProof (Fin g) N => (natDegreeEqEval b : ZmultiplesCarrier (Fin g) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 inlInr_2 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ThetaConstants.repEqZero

end
