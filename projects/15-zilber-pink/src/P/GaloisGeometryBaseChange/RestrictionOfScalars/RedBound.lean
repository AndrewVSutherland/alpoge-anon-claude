module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework


namespace EMapToFTheory

theorem matrixIdentity_584 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    matrixInProof_108 ω ι κ' * intMatrixCast (AlgebraicClosureZMod P) (idealMemAdjoin ω t) = t.map ι * matrixInProof_108 ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : AlgebraicClosureZMod P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, matrixInProof_108, intMatrixCast, Matrix.map_apply, idealMemAdjoin, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end EMapToFTheory

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem redBound_2 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : evalIdentity_4.W.M.Sub κ) :
    (evalIdentity_4.resSub ω ι S).map (t.map ι) ≤ evalIdentity_4.resSub ω ι (S.map (toF t)) := by
  have hred := (A.map_red_le_and_rel_le P (idealMemAdjoin ω t) (evalIdentity_4.e κ S)).1
  have hF : idealMemAdjoin b (toF t) = intMatrixCast ℚ (idealMemAdjoin ω t) := toFCast ω b hb t
  unfold NumberFieldBasisFinrankActData.resSub
  rw [evalIdentity_4.e_map, hF, SubmoduleSystem.Sub.hIdentity, ← EMapToFTheory.matrixIdentity_584, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ hred

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
