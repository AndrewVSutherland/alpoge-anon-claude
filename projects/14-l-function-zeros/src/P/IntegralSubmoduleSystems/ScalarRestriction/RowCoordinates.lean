module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

attribute [local instance 2000] Pi.Function.module SubmoduleSystem.mod

def LstSubgroupCondition {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance instAddCommGroupInProof_2 {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (LstSubgroupCondition ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance instModuleInProof_5 : Module O (LstSubgroupCondition ω W) where
  smul a w := arithmeticAction W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact arithmeticActionEqEval w
  mul_smul a b w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω (a * b)) w =
      arithmeticAction W (Algebra.leftMulMatrix ω a) (arithmeticAction W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact arithmeticActionIdentity _ _ w
  smul_zero a := map_zero (arithmeticAction W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (arithmeticAction W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω (a + b)) w =
      arithmeticAction W (Algebra.leftMulMatrix ω a) w + arithmeticAction W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact arithmeticActionIdentity_5 _ _ w
  zero_smul w := by
    change arithmeticAction W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact arithmeticActionEqZero w

def rowCoordinates (κ : Type) : (κ → LstSubgroupCondition ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowCoordinatesIdentity_2 (x : κ → LstSubgroupCondition ω W) (k : κ) (d : D) : rowCoordinates ω W κ x (k, d) = x k d :=
  rfl

theorem rowCoordinatesEqArithmeticAction (t : Matrix κ' κ O) (x : κ → LstSubgroupCondition ω W) :
    rowCoordinates ω W κ' (arithmeticAction (LstSubgroupCondition ω W) t x) = arithmeticAction W (idealMemAdjoin ω t) (rowCoordinates ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [arithmeticActionEqSum, Fintype.sum_prod_type, rowCoordinatesIdentity_2, arithmeticActionEqSum]
  change (∑ i, (arithmeticAction W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (arithmeticActionEqSum (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem arithmeticActionIdentity_75 (t : Matrix κ' κ ℤ) (x : κ → LstSubgroupCondition ω W) :
    arithmeticAction (LstSubgroupCondition ω W) (toidealMvPowerSeries t : Matrix κ' κ O) x = arithmeticAction (LstSubgroupCondition ω W) t x := by
  funext k
  rw [arithmeticActionEqSum, arithmeticActionEqSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem rowCoordinatesEqArithmeticAction_2 [DecidableEq κ] (a : O) (x : κ → LstSubgroupCondition ω W) :
    rowCoordinates ω W κ (a • x) = arithmeticAction W (idealMemAdjoin ω (a • (1 : Matrix κ κ O))) (rowCoordinates ω W κ x) := by
  rw [← rowCoordinatesEqArithmeticAction, actIdentity, arithmeticActionEqEval]

theorem arithmeticActionIdentity_84 (a : O) (t : Matrix κ' κ ℤ) (x : κ → LstSubgroupCondition ω W) :
    a • arithmeticAction (LstSubgroupCondition ω W) t x = arithmeticAction (LstSubgroupCondition ω W) t (a • x) := by
  rw [← arithmeticActionIdentity_75, ← arithmeticActionIdentity_75]
  exact ((arithmeticAction (LstSubgroupCondition ω W) (toidealMvPowerSeries t : Matrix κ' κ O)).map_smul a x).symm

end ZeroFreeHalfPlane.Field
