module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Isomorphic
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory

section Lattice
variable {L : Type*} [CompleteRankLattice L]

theorem matrixNonposMatrixIdentity_2 {n n' z z' : L2Filtration L} (hn : L2Filtration.IsOpposite n n') (hz : L2Filtration.IsOpposite z z') (k : L2Filtration.PairingsCancelOnSteps n n' z)
    (k' : L2Filtration.PairingsCancelOnSteps n n' z') : L2Filtration.PairingsCancelOnSteps z z' n ∧ L2Filtration.PairingsCancelOnSteps z z' n' := by
  rw [L2Filtration.IsOpposite.sEqStep hn] at k k'
  rw [L2Filtration.IsOpposite.sEqStep hz, L2Filtration.IsOpposite.sEqStep hz]
  constructor <;> linarith [L2Filtration.IsOpposite.matrixNonpos hz n, L2Filtration.IsOpposite.matrixNonpos hz n', matrixIdentity n z, matrixIdentity n z', matrixIdentity n' z, matrixIdentity n' z']

theorem addBound_375 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [RealValuedLattice.val_sup_add_val_inf A B, CompleteRankLattice.padicValRatNonneg (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

variable [Infinite K]

theorem submonoidEndBound_22 (x : submonoidEnd_2 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ submonoidEnd_2.coeffEqSupport Λ S) ≤ val (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) + val (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (submonoidEnd_2.tendstoGt_2 x _) ((submonoidEnd_2.tendstoGt_2 x _).add (submonoidEnd_2.tendstoGt_2 x _)) h

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F F' : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem submonoidEndIdentity_19 (x : submonoidEnd_2 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (powEqMul : L2Filtration.PairingsCancelAt c.z c.z' A) (powEqMul_2 : L2Filtration.PairingsCancelAt c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ submonoidEnd_2.coeffEqSupport Λ S) = F (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ⊔ F (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ submonoidEnd_2.coeffEqSupport Λ T) ≤ F (x ⊓ submonoidEnd_2.coeffEqSupport Λ S) := fun {T} hT => by
    have hc : submonoidEnd_2.coeffEqSupport Λ T ≤ submonoidEnd_2.coeffEqSupport Λ S := by rw [← inf_eq_left.2 hT, submonoidEnd_2.isGLBUniqueEq]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.aBound_4 powEqMul (x := x ⊓ submonoidEnd_2.coeffEqSupport Λ A) inf_le_right
  have hQ := hF.aBound_4 powEqMul_2 (x := x ⊓ submonoidEnd_2.coeffEqSupport Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (RealValuedLattice.aEqB_3 (sup_le (up hA) (up hB)) ?_).symm
  have mod := RealValuedLattice.val_sup_add_val_inf (F (x ⊓ submonoidEnd_2.coeffEqSupport Λ A)) (F (x ⊓ submonoidEnd_2.coeffEqSupport Λ B))
  rw [bot, CompleteRankLattice.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ submonoidEnd_2.coeffEqSupport Λ S), submonoidEndBound_22 x fun t => addBound_375 (h t)]

theorem topHz {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' c.z) (hz' : L2Filtration.PairingsCancelOnSteps n n' c.z')
    {x : submonoidEnd_2 Λ M} (hx : ∀ t, L2Filtration.PairingsCancelAt n n' (x.1 t)) : L2Filtration.PairingsCancelAt n n' (F x) := by
  have hk := matrixNonposMatrixIdentity_2 hn c.topInProof hz hz'
  refine (L2Filtration.IsOpposite.sEqStep_2 hn (F x)).2 fun a ha => ?_
  have e := hF.submonoidEndIdentity_19 x le_top le_top (L2Filtration.IsOpposite.isComplLinearMap hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (L2Filtration.IsOpposite.sEqStep_2 hn _).1 (hx t) a ha
  rw [submonoidEnd_2.subEqTop_4, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, L2Filtration.PairingsCancelAt c.z c.z' T → F (x ⊓ submonoidEnd_2.coeffEqSupport Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.aBound_4 hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
