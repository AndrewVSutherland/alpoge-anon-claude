module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem leftInverseInvFunInjective (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : onePoint_6 p y (onePointEmbedding p t) = y t :=
  congrArg y (Function.leftInverse_invFun (onePointEmbedding p).injective t)
theorem sumIdentity_77 (g : OnePoint K → ℝ) : ∑ v ∈ onePoint_7 p K, g v = ∑ t, g (onePointEmbedding p t) :=
  Finset.sum_map _ _ _
theorem sumEqOnePoint (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem onePointEqAdd_5 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sumEqOnePoint, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem onePointEqSum (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, sumEqOnePoint (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem onePointEqSum_2 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (s : OnePoint K) :
    (onePointData (onePoint_7 p K) (onePoint_6 p y) R s).firstMoment = ∑ t, (y t).firstMoment := by
  delta onePointData
  rw [Data.sumIdentity_3 _ (valueNeZero_4 s)]
  delta dataOfPoints
  rw [Fintype.sum_equiv (onePoint_7 p K).equivFin.symm _ (fun v => (roundedTruncation R (onePoint_6 p y v.1)).firstMoment)
      fun _ => rfl, Finset.sum_coe_sort (onePoint_7 p K) fun v => (roundedTruncation R (onePoint_6 p y v)).firstMoment, sumIdentity_77]
  exact Finset.sum_congr rfl fun t _ => by rw [leftInverseInvFunInjective, (hy t).zIdentity]
omit [Infinite K] in
theorem stepIdentityEq_3 (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : TopIntSmulSubData M) (s : OnePoint K) :
    (b.subInProof_12 g hg c).firstMoment = (b.fiber (homogeneousCoords s)).firstMoment := by
  rw [L2Filtration.stepIdentity_7, L2Filtration.stepIdentity_7]
  congr 1 with a
  delta SaturatedFiltration.subInProof_12 SaturatedFiltration.fiber
  simp only [IsL2Filtration.stepEqApp, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s), SaturatedFamily.swapIdentityEq hg]
variable (P : ComputableIrreducibleCondition p M)
theorem sumIdentity_435 (j : OnePoint (ZMod p)) : (P.onePointOnePoint j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment := by
  have hy (t : OnePoint (ZMod p)) : IsIntegerStepWithin (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (onePointEqSum_2 hy OnePoint.infty).trans (sumEqOnePoint _)
theorem onePointIdentity_46 (a b : ZMod p) :
    (P.onePointInfty_2 a b).firstMoment = (P.z OnePoint.infty b).firstMoment + ∑ s : ZMod p, (P.z s (a + s * b)).firstMoment := by
  have hy (t : OnePoint (ZMod p)) : IsIntegerStepWithin (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (onePointEqSum_2 hy OnePoint.infty).trans (sumEqOnePoint _)
theorem valueEqZero_89 (j : OnePoint (ZMod p)) : (P.H j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment :=
  (stepIdentityEq_3 _ _ _ OnePoint.infty).trans (sumIdentity_435 P j)
theorem sumIdentity_158 (hH : ∀ j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R)) :
    P.AddSubmonoidIsFormCondition.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment := by
  delta ComputableIrreducibleCondition.AddSubmonoidIsFormCondition
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, onePointEqSum_2 hH, P.c.topInProof.eNNRealLeBall,
    Finset.sum_congr rfl fun j _ => valueEqZero_89 P j, Finset.sum_add_distrib, onePointEqAdd_5, NNReal.coe_natCast]
  ring
theorem sumIdentity_128 : ∑ j, (P.onePointOnePoint j).firstMoment + ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) := by
  rw [Finset.sum_congr rfl fun j _ => sumIdentity_435 P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => onePointIdentity_46 P a b,
    onePointEqSum fun j a => (P.z j a).firstMoment, Finset.sum_add_distrib, onePointEqAdd_5]
  ring

end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
