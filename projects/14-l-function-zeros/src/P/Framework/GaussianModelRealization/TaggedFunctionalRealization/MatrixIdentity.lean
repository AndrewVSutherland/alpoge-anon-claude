module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.BelowKillAckMembershipKillData
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero
import P.Framework.GaussianModels.StepRankIntegrals.CellIffAddBoundEq

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory

theorem integralEqMul_5 (p q s : ℝ) : ∫ z, z.1 * z.2 ∂measureInProof_5 p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x => x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z => by ring
  rw [integralEqGaussianReal p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : CardMonoCondition C R} {ρ : PreorderSubMonotoneTagData r} {c₀ : C} {r₀ : R}

theorem traceEqZero_2 (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b :=
  (ρ.isGLBEqMul k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem leRflZeroMulLe (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLBEqMul k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : EuclideanSpaceInnerCondition r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem relEqOne (ρ : PreorderSubMonotoneTagData r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.relIdentity, ρ.relEqENNReal_3, ← hc j, h.ackMembershipEqExp hc hr j le_rfl]; simp

variable (W : SubReadSurjReadData ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem subEqOne_3 (j : J) : W.N.mass = 1 := by
  rw [← FiniteMassSubmoduleSystem.matrixEqRange, IciInnerProductSpaceTheory.subEqRel_2 W le_sup_right, relEqOne h hc hr ρ j]; rfl

theorem readGt_2 (j : J) : IsL2Filtration fun b => W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MeasurableSetIciMeasureRealComplTheory.antitoneAnti (fun a b hab => (W.read Unit).monotone
    (ρ.univInProof_2 _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z => √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a => ?_) ?_
  · rw [IciInnerProductSpaceTheory.readEqRel W (traceEqZero_2 ρ _ _ _ _) (leRflZeroMulLe ρ _ (hc j) _ _),
      h.relEqENNReal_8 hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact subEqOne_3 h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem readReadIdentity (a b : ℝ) : FiniteMassSubmoduleSystem.rank (M := W.N) (W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b)) = bivariateGaussianTail p q s a b := by
  rw [← IciInnerProductSpaceTheory.readIdentity W (traceEqZero_2 ρ _ _ _ _) (leRflZeroMulLe ρ _ (hc j) _ _) (traceEqZero_2 ρ _ _ _ _)
      (leRflZeroMulLe ρ _ (hc j') _ _), ← FiniteMassSubmoduleSystem.subCardEq,
    IciInnerProductSpaceTheory.readEqRel W (le_inf (traceEqZero_2 ρ _ _ _ _) (traceEqZero_2 ρ _ _ _ _))
      (inf_le_left.trans (leRflZeroMulLe ρ _ (hc j) _ _)), h.relEqENNReal_10 hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem matrixIdentity_292 {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b)) : RadialMetricAction.conePairing x y = G j j' := by
  have law : L2Filtration.jointRankMeasure x y = measureInProof_5 p q s := L2Filtration.measureIdentity x y fun a b => by
    rw [realIdentity_2, hx, hy, FiniteMassSubmoduleSystem.subCardEq, readReadIdentity h hc hr W hp hq hs]
  rw [L2Filtration.lowIdentity, law, integralEqMul_5, hq]

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
