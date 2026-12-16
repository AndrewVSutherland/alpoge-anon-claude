import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open Projectivization (mk)
def natDegreeNeEval (t : Fin 2 → AlgebraicClosureCarrier) : addSubmonoidInProof AlgebraicClosureCarrier 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem isHomogeneousInProof_9 (t) : (natDegreeNeEval t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem evalIff_10 {t u : Fin 2 → AlgebraicClosureCarrier} (h : t ≠ 0) (k : u ≠ 0) : eval u (natDegreeNeEval t) = 0 ↔ mk AlgebraicClosureCarrier u k = mk AlgebraicClosureCarrier t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [natDegreeNeEval, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem notFinCasesSimpAll {t u : Fin 2 → AlgebraicClosureCarrier} (h : t ≠ 0) : ¬ EvalPderivCondition_2 (natDegreeNeEval t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [natDegreeNeEval])
theorem mulIffEval {A B : addSubmonoidInProof AlgebraicClosureCarrier 1} {t} : EvalPderivCondition_2 (A * B) t ↔ EvalPderivCondition_2 A t ∨ EvalPderivCondition_2 B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [EvalPderivCondition_2, pderiv_mul, a, b]
theorem symDistinctEqConj {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {d : ℕ} (h : G.IsHomogeneous d) {c : AlgebraicClosureCarrier} (c0 : c ≠ 0) {t} : EvalPderivCondition_2 G (c • t) ↔ EvalPderivCondition_2 G t := by
  simp only [EvalPderivCondition_2, mvPolynomialIdentity_13 h, fun i => mvPolynomialIdentity_13 (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : ProjectiveDynamics.EncPrimrecCondition AlgebraicClosureCarrier N e) (e0 : 0 < e) : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.arithmeticActionNeZero n (funext h)⟩
theorem mulIff_26 {c : AlgebraicClosureCarrier} (h : c ≠ 0) {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {t} : EvalPderivCondition_2 (C c * G) t ↔ EvalPderivCondition_2 G t := by simp [EvalPderivCondition_2, pderiv_C_mul, h]

end ProjectiveDynamics.CurveOrbitUltraproduct.U
