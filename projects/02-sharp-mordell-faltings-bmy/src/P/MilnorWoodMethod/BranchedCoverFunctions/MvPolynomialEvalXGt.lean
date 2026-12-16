import P.MilnorWoodMethod.BranchedCoverFunctions.SpaceMvPolynomialCondition
import P.MilnorWoodMethod.LaurentPlaneModels.KIdentity

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
open BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem cardMulLeMulOfNonnegLeft {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.OpensDifferentiableAtToMulData f) (hF : ∀ i, V.MvPolynomialEvalCondition_3 (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.MvPolynomialEvalCondition_3 f := by
  obtain ⟨a, C, -, hb⟩ := mvPolynomialGt_9 hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData B 1} {u : B → ComputableIrreducibleCondition k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem mvPolynomialGt_22 {f : B → ℂ} (hf : U.MvPolynomialEvalCondition_3 f)
    (h : (mvPolynomialEval_15 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).OpensDifferentiableAtToMulData fun z => f z.1) :
    (mvPolynomialEval_15 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).MvPolynomialEvalCondition_3 fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (mvPolynomialGt_8 hf).exists
  obtain ⟨K, hK, hQ⟩ := BranchedCoverAnalysis.spaceLeDetIdentity Q
  refine totalDegreeZeroLe h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := detIdentityBound_3 ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := valueNonneg_9 (U.p z.1)
  rw [vIdentity_13] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + detIdentity ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, mvPolynomialIdentity_112, vIdentity_13, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem mvPolynomialEvalXGt {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (mvPolynomialEval_15 U u Δ).OpensDifferentiableAtToMulData fun z => z.2.2)
    (hu : ∀ p, (mvPolynomialEval_15 U u Δ).MvPolynomialEvalCondition_3 fun z => (u z.1).1 p) : (mvPolynomialEval_15 U u Δ).MvPolynomialEvalCondition_3 fun z => z.2.2 := by
  have hT : (mvPolynomialEval_15 U u Δ).MvPolynomialEvalCondition_3 fun z => z.2.1 :=
    arithmeticOrder_6 (mvPolynomialGt_3 (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine cardMulLeMulOfNonnegLeft (ι := Option (Option (CardZModCondition k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [cGt_2 1, powGt_4 hT _, mulGt_5 (hu p) (powGt_4 hT _)]
  · simpa [Fintype.sum_option] using PointedCurveAlgebra.normLeMax_2 hk hz.2.2

end Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
