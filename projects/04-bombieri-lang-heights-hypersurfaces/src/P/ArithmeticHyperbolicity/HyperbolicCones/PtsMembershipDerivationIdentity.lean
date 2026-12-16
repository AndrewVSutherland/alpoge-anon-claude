import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity
import P.ArithmeticHyperbolicity.HyperbolicCones.EqnConditionIffEqn
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIffSubmodule
import P.ArithmeticHyperbolicity.HyperbolicCones.SpaceEqCons
import P.ArithmeticHyperbolicity.HyperbolicCones.PtsIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma isCompactIdentity_2 (C : Cone N n) : IsCompact {y ∈ C.pts | detIdentity y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hsetImpl : {y ∈ C.pts | detIdentity y = 1} =
        {y | detIdentity y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.pts, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [detIdentity] at h1
    rw [hsetImpl]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold detIdentity
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : Space N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ detIdentity y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma eqnConditionIffLinearMap (C : Cone N n) (y V : Space N) :
    C.EqnCondition y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => evalLeUniv (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma ptsMembership_4 (C : Cone N n) {y : Space N} (hy : y ∈ C.pts) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.pts ∧ ∀ V, C.EqnCondition y V → C.EqnCondition (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_13 he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [EvalContinuousLinearMapHasStrictTheory.powIdentity_176 he, smul_dotProduct, hV j, smul_zero]

private lemma eqnCondition_6 (C : Cone N n) {y : Space N} (hy : y ∈ C.pts) : C.EqnCondition y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_82 he, hy.2 j, mul_zero]

private lemma derivationIdentity (C : Cone N n) {y : Space N} (hy : y ∈ C.pts) :
    ∃ V : Fin n → Space N, C.OrthonormalCondition y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => evalLeUniv (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (eqnConditionIffLinearMap C y y).1 (eqnCondition_6 C hy)
  have hfin : Module.finrank ℂ T = n + 1 := RankMatrixHcolsTheory.finrankEqAdd C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, hvImpl, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hvImpl (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, hvImpl, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : Space N), hy, fun a => ?_, ?_⟩
  · refine (eqnConditionIffLinearMap C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : Space N) : Fin (n + 1) → Space N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact hvImpl.map' T.subtype T.ker_subtype

private lemma vMemSubmodule_9 (C : Cone N n) {y : Space N} (hy : y ∈ C.pts) (B : Fin (n + 1) → Space N)
    (hB : C.OrthonormalCondition y B) (V : Space N) (hV : C.EqnCondition y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => evalLeUniv (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (eqnConditionIffLinearMap C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, RankMatrixHcolsTheory.finrankEqAdd C hy])
  rw [heq]
  exact (eqnConditionIffLinearMap C y V).1 hV

theorem ptsMembershipDerivationIdentity : ConeIsCompactCondition := by
  intro N n C
  refine ⟨isCompactIdentity_2 C, HomogeneousMulVecCramerTheory.mvPolynomialIffSubmodule_2 C, fun y hy =>
    ⟨ptsMembership_4 C hy, derivationIdentity C hy, fun B hB V hV => vMemSubmodule_9 C hy B hB V hV,
      fun V hV => ImageMemToOpenPartialHomeomorphTheory_2.spaceEqCons C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact ModelLeadCondition.ptsIdentity_6 C χ t₀ hχ hF

end Arithmetic.Hyperbolic
