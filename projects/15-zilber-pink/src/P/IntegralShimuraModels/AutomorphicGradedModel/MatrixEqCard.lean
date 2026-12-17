import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties.F (isHomogeneousIdentity AlgebraicNumbersImpl)
open PureShimura.AdelicGaloisAction.CountGeneralPositionCondition (cenIff_2 mulDivMulLeftMulNeZeroIffLeftEq)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : MatrixMvPolynomialCondition D.n ℝ} {y' : MatrixMvPolynomialCondition D'.n ℝ}

theorem iffAndCongrRightCenIff : D.FiniteDimensionalStarCondition y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, HdImpl D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (cenIff_2 h).1 (cenIff.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, toRMemSubmodule.1 (subDep_2 h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.subDep y ≤ D.cenImpl (D.subDep y) := sInf_le ⟨fun z b w c => cenIff.2 fun x a => by
    rw [arithmeticEqMvPolynomial, cenIff.1 b x a, cenIff.1 c x a, valueEqZero, zero_mulVec, mulVec_zero, add_zero], toRMemSubmodule.2 fun φ => (cenIff_2 h).2 (c φ)⟩
  exact cenIff.1 (this b) x a
theorem iffForallAndAndAndAndComm (h : SubgroupZModCondition_2 e) : E.FiniteDimensionalStarCondition (degreeOfEqMinpoly e y y') ↔ D.FiniteDimensionalStarCondition y ∧ D'.FiniteDimensionalStarCondition y' := by
  simp only [iffAndCongrRightCenIff, h.2.1, letIToAlgebraGt, iffCastMulIdentity h, forall_and]
  exact and_and_and_comm
theorem existsSubfieldClosure (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (C : D.BaseBaseIsAlgebraicYData) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.FiniteDimensionalStarCondition y) (i j) :
    C.θ M y i / C.θ M y j ∈ AlgebraicNumbersImpl := by
  have c : Countable AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbersImpl) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((auImpl AlgebraicNumbersImpl c).2.1 (C.θ M y i / C.θ M y j)
    (((lieClosure D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (mkHu D C σ y z u m h).1, (mulDivMulLeftMulNeZeroIffLeftEq (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem submoduleSubmoduleSubsetClosure (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (lieClosure : F.LieClosureCondition) {U : CoeffConstantZeroCondition D.n} (o : D.SubSubmoduleCondition U y) (c : D.FiniteDimensionalStarCondition y) :
    D.submoduleSubmodule U y ⊆ closure {x ∈ D.submoduleSubmodule U y | D.FiniteDimensionalStarCondition x} := by
  obtain ⟨a, b⟩ := (dimInProof_5 D U y).2 o
  rw [((lieClosure D).2.1 y c.1).1 c] at b
  rw [((dimInProof_3 D U y o).2.1 _ (submoduleSpanInduction a) fun x s => ⟨s.1, TorCondition.submoduleBound le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← TorCondition.matrixIdentity_28 s.2]
  exact (lieClosure D).2.2 _ x (((dimInProof_5 D _ y).1 a).1 x s)

theorem matrixEqCard (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (base : SubringBaseCondition)
    (evalGt : CharZeroFamCondition_2) (alg : CharZeroFamCondition) (baseEvalGt : BaseClosedCondition) (canonicalHeights_4 : TypCondition) : PtsFullCondition := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((canonicalHeights_4 D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := baseEvalGt D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (evalGt E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (k3 _ _ E.X _).2 _ _
    {x ∈ E.submoduleSubmodule G (degreeOfEqMinpoly e y y₁) | E.FiniteDimensionalStarCondition x} (fun x a => TorCondition.xInclusion _ _ a.1) (fun x a => ?_) fun f hf pairIdentity => ?_⟩
  · obtain ⟨x, x', rfl⟩ := uIdentity_2 e x
    obtain ⟨m, m'⟩ := (iffForallAndAndAndAndComm h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [SiegelModularVarieties.F.totalDegreeEqAeval, mulIdentity_345, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (existsSubfieldClosure auImpl lieClosure mkHu C p d m _ _) (existsSubfieldClosure auImpl lieClosure mkHu C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, pairIdentity w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (submoduleSubmoduleSubsetClosure dimInProof_3 dimInProof_5 lieClosure t.1 ((iffForallAndAndAndAndComm h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
