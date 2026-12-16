import P.PureShimuraBounds.AlgebraicPointConditions.Small
import P.PureShimuraBounds.AlgebraicPointConditions.InvHasDerivAtPi

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
open PureShimura MvPolynomial PureShimuraBounds.K Metric Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open hDataConditionGtPolynomialIdentity (matrixIdentity_71 matrixIdentity_481)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem distBoundEqOne {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ addSubgroupLam X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem bijGt {D : Dt} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (p : MatrixMvPolynomialCondition D.n ℝ → μ → ℂ) : addSubgroupLam D.X p = addSubgroupLam c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × subringInProof_17 κ k → ℂ}
theorem aevalDistinct (analyticAtGtPolynomial : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => matrixInProof_44 (evalIdentity_12 (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : subringInProof_17 κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [matrixInProof_44, evalIdentity_12, evalEqSum_3]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (analyticAtGtPolynomial.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem sMemEval (existsCastSubmatrix : PlaceMaxPrimeCondition) (coeffIffRange : IsAlgClosedCharZeroCondition_4) (o : IsOpen Ω) (valuationLePow : Bornology.IsBounded Ω) (analyticAtGtPolynomial : DifferentiableOn ℂ θ Ω) (derivationMvPolynomial : AnalyticOnNhdDifferentiableOn Ω θ) (mvPolynomialInProof : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, ValuationCondition (addSubgroupLam Ω θ) Y' k (evalIdentity_12 (γ t)))
    (L : topIdentity_9 Ω fun v => matrixInProof_44 (evalIdentity_12 (γ 0)) (θ v)) {x} (m : x ∈ addSubgroupLam Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => matrixInProof_44 (evalIdentity_12 (γ t)) x) (e • matrixInProof_44 (evalIdentity_12 (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have g0Impl := g 0 (mem_ball_self one_pos)
  have E := (matrixIdentity_481 g0Impl.hom mvPolynomialInProof Ω θ).symm.trans g0Impl.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, matrixInProof_44 (evalIdentity_12 (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, distBoundEqOne θ m, rfl⟩
  have differentiableOnGtEval := aevalDistinct analyticAtGtPolynomial d
  have hFrameIdentity_13 : AnalyticOnNhdDifferentiableOn Ω fun v => matrixInProof_44 (evalIdentity_12 (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, f3Impl⟩ := derivationMvPolynomial v m v' m' (g0Impl.inj _ (distBoundEqOne θ m) _ (distBoundEqOne θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(f3Impl w o).1, hDataConditionGtPolynomialIdentity.divNeZeroMapNeZero g0Impl.hom (f3Impl w o).2⟩⟩
  have nz : ∀ v ∈ Ω, matrixInProof_44 (evalIdentity_12 (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := coeffIffRange N μ Ω _ o valuationLePow differentiableOnGtEval (existsCastSubmatrix N μ Ω _ o L hFrameIdentity_13) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => matrixInProof_44 (evalIdentity_12 (γ t)) (θ v)) 0 :=
    (differentiableOnGtEval.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [matrixIdentity_71 g0Impl.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => matrixIdentity_71 (g t u).hom s _)
end

theorem cardDistinct (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (analyticAtInProof : BaseConditionAnalyticOnNhdCondition) (l1 : MvPolynomialIsOpenCondition) (existsCastSubmatrix : PlaceMaxPrimeCondition) (coeffIffRange : IsAlgClosedCharZeroCondition_4) (constantCoeffEqAlgebraMap : SubgroupAlgebraicIndependent) (subringEqOne : EvalExpCondition) : PlaceGenusCondition := by
  intro D M κ _ θ 𝒯 M0 M3Impl B μ _ k a₀ mvPolynomialInProof h lieLeNorm R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨analyticAtGtPolynomial, li, derivationMvPolynomial⟩ := analyticAtInProof D M κ θ 𝒯 M0 M3Impl B c
  have singleInProof_2 : IsAlgebraicInlIdentityCondition c.Ω (fun v => θ (c.pt v)) fun v => matrixInProof_44 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, p3Impl⟩ := lieLeNorm _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => p3Impl _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 analyticAtGtPolynomial li mvPolynomialInProof h singleInProof_2
  rw [bijGt c θ] at y
  rw [bijGt c fun y => matrixInProof_44 a₀ (θ y)] at y'
  have z : 0 ∉ addSubgroupLam c.Ω fun v => matrixInProof_44 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (singleInProof_2 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small constantCoeffEqAlgebraMap subringEqOne b n n' l y y' z g₀ fun γ d g x m =>
    sMemEval existsCastSubmatrix coeffIffRange c.op.1 c.op.2.2.1 analyticAtGtPolynomial.differentiableOn derivationMvPolynomial mvPolynomialInProof z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((bijGt c θ).le (distBoundEqOne θ m))⟩

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
