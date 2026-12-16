import P.PureShimuraBounds.ModelsAndOptimalHeights.MvPolynomialEvalCondition
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition
import P.PureShimuraBounds.AlgebraicPointConditions.CardDistinct
import P.PureShimuraBounds.AlgebraicPointConditions.MvPolynomialAlgebIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.IsOpenBallConvexBall
import P.PureShimuraBounds.AlgebraicPointConditions.SubringEqOne
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.OfNatLeRelIndexTheory
open PureShimura MvPolynomial NeIffEvalMvPolynomialTheory NeIffEvalMvPolynomialTheory.KillKillData SepSmulRightInjectiveTheory U.idealMvPowerSeries PureShimuraBounds.K
open SiegelModularVarieties (IdealIndRenameBindData)

theorem mvPolynomialMemMatrix_2 {D : Dt} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : topIdentity_9 c.Ω fun v => θ (c.pt v)) (derivationMvPolynomial : AnalyticOnNhdDifferentiableOn c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (mvPolynomialInProof : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (lieLeNorm : IsAlgebraicInlIdentityCondition D.X θ fun y => matrixInProof_44 a₀ (θ y)) (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : ElimCardValuationSubringCondition R (· ∈ addSubgroupLam D.X θ)) (y' : ElimCardValuationSubringCondition R (· ∈ addSubgroupLam D.X fun y => matrixInProof_44 a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ matrixInProof_9 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, IdealIndRenameBindData (matrixInProof_44 a₀ (θ y)) (matrixInProof_44 a (θ y)) := by
  classical
  have singleInProof_2 : IsAlgebraicInlIdentityCondition c.Ω (fun v => θ (c.pt v)) fun v => matrixInProof_44 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, p3Impl⟩ := lieLeNorm _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => p3Impl _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := hDataConditionGtPolynomialIdentity.mvPolynomialAlgebIdentity _ κ μ c.Ω _ k a₀ c.op.1 analyticAtGtPolynomial li mvPolynomialInProof h singleInProof_2
  rw [bijGt c θ] at y
  rw [bijGt c fun y => matrixInProof_44 a₀ (θ y)] at y'
  have z : 0 ∉ addSubgroupLam c.Ω fun v => matrixInProof_44 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (singleInProof_2 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small InvLeIffOneLeMulNormLePiNormTheory.existsBall_2 InvLeIffOneLeMulNormLePiNormTheory.subringEqOne b n n' l y y' z g₀ fun γ d g x m =>
    sMemEval DistMidpointLeftDistMidpointRightTheory.ballContinuousAt DistMidpointLeftDistMidpointRightTheory.distIdentity_6 c.op.1 c.op.2.2.1 analyticAtGtPolynomial.differentiableOn derivationMvPolynomial mvPolynomialInProof z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((bijGt c θ).le (distBoundEqOne θ m))⟩
theorem continuousLinearMapProj {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : ElimCardValuationSubringCondition R (MatrixCardCondition X η Z)) : ElimCardValuationSubringCondition (A 1 R) (· ∈ addSubgroupLam X η) := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) (Fintype.card ι) 0 := ⟨n'⟩
  have : mulIdentity (cardGt b) R 0 := ⟨le_rfl⟩
  have h1 := logDet.subringLinearMap (s := cardGt b) h
  have h2 := (logDet.ex (T := intermediateFieldInProof_2) (S := fun _ x z => MatrixCardCondition X η Z (x, z)) (h := h1)).continuousAtGt (S' := fun _ x => x ∈ addSubgroupLam X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact addSubmonoidImp b (h := h2)
section
variable {n r M R R' : ℕ} {L : LieLattice n} {J J' : Fin n → ℝ} {θ : Fin r → FrameMatrix L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem iffCardForm : ProjectiveModel L J θ Λ R ζ ↔ MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J) (complexDimension L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (isFormIff L).1 (c i), fun j f hf => e j f ((isFormIff L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (isFormIff L).2 (e i), fun j f hf => g j f ((isFormIff L).1 hf)⟩, p, q, s, t⟩⟩
theorem subMembershipIffModel : ProjectiveModel L J θ (congruenceSubgroup L J M) R ζ ↔ ModelInProof L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem mvPolynomialCastLe (h : ProjectiveModel L J θ Λ R ζ) (l : R ≤ R') : ProjectiveModel L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, TotalDegreeCondition R P → TotalDegreeCondition R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem coneIdentity_46 (m : J ∈ hermitianDomain L J') (h : ProjectiveModel L J θ Λ R ζ) : ∃ θ', ProjectiveModel L J' θ' Λ R ζ ∧ cone L J' θ' = cone L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J') (complexDimension L J') (fun _ => Λ) θ' 0 R ζ ∧
      rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ := by
    rw [← connectedComponentInEqEq L m, ← isPreconnectedIsPreconnectedEq L m]
    exact ⟨θ, iffCardForm.1 h, rfl⟩
  exact ⟨θ', iffCardForm.2 p, q⟩
end
theorem comapDistinct {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem valuationStrictBound {n r : ℕ} {L : LieLattice n} {J J' : Fin n → ℝ} (m : J' ∈ hermitianDomain L J) (Θ : Fin r → FrameMatrix L J → ℂ) : ∃ carrierInProof : Fin r → FrameMatrix L J' → ℂ,
    (∀ Λ R ζ, ProjectiveModel L J' carrierInProof Λ R ζ ↔ ProjectiveModel L J Θ Λ R ζ) ∧ ∀ Λ M R, KeepKeepData L J' carrierInProof Λ M R → KeepKeepData L J Θ Λ M R := by
  obtain ⟨carrierInProof, p, q⟩ : ∃ carrierInProof, rankInProof_3 L (hermitianDomain L J') (complexDimension L J') carrierInProof = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) Θ ∧ ∀ Λ R ζ,
      MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J') (complexDimension L J') (fun _ => Λ) carrierInProof 0 R ζ ↔ MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J) (complexDimension L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [connectedComponentInEqEq L m, isPreconnectedIsPreconnectedEq L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : cone L J' carrierInProof = cone L J Θ := p
  have k := fun Λ R ζ => iffCardForm.trans ((q Λ R ζ).trans iffCardForm.symm)
  refine ⟨carrierInProof, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := coneIdentity_46 m (subMembershipIffModel.2 b)
  rw [subMembershipIdentity_4 (connectedComponentInEqEq L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, subMembershipIffModel.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((connectedComponentInEqEq L m).ge u)⟩

end PureShimuraBounds.RelIndexSepTheory.OfNatLeRelIndexTheory
