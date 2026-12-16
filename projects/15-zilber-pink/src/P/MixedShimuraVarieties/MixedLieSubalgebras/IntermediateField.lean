import P.MixedShimuraVarieties.MixedLieSubalgebras.BallMembership
import P.MixedShimuraVarieties.MixedLieSubalgebras.MatrixIdentity
import P.MixedShimuraVarieties.MixedLieSubalgebras.IsHomogeneousMonomialSelfOfNhdsWithin

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hFMembershipIdentity
open Matrix Complex SiegelModularVarieties Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MixedSiegelBounds (MorGtSubringCondition SubringMvPolynomialCondition_5 subringInProof repEqTop)
open SiegelOptimalBounds (E)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

def LieIntegralBoundCondition_4 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 N →
  ∃ h : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    integralBound 𝔥 = Submodule.span ℂ (Set.range fun k => toC (derivationInProof (h k)))

def intermediateFieldInProof_13 (a b R : ℕ) : ℕ := SiegelOptimalBounds.iteratedTower (a + 40) (b + a + E 9 R)
theorem ballIdentity (cn : SubringMvPolynomialCondition_5) {M R : ℕ} (addLePow_2 : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (Pt (g + r))) (v : Pt (g + r) → ι → ℤ) (f : β → MvPolynomial (elimAddCases g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ AlgebraicNumbersCondition (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, MixedSiegelBounds.CondSuccCondition R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (padicIntIffValuation p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    intermediateFieldInProof_13 (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → Pt (g + r)) (d : ℂ → ι → ℂ), MetricBallCondition_3 T ∧ OpensDifferentiableAtToMulData d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ MvPolynomialMetricCondition 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (padicIntIffValuation (T t))) (Q l) = 0 :=
  cn g M addLePow_2 r R finiteTypeEqSpec δ e ι L β Y S v f Q
attribute [local irreducible] intermediateFieldInProof_13

theorem existsBallSubmoduleSubmodule (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (cn : SubringMvPolynomialCondition_5) {M R₀ δ m e : ℕ} (addLePow_2 : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R₀) {𝔲 : Sub r}
    {D : distLeAdd g r M 𝔲} (ha : D.AlgImpl) {W : Set (Pt (g + r))} {β : Type} {f : β → MvPolynomial (elimAddCases g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ detEqUniv g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : LieIntegralBoundCondition_4 (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : Pt (g₁ + r₁)}
    (hs : MorGtSubmoduleCondition c s) {k N : ℕ} {Y : ℝ} (y1Impl : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (Pt (g + r))}
    (hS : ∀ p ∈ S, (MorGtSubringCondition p ∧ MorGtSubmoduleCondition c p) ∧ p ∈ W ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) = k ∧ ∃ 𝔥, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s p) ∧ TotalDegreeCondition 𝔥 N ∧
      bMemV (integralBound 𝔥) (boundedDegreeMembership s p) = μ ∧ rNeDistBound (integralBound 𝔥) (boundedDegreeMembership s p) = μ' ∧ ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → T ∈ D.aevalIdentity_2 p)
    (hC : intermediateFieldInProof_13 (Fintype.card (rangeNatDegree_2 (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → Pt (g + r), T 0 ∈ S ∧ MetricBallCondition_3 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, SubSubmoduleCondition 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 (T 0)) (T 0)) (existsNeZeroInjective T) := by
  classical
  obtain ⟨L, R, inrGt, hR⟩ := matrixIdentity_415 (g₁ + g + (r₁ + r)) μ μ' (idealMvPowerSeries_2 (g₁ + g + (r₁ + r)) × idealMvPowerSeries_2 (g₁ + g + (r₁ + r)))
  have rk := (l.conjInProof_24 (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.lieCondition g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 a4Impl ackBound_2 using fun p hp => (hS p hp).2.2.2
  choose! H b1Impl b2Impl using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, existsMvPolynomialIdeal (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = integralBound (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (b2Impl p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (padicIntIffValuation (boundedDegreeMembership s p))) (R i) = 0) →
      IntegralIdentityLogCondition (𝔥 p') (boundedDegreeMembership s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', a4Impl p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (rangeNatDegree_2 (g₁ + g + (r₁ + r)) ⊕ AlgebraicNumbersCondition (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (padicIntIffValuation T)) q = Sum.elim d (padicIntIffValuation (boundedDegreeMembership s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [boundedDegreeMembership, padicIntIffValuation]⟩, ⟨0, by simp [boundedDegreeMembership, padicIntIffValuation]⟩, ⟨0, by simp [boundedDegreeMembership, padicIntIffValuation]⟩,
      ⟨X (.inr (i, j)), by simp [boundedDegreeMembership, padicIntIffValuation]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (padicIntIffValuation T)) (bind₁ q (R i)) = eval (Sum.elim d (padicIntIffValuation (boundedDegreeMembership s T))) (R i) := fun d T i => by
    simp only [evalIdentity_8, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, ofNatCond, ofNatCond_2, dvdRflAlg, htFinrankBound⟩ := ballIdentity cn addLePow_2 finiteTypeEqSpec δ e (rangeNatDegree_2 (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) y1Impl) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (bindLeTotalDegree (inrGt i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (a4Impl p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast b1Impl p hp x.1 x.2.1 x.2.2) y1Impl⟩) hC
  clear hC cn finiteTypeEqSpec addLePow_2 y1Impl b1Impl ms dq inrGt hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have mkHu := fun t ht i => (ev _ _ i).symm.trans ((htFinrankBound t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (htFinrankBound t ht).1, dvdRflAlg, fun 𝔩 e1 e2 =>
    finrankInProof_4 G c2 c1.1 ofNatCond_2 (U := evalEqCoeff (𝔩 ⊓ lieInProof_2 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← ofNatCond]; exact mkHu 0 z0 i
  obtain ⟨𝔨, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := (l.lieCondition g₁ r₁ g r).2.2.1 _ _ _ g1
  have decayLog := distLeAdd.aevalIdentityEqMinpolyIdentity l ha (hS _ hp).1.1.1
  have liftExistsNatGe := distLeAdd.aevalIdentityEqMinpolyIdentity l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at decayLog
  rw [(hS _ hp').2.2.1] at liftExistsNatGe
  rw [((l.extInProof_12 g r _ _ e1).2.2.2.1 _ ((((l.extInProof_3 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.inlEqMvPolynomial l)).2.2.1]
  refine ⟨evalRenameRenameMem l h e1 e2, lieBound_3 G l D g2 (hS _ hp').1.1.1 (fun T hT => ackBound_2 p' hp' T hT.1 (continuousLinearMapInProof.le hT)) (liftExistsNatGe.symm.trans decayLog)
    ((subgroupInProof_2 Δ).2 (submoduleBound_36 _ _ ?_))⟩
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((k1Impl _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (boundedDegreeMembership 0 Δ) (fun i => by
      rw [← ofNatCond]
      exact mvPolynomialEvalGt h s (R i) fun t ht => mkHu t ht i) _ g1.2.2 k2Impl
  rwa [k3, Submodule.smul_mem_iff _ (by simp)] at this

end OptimalSubvarieties.hFMembershipIdentity
