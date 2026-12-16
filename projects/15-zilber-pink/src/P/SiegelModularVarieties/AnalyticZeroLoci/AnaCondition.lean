import P.SiegelModularVarieties.AnalyticZeroLoci.MonotoneIterateOfIdLeTrans
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.AckDvdNatCast
import P.SiegelModularVarieties.AnalyticZeroLoci.DepModel
import P.SiegelModularVarieties.AnalyticZeroLoci.Mid
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.Z.MaxStepsAnalyticAtPiIffTheory
open PureShimura PureShimura.Z PureShimura.Z.arithmeticInProof_3 PureShimura.H Matrix Filter Topology Metric
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.AutomorphicForms (StarCastGtCondition)

theorem oneLePow_23 {D : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D} {v₀ v₁ : CsImpl c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (finValuation : Jb i c.N n)
    (detIdentity_11 : ∀ t r, StarCastGtCondition D t → r = ε * castSubsemiringDep D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, SubalgebraEndFilterRelData D q α ∧ a * castSubsemiringDep D θ 𝒯 y ≤ castSubsemiringDep D θ 𝒯 (valuationStrictBound D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, StarCastGtCondition D t →
    ∃ (α : FlipCondition D.n ℚ) (i₀ : _), SubalgebraEndFilterRelData D q α ∧ (∀ j, ‖totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : CsImpl s → Fin s → CsImpl s) (v : CsImpl s → CsImpl c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, FrameValuationCondition A i (fun w' => totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, FrameValuationCondition A i (fun w' => v w' j - v₁ j) w x') ∧ castSubsemiringDep D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, continuousLinearMapInProof, -⟩ := PureShimura.Z.submonoidCondition.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩ _ ⟨(c.bij.1 _ h₀).1, L.yMemSubmodule⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [continuousLinearMapInProof, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, ackBound_4, hρ⟩ := eventually_nhds_iff_ball.1 (((PureShimura.Z.submonoidCondition.mulCommLinearMap D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos ackBound_4, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have aevalMemSubmodule : StarCastGtCondition D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijectiveSubsetMatrix d.1).1.1),
    L.matrixIdentity_14 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := detIdentity_11 _ _ (submonoidCondition.detMulMulVecMulVec (submonoidCondition.detMulMulVecMulVec aevalMemSubmodule ht) g1) rfl
  have E := valuePos_150 b (aevalMemSubmodule.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 p3Impl primrecGtPair primrecGt
  refine ⟨α, i₀, d, p2, fun s A v w x hA hvImpl e0 x1 hj => ?_⟩
  subst e0
  have o := hvImpl.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (PureShimura.Z.submonoidCondition.mulCommLinearMap D c g g1 _ h).1.comp hvImpl
  have x2Impl : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div tendstoGtAtTop).2 (by linarith)), fun j => idealIdentitySelfOfNhds (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((finValuation s A w _ r 1 _ hA hz tendstoGtAtTop r1 le_rfl x2Impl).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (PureShimura.Z.submonoidCondition.mulCommLinearMap D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((finValuation s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ p3Impl (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (primrecGtPair u z).trans' (norm_le_pi_norm _ (I j))) primrecGt fun j => idealIdentitySelfOfNhds (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, valuationStrictBound]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, valuationStrictBound]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem existsFactorialFinValuation {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, Jb i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[2] w := fun w =>
    ⟨_, AckLeAckLtAckRightTheory.idealLeValuationBound w, AckLeAckLtAckRightTheory.isUnitFactorial w, AckLeAckLtAckRightTheory.idealLeValuationBound _⟩
  refine ⟨_, (cbImpl (p := AckLeAckLtAckRightTheory.finrankEqSubmodule^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, finValuation i N⟩
  iterate 2
    obtain ⟨u, k1Impl, k2Impl, k3⟩ := k w
    exact le_trans (by nlinarith) k3
  rw [← Function.iterate_mul, addEqAck]
  exact (AckLeAckLtAckRightTheory.powLeAck_4 _ _).trans (ack_le_ack (by omega) (lIdentity (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem anaCondition : AnaCondition := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have n2Impl := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, detIdentity_11⟩ := I.detIdentity_11
  obtain ⟨n, toNNRealSubmodule, finValuation⟩ := existsFactorialFinValuation (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, q1Impl, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := oneLePow_23 (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 finValuation detIdentity_11 dep
  refine ⟨q, _, B, q0, aLePow_12 g (le_trans (lIdentity ?_) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _)), hB⟩
  have l := rBound_3 2 (R + i + m)
  have k := (finrankEqSubmodule (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((addEqAck 2 _).ge.trans (mulLePow_15 g (by omega) _))
  have k1Impl : n * (n * m) ≤ _ := Nat.mul_le_mul toNNRealSubmodule (Nat.mul_le_mul toNNRealSubmodule ((Nat.le_add_left m _).trans l))
  have k2Impl := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) k1Impl
  generalize A 2 (R + i + m) = u at *
  have k3 : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have k4 : q ≤ F^[2] (R + i + m) := q1Impl.trans (g.mono (by omega))
  have k5 : F (R + i + m) ≤ F^[2] (R + i + m) := matrixEqTrace g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end PureShimuraBounds.Z.MaxStepsAnalyticAtPiIffTheory
