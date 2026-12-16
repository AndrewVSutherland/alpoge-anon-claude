import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomial3
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Values
import P.ArithmeticHyperbolicity.ModelsAndBlowups.FderivIdentity
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ConjIdentityBound

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic.Hyperbolic

namespace ZetaFrameTheory

theorem detIdentityIdentity_13 {n : ℕ} (v : Space n) : detIdentity (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + detIdentity v := by
  simp [detIdentity, Fin.sum_univ_succ]

theorem hDrestrictFrameCoord (fderivInProof_19 : DepLamAllDepData) (frameInProof_100 : PolynomialMvPolynomialCondition) (submonoidCondition_6 : SubmonoidCondition_3)
    (hEval : MvPolynomialDerivationCondition) (frameInProof_98 : MvPolynomialPolynomialCondition_2) : ModelPairCondition := by
  intro k K _ _ _ _ n Y C ξ D l ζ h hclosedInProof_3 hN hh
  obtain ⟨hξ, hD, hζ, hFrame_81, hFrame_82⟩ := hN
  obtain ⟨t, Δ, Z, hZImpl, hS0⟩ := submonoidCondition_6 k K (LeadCarrier n Y.M) n ξ (frameCoord Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ hCardIdentity_4 using hS0
  obtain ⟨S, hS, hSumNonnegIdentity_5⟩ : ∃ S : LeadCarrier n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, subalgebraMetric ξ t (S v) = aeval ξ Δ * frameCoord Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases hvImpl : v = .frame 0 0
    · subst hvImpl
      simp [frameCoord, consInProof, Y.x_zero, polynomialEqMvPolynomial_2]
    · simp only [hvImpl, ↓reduceIte]
      exact hCardIdentity_4 v
  set s := frameCoord Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, frameCoord, consInProof]
  set w := valuesInProof Δ S with hw
  have hΔ : ∀ p ∈ Z.pts, toAffinePoint_14 p (Polynomial.C Δ) ≠ 0 := fun p hp => polynomialNeZero_4 hZImpl hp
  have hrel : ∀ G : MvPolynomial (LeadCarrier n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.pts, aeval (w p) G = 0 :=
    fun G hG p hp => aevalEqZero_29 hZImpl hS hG hp
  have infinitePlaceInProof_41 : ∀ (a : Fin (n + 1)) (p : Space n × ℂ),
      Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [UniformlyEncardCondition.matrixIdentity_3, hw, valuesInProof, pow_one]
    rw [hZImpl.polynomialEqEval_4, derivationIdentity_3]
  have h00Impl : ∀ p ∈ Z.pts, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, valuesInProof, hSumNonnegIdentity_5, div_self (hΔ p hp)]
  have hcoord : ∀ p ∈ Z.pts, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := hZImpl.hdiffMapSubEq (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [subalgebraMetricIdentity, subalgebraMetricIdentity, hS, polynomialEqMvPolynomial_2]; simp [hs, frameCoord, mul_comm]) hp
    have h2 := hΔ p hp
    rw [polynomialEqEval_7] at h2
    simp only [hw, valuesInProof, h1, polynomialEqEval_7, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have hptImpl : ∀ p ∈ Z.pts, (fun i => w p (.frame 0 i)) ∈ C.pts := by
    intro p hp
    refine (hclosedInProof_3 _).2 ⟨fun h0 => by simpa [h00Impl p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (LeadCarrier.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have hAevalDistinct_18 : ∀ p ∈ Z.pts, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (LeadCarrier.frame 0) h * X LeadCarrier.matrixConditionGtFinsuppSingle - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ LeadCarrier.frame 0 = Y.x from hsx]
      simp [hs, frameCoord, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ LeadCarrier.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have hZetaDistinct : ∀ p ∈ Z.pts, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X LeadCarrier.zeta * X LeadCarrier.frameInProof_105 - 1) (by simp [hs, frameCoord, hζ]) p hp
    simp [h0] at h1
  have pairInProof_27 : ∀ p ∈ Z.pts, ∀ i, conjIdentity (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (mvPolynomialBase_2 (l i) - mvPolynomialInProof_311 k i * X LeadCarrier.zeta) (by
      rw [map_sub, map_mul, aevalEqConjIdentity, aevalMvPolynomial_4, aeval_X, sub_eq_zero, hsx]
      simpa [hs, frameCoord] using hFrame_81 i) p hp
    rw [map_sub, map_mul, aevalEqConjIdentity, aevalMvPolynomial_4, aeval_X, sub_eq_zero, hcoord p hp] at h1
    exact h1
  have hbdImpl : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.pts,
      ‖w p (.frame 0 a) * adjugateEqPerm (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * detIdentity fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := ptsLeEval hZImpl frameInProof_98 hS (X (LeadCarrier.frame 0 a) * polynomialMvPolynomial_23 k α)
      (fun i => mvPolynomialInProof_311 k i * X LeadCarrier.zeta) (by
        simp only [map_mul, aeval_X, aevalEqMatrixGt, aevalMvPolynomial_4]
        exact hFrame_82 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aevalEqMatrixGt, aevalMvPolynomial_4] at h1
    rwa [hcoord p hp] at h1
  choose B hB using hbdImpl
  obtain ⟨B', hB'⟩ := conjIdentityBound fderivInProof_19 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, logHeightLeFinrank⟩ := frameInProof_100 n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := logHeightLeFinrank.exists
  have circleMapInProof_4 : ∀ p ∈ Z.pts, ∃ (U : Set (Space n)) (τ : Space n → ℂ), Z.IsOpenDifferentiableOnCondition U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, hCoreEqBy, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, hCoreEqBy⟩
    have h0 : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.IsOpenDifferentiableOnCondition U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [UniformlyEncardCondition.matrixIdentity_3, pow_one] using differentiableAtGtDerivation Z (polynomialMvPolynomial_8 (S (.frame a i))) hU hy
  have matrixInProof_954 : ∀ U τ, Z.IsOpenDifferentiableOnCondition U τ → ∀ y ∈ U,
      spaceInProof (fun z => Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [spaceInProof]
    · simp only [spaceInProof, Fin.cons_succ]
      funext i
      rw [fderivIdentity_34 (hdiff U τ hU y hy 0)]
      simp only [UniformlyEncardCondition.matrixIdentity_3, pow_one]
      exact hEval k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) hZImpl (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, frameCoord, consInProof]) (by rw [hS]; simp [hs, frameCoord,
            consInProof]) U τ hU y hy
  have htan : ∀ p ∈ Z.pts, ∀ a, C.EqnCondition (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [mvPolynomialIdentity_82 he, (hptImpl p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := circleMapInProof_4 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have hvan : ∀ᶠ z in 𝓝 p.1,
          eval (Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [infinitePlaceInProof_41]
        exact (hptImpl _ (hU.2.2 z hz)).2 m
      have h1 := fderivEqZero_13 (C.eqn m) hχ hvan (tendstoGtAtTop_3 j)
      have h2 := congrFun (matrixInProof_954 U τ hU p.1 hpU) j.succ
      simp only [spaceInProof, Fin.cons_succ] at h2
      rw [h2, hτ, infinitePlaceInProof_41, infinitePlaceInProof_41] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => polynomialMvPolynomial_8 (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨hZImpl, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, frameCoord, consInProof]⟩⟩, ?_⟩
  · rw [hSumNonnegIdentity_5, polynomialMvPolynomial_8, Polynomial.map_C, ← hZImpl.1, pow_one]
  · intro p hp
    simp only [infinitePlaceInProof_41]
    refine ⟨hptImpl p hp, htan p hp, linearIndependentInProof_7 fderivInProof_19
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [pairInProof_27 p hp 0]
    simpa using hZetaDistinct p hp
  · intro U τ hU y hy
    exact matrixInProof_954 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [infinitePlaceInProof_41]
    rw [← detIdentityIdentity_13]
    exact hB' _ _ _ _ (by simp) (pairInProof_27 p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [ConeNumPolynomialNumData.valuationIdentity_4, infinitePlaceInProof_41]
    exact hAevalDistinct_18 p hp

end ZetaFrameTheory

open ZetaFrameTheory in
theorem hEval_2 : SubmonoidConditionCondition_3 :=
  fun fderivInProof_19 frameInProof_100 submonoidCondition_6 hEval frameInProof_98 => hDrestrictFrameCoord fderivInProof_19 frameInProof_100 submonoidCondition_6 hEval frameInProof_98

end Arithmetic.Hyperbolic
