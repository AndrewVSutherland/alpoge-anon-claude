import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomial5
import P.ArithmeticHyperbolicity.ModelsAndBlowups.VIdentity
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Values
import P.ArithmeticHyperbolicity.ModelsAndBlowups.FderivIdentity
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Constants

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic.Hyperbolic.Log

namespace ZetaFrameTheory

open Arithmetic.Hyperbolic.ZetaFrameTheory (valuesInProof aevalEqZero_29 ptsLeEval
  polynomialNeZero_4 fderivIdentity_34 differentiableAtGtDerivation)
open Arithmetic.Hyperbolic.RankMatrixRankEqFinrankSpanColsTheory (aevalNeZero_2 linearIndependentCons)

theorem detIdentityIdentity_13 {n : ℕ} (v : Space n) : detIdentity (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + detIdentity v := by
  simp [detIdentity, Fin.sum_univ_succ]

theorem hDrestrictFrameCoord (fderivInProof_19 : DepLamAllDepData) (frameInProof_101 : ConeIsCompactCondition) (submonoidCondition_6 : SubmonoidCondition_3)
    (hEval : MvPolynomialDerivationCondition) (frameInProof_98 : MvPolynomialPolynomialCondition_2) : ModelPairCondition := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, hDrestrict⟩ := hP
  obtain ⟨hξ, hD, hζ, hFrame_81, hFrame_82⟩ := hN
  choose c hcx hPolynomialEqZero_4 using fun j => hDrestrict (D j)
  obtain ⟨β, hβ⟩ := aevalNeZero_2 (consInProof Y.x D) (linearIndependentCons Y hD)
  set s := frameCoord (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (adjugateEqPerm (consInProof Y.x D) β) with hs
  obtain ⟨t, Δ, Z, hZImpl, hS0⟩ := submonoidCondition_6 k K (LeadCarrier n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ hCardIdentity_4 using hS0
  obtain ⟨S, hS, hSumNonnegIdentity_5⟩ : ∃ S : LeadCarrier n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, subalgebraMetric ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases hvImpl : v = .frame 0 0
    · subst hvImpl
      simp [hs, frameCoord, consInProof, Y.x_zero, polynomialEqMvPolynomial_2]
    · simp only [hvImpl, ↓reduceIte]
      exact hCardIdentity_4 v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, frameCoord, consInProof]
  set w := valuesInProof Δ S with hw
  have hΔ : ∀ p ∈ Z.pts, toAffinePoint_14 p (Polynomial.C Δ) ≠ 0 := fun p hp => polynomialNeZero_4 hZImpl hp
  have hrel : ∀ G : MvPolynomial (LeadCarrier n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.pts,
      aeval (w p) G = 0 :=
    fun G hG p hp => aevalEqZero_29 hZImpl hS hG hp
  have infinitePlaceInProof_41 : ∀ {ι : Type} (e : ι → LeadCarrier n Y.M C.R) (p : Space n × ℂ),
      Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [UniformlyEncardCondition.matrixIdentity_3, hw, valuesInProof, pow_one]
    rw [hZImpl.polynomialEqEval_4, derivationIdentity_3]
  have hValuationIdentity_38 : (fun b a => aeval s (mvPolynomialInProof_479 θ u b a)) = consInProof_3 ω ε D := by
    rw [aevalEqCons, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [consInProof_3, (hu a).2]
    | succ j => simp [consInProof_3, hs, frameCoord, hPolynomialEqZero_4 j a]
  have hFrameIdentity_15 : ∀ p, C.finrankEqLogHeight (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (mvPolynomialInProof_479 θ u b a) := by
    intro p
    rw [aevalEqCons]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.finrankEqLogHeight, (hu a).1, aeval_def]
    | succ j => simp [Pair.finrankEqLogHeight, sumEqRange, hθ, aeval_def]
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
    refine (hC _).2 ⟨fun h0 => by simpa [h00Impl p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have hMatrixGt : ∀ p ∈ Z.pts, adjugateEqPerm (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (adjugateEqPerm (fun a i => X (LeadCarrier.frame a i)) β * X LeadCarrier.frameInProof_109 - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [mvPolynomialEqInl_2]
      simp [hs, frameCoord, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [mvPolynomialEqInl_2] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.pts, ∀ j i, w p (.frame j.succ i) =
      sumEqRange C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (LeadCarrier.frame j.succ i) -
        ∑ r, X (LeadCarrier.lift j r) * rename (LeadCarrier.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ LeadCarrier.frame 0 = Y.x from hsx]
      simp [hs, frameCoord, consInProof, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [sumEqRange, hσ, aeval_def, Function.comp_def]
  have pairInProof_27 : ∀ p ∈ Z.pts, ∀ i, conjIdentity (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.finrankEqLogHeight (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (conjIdentity (fun a α => MvPolynomial.C (l i a α)) (fun a => X (LeadCarrier.frame 0 a))
        (mvPolynomialInProof_479 θ u) - mvPolynomialInProof_311 k i * X LeadCarrier.zeta) (by
      rw [map_sub, map_mul, aeval_X, aevalMvPolynomial_4, sub_eq_zero]
      rw [aevalEqConjIdentity_2]
      simp only [aeval_C, aeval_X]
      rw [hsx, hValuationIdentity_38]
      simpa [hs, frameCoord] using hFrame_81 i) p hp
    rw [map_sub, map_mul, aeval_X, aevalMvPolynomial_4, sub_eq_zero] at h1
    rw [aevalEqConjIdentity_2] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [hFrameIdentity_15, ← hcoord p hp]
    exact h1
  have hbdImpl : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.pts,
      ‖w p (.frame 0 a) * adjugateEqPerm (C.finrankEqLogHeight (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * detIdentity fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := ptsLeEval hZImpl frameInProof_98 hS (X (LeadCarrier.frame 0 a) * adjugateEqPerm (mvPolynomialInProof_479 θ u) α)
      (fun i => mvPolynomialInProof_311 k i * X LeadCarrier.zeta) (by
        simp only [map_mul, aeval_X, aevalMvPolynomial_4]
        rw [mvPolynomialEqInl_2]
        rw [hValuationIdentity_38]
        simpa [hs, frameCoord, consInProof] using hFrame_82 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aevalMvPolynomial_4] at h1
    rw [mvPolynomialEqInl_2] at h1
    rw [hFrameIdentity_15, ← hcoord p hp]
    exact h1
  choose B hB using hbdImpl
  obtain ⟨B', hB'⟩ := conjIdentityBound fderivInProof_19 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.pts, (fun i => w p (.frame 0 i)) ∈ C.valuationBound_6 := by
    intro p hp
    have hy := hptImpl p hp
    obtain ⟨hHbdryFibre, -, -, ⟨subalgebraMatrixOfReal, hMulLeJ, -⟩, hbdry⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', sumEqRange C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨subalgebraMatrixOfReal, hMulLeJ⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.OrthonormalCondition (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, linearIndependentInProof_15 fderivInProof_19 (hMatrixGt p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.EqnCondition _ (fun i => w p (.frame a i))
      rw [← hc']
      exact hHbdryFibre c'
    refine ⟨hy, hbdry.1 fun V hV => ?_⟩
    exact vIdentity_45 C.field _ _ hB
      ((((frameInProof_101 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => polynomialMvPolynomial_8 (S (.frame 0 i)), fun j r => polynomialMvPolynomial_8 (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨hZImpl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, frameCoord, consInProof]⟩⟩, ?_⟩
  · rw [hSumNonnegIdentity_5, polynomialMvPolynomial_8, Polynomial.map_C, ← hZImpl.1, pow_one]
  · intro p hp
    rw [infinitePlaceInProof_41 (LeadCarrier.frame 0) p]
    simp only [infinitePlaceInProof_41]
    refine ⟨hinner p hp, hptImpl p hp, linearIndependentInProof_7 fderivInProof_19
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [pairInProof_27 p hp 0]
    simpa using hZetaDistinct p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.pts := hU.2.2 y hy
    funext i
    have hd := hEval k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) hZImpl
      (fun i' => hD i' j) (by rw [hS]; simp [hs, frameCoord, consInProof])
      (by rw [hS]; simp [hs, frameCoord, consInProof]) U τ hU y hy
    have e0 : (fun z => Z.matrixIdentity_3 (fun i => polynomialMvPolynomial_8 (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => derivationInProof_2 (polynomialMvPolynomial_8 (S (.frame 0 i))) (z, τ z) / eval z Z.metricStrictBound := by
      funext z
      simp [UniformlyEncardCondition.matrixIdentity_3]
    have e1 : derivationInProof_2 (polynomialMvPolynomial_8 (S (.frame j.succ i))) (y, τ y) / eval y Z.metricStrictBound =
        w (y, τ y) (.frame j.succ i) := by
      simpa [UniformlyEncardCondition.matrixIdentity_3] using congrFun (infinitePlaceInProof_41 (LeadCarrier.frame j.succ) (y, τ y)) i
    rw [fderivIdentity_34 (fun i' => by
      simpa [UniformlyEncardCondition.matrixIdentity_3] using differentiableAtGtDerivation Z (polynomialMvPolynomial_8 (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, infinitePlaceInProof_41 (LeadCarrier.frame 0), infinitePlaceInProof_41 (LeadCarrier.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [infinitePlaceInProof_41 (LeadCarrier.frame 0) p]
    simp only [infinitePlaceInProof_41]
    rw [← detIdentityIdentity_13]
    exact hB' _ _ _ _ (by simp) (pairInProof_27 p hp) fun a α => hB a α p hp
  · intro p hp
    rw [infinitePlaceInProof_41 (LeadCarrier.frame 0) p]
    exact hAevalDistinct_18 p hp

end ZetaFrameTheory

theorem hEval_2 : SubmonoidConditionCondition_3 :=
  fun fderivInProof_19 frameInProof_101 _ submonoidCondition_6 hEval frameInProof_98 =>
    ZetaFrameTheory.hDrestrictFrameCoord fderivInProof_19 frameInProof_101 submonoidCondition_6 hEval frameInProof_98

end Arithmetic.Hyperbolic.Log
