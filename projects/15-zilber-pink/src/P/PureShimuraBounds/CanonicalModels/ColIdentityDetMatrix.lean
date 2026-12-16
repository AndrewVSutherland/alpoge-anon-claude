import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura PureShimuraBounds.K Matrix MvPolynomial PureShimura.AlgebraicCoordinates.K PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open InvariantKernel (mvPowerSeries_2)

theorem mvPolynomialIdentity_11 {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) h t x
theorem idealInclusion : SubringNumberFieldCondition := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) d 0 := ⟨l⟩
  have : ∀ y, CsImpl ℂ (cardGt b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : ElimCardValuationSubringCondition (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : subringInProof_17 κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (finsuppAntidiagIffDegree m) = j) →
      (∀ y, eval (x y) (valuationLtOne_3 c) = 0) → eval p (valuationLtOne_3 c) = 0 := addSubmonoidImp b
  intro _ p _ p' e H j hj P hP v
  have q := subringEqP (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (valuationLtOne_3 c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (finsuppAntidiagIffDegree : subringInProof_17 κ d → _) := by_contra fun z => a (coeffEqZero_5 c z)
      exact u m (coeffIdentity_27 c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, mvPolynomialIdentity_11 hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, mvPolynomialIdentity_11 hP, v y y.2, mul_zero]

variable {D : Dt} {Γ : Subgroup (memPts D.n)} {k j : ℕ} {κ : Type} {s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}
theorem mulGtEval_2 (h : ∀ i, mvPowerSeries_2 D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : mvPowerSeries_2 D Γ 1 (k * j) fun y => eval (s y) P := by
  refine arithmeticActionIff.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.castGtDet from (AutomorphicForms.P.subalgebraInProof_6 D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (AutomorphicForms.P.subalgebraInProof_6 D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (AutomorphicForms.P.subalgebraInProof_6 D).mul_mem hp (arithmeticActionIff.1 (h o)).1
  · rw [show s (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • s y from funext fun i => (arithmeticActionIff.1 (h i)).2 γ hγ y hy, mvPolynomialIdentity_11 hP, pow_mul]
theorem vanishingIdealEqIdeal_2 (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : D.OpensDifferentiableAtToMulData f) (h' : D.OpensDifferentiableAtToMulData g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  exact c.vanishingIdealEqIdeal_2 h h' e
theorem colIdentityDetMatrix : SubsemiringDepSubringCondition_2 := fun colIdentity hilImpl D Γ k κ _ s Δ d R S mvPolynomialBound_2 b n l hd fs detMatrix ind ap subringEqOne => by
  have H := hilImpl (W.existsFderivContDiff D) (Δ * (k + 1) ^ W.existsFderivContDiff D) _ κ D.X s
    (fun j j' P P' a a' e => vanishingIdealEqIdeal_2 colIdentity (mulGtEval_2 fs a).1.1 (mulGtEval_2 fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (detMatrix (k * j) m (fun y i => eval (s y) (P i)) (fun i => mulGtEval_2 fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => idealInclusion _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (subringEqOne j hj _ (mulGtEval_2 fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (mvPolynomialBound_2 hy)

end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
