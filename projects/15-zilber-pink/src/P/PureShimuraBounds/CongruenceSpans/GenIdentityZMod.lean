import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.TransitionMap

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.hRBoundIdentity
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.HeckeFrobenius.Q (subringCard_2)
open PureShimura.LT.A (B)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff castInProof HdImpl)
open PureShimura.matrixInProof_3 (ValuationPrimesFinrankCondition idealEqFinrank)
open PureShimura.Top.MulVecNegTopTheory (linearMapEqBot)
variable {Φ : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem elimGt_9 (epImpl : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 Φ) {D : Dt} {R : ℕ} (s : PureShimuraBounds.mvPowerSeries_3 D R) :
    ∃ E, subalgebraMatrix D E ∧ (∀ x, intermediateFieldInProof_12 D x ↔ E *ᵥ x = x) ∧ PureShimuraBounds.M.Bp (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, subIdentity_4⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  obtain ⟨sq, singleIdentity, -⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have polynomialEqMvPolynomial : ∀ y, r e *ᵥ comapIdentity y = comapIdentity (e *ᵥ y) := fun y => (comapIdentityEqOfReal e y).symm
  replace singleIdentity : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := singleIdentity
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, subIdentity, (singleIdentity x).1, (singleIdentity x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.ofFiniteProdPosGt fun i => PureShimuraBounds.M.ofFiniteProdPosGt fun j => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 ((epImpl D R e s subIdentity_4).1 i j)) fun p v _ h i j =>
      sub_mem (oMembership_9 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => xEqZero_2 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [Dt.ofRealIdentity_2, ← subIdentity_4.1 y t, ← polynomialEqMvPolynomial, ← (singleIdentity _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (singleIdentity x).2, ← mulVec_mulVec, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [comapIdentity, q], polynomialEqMvPolynomial, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (h y t))) (subIdentity_4.2 _).1
theorem genIdentityZMod (g : PureShimuraBounds.submoduleCompletion Φ) (pc : AdelicGaloisAction.submoduleInProof_14) (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (pderivGt : matrixInProof_72) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle Φ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition Φ S) (epImpl : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 Φ)
    (genIdentity : PureShimuraBounds.M.SubfieldSubringCondition Φ) (sub : PureShimuraBounds.M.SubalgebraCastCondition Φ) (rc : PureShimuraBounds.M.OneSubringCondition Φ S) (detMatrixMatrixMembership : PureShimuraBounds.M.OneSubringCondition_2 Φ S) : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 (PureShimuraBounds.casesZero Φ) S := by
  rintro D C c 𝔱 R - factorialBoundIdentity
  have ch := g.subMemSubmodule factorialBoundIdentity.1.1
  have nR : D.n ≤ R := factorialBoundIdentity.1.2.1.1
  have b := factorialBoundIdentity.2.1
  obtain ⟨d, d1, d0, G⟩ := genIdentity D c 𝔱 R factorialBoundIdentity
  obtain ⟨E, ce, kl, zMod_11⟩ := elimGt_9 epImpl factorialBoundIdentity.1
  choose D₁ differentiableAtInProof_34 φ z l s _ using fun U : {U // ValuationPrimesFinrankCondition c 𝔱 U} => sub D c 𝔱 R factorialBoundIdentity U U.2
  have mk := PureShimuraBounds.M.ofFiniteProdPosGt fun U => PureShimuraBounds.M.impMulPos (fkImpl.rangeIdentity_2 (Φ (Φ R))) (fun p v _ h σ t =>
    (traceEqZero (D₁ U) _ 3 (Φ R) (s U).1 PureShimuraBounds.M.subringInProof_30 (pderivGt _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : MvPolynomialIsHomogeneousCondition D.L (1 : FlipCondition D.n ℚ) ∧ ∀ a, HdImpl D c a → idealEqFinrank 1 *ᵥ LT.A.idealEqFinrank a = LT.A.idealEqFinrank a := ⟨fun x => by simp, fun a _ => by rw [singleIdentity_4, one_mulVec]⟩
  have a := PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 mk zMod_11) (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.coprimeGt d0) (PureShimuraBounds.M.coprimeGt three_pos))
  refine ⟨⟨PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 a (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.primeFactorsCardMem g (Φ R) D.n d0))) (PureShimuraBounds.M.ofFiniteProdPosGt fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, zMod_11⟩, dp, _⟩, al⟩, h⟩ M elimInProof_8 σ u F m => elimMono hp b G dp m ce kl zMod_11 o.1 o.2 (mul_pos elimInProof_8.1 d0) fun U t => ?_) (by omega),
    PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGtLeISup fun U => (r U).2) (PureShimuraBounds.M.onePosMatrixGt (Φ (Φ R)))) (PureShimuraBounds.M.impPrime a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, zMod_11⟩, dp, p3Impl⟩ M j countableMvPolynomial => ?_) (by omega)⟩,
    PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGtLeISup fun U => detMatrixMatrixMembership _ _ _ _ (l U).one.1 rfl (s U)) (PureShimuraBounds.M.impPrime a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => finsuppAntidiagIffDegree hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m (by simpa using ⟨elimInProof_8.1, d0⟩), h _ _ (coeffGtLePow hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (linearMapEqBot (l ⟨U, t⟩).natDegreeEqQ.2.1))) (subringCard_2 elimInProof_8 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using countableMvPolynomial))) d0
    have inlInr_2 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => elimMono hp b G dp m ce kl zMod_11 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      elimMono hp b G dp m ce kl zMod_11 ty.1.choose_spec.2.1.1 (fun _ => sumCongrDotProductSmulEq hp p3Impl b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m inlInr_2, (h ⟨U, t⟩ _ j (countableMvPolynomial.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := finrankBound (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m inlInr_2, (h ⟨U, t⟩ _ j (countableMvPolynomial.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end PureShimura.HeckeFrobenius.hRBoundIdentity
