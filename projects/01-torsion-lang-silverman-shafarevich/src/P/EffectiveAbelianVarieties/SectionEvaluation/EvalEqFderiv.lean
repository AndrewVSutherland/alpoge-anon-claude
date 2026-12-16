import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.SectionEvaluation.ResidualResidualOfDenseOpen
import P.EffectiveAbelianVarieties.SectionEvaluation.NonemptyOfIsPushforward
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AddGroupDiscreteTopology
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
set_option autoImplicit false

namespace CanonicalHeights.P.ResidualBothTheory
open CategoryTheory AlgebraicGeometry Filter Matrix ThetaCharacteristics.K ExplicitAbelianVarieties ExplicitAbelianVarieties.ModelTranscendentalCondition ExplicitAbelianVarieties.RelativeFormImpl

theorem castAddEqV {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : subringMvPolynomial W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → toLexInProof (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, valuationIdentity_24 W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ valuationIdentity_24 W b = s • Y (π b)) ∧ ∀ a, ∃ b, valuationIdentity_4 4 W a = valuationIdentity_24 W b := by
  obtain ⟨Λ, -, idealInProof_2⟩ := ComplexTori.T.addSubgroupIff_3 sg
  obtain ⟨π, hπ⟩ := sg.algebraMapEqAeval
  have idealSpan : ∀ v, valuationIdentity_24 W v = inlIdentity 4 W v := fun v => _root_.funext (valuationIdentityEqIntermediate sg _)
  have valuationLeOne : ∀ v, valuationIdentity_24 W v ≠ 0 := fun v => valuationIdentityNeZero sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, periodPair 4 W, idealInProof_2.diff, fun v => ⟨valuationLeOne v, _, left_ne_zero_of_smul (((idealSpan v).trans (sg.inlIdentityEqPow 4 v)).symm.trans_ne (valuationLeOne v)), ((idealSpan v).trans (sg.inlIdentityEqPow 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (valuationIdentity_4 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem aevalIdentity_16 {K : Ground} {A : Arithmetic.AbelianHeights.AbelianVariety K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ ThetaConstants.repEqZero.EncArrTopEncData (avImpl A) e} (t : ThetaConstants.repEqZero.subringInProof_7 (avImpl A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).xIdentity_2 ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.algebraMapEqAeval
  have := isAdicCompleteIdeal
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (CanonicalHeights.P.AddGroupBasicOpenTheory.surjectiveMulVec dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).xIdentity_2) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg AllData.Pt.xIdentity_2 r)
      (fun w U s => AllData.ev (u w).xIdentity_2 U s) (fun w U s h => ?_) (fun U s => x.differentiableAtGtTop U s), fun a h => ?_⟩
  · exact (show AllData.ev (u w).xIdentity_2 U s = CanonicalHeights.P.DerivationIsTranscendenceBasisDual.ev _ h s from dif_pos h).symm ▸ CanonicalHeights.P.DerivationIsTranscendenceBasisDual.valueNeZero_13 _ h s
  · rw [hj, ← hπ]
    exact h
end CanonicalHeights.P.ResidualBothTheory

open CanonicalHeights.P.ResidualBothTheory ThetaCharacteristics.K ExplicitAbelianVarieties ExplicitAbelianVarieties.RelativeFormImpl Arithmetic.AbelianHeights.RelativeForm in
theorem CanonicalHeights.P.evalEqFderiv (snd : CanonicalHeights.InlIdentityUnivCondition) (pl : Arithmetic.AbelianHeights.SmoothPlaces.MetricDistPData) : CanonicalHeights.SubringCharZeroCondition := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := castAddEqV s.minpolyIdentity.sg
  obtain ⟨L, q, linearMapFstAdd, hq, hL⟩ := aevalIdentity_16 s.emb.tr
  have := isAdicCompleteIdeal
  obtain ⟨z, ⟨z0, existsEqNegOfNatSmul⟩, isAlgebraicIff⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (linearMapFstAdd.comp (h2.comp π.symm.surjective))
    (adjoinEqTop CanonicalHeights.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (linearIndependentGtSubmodule h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, tendstoGtAtTop, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (algebraMapIdentity K)).2.2.1 (s.j (χ (π.symm z))) (hL _ isAlgebraicIff)
  have e' : vEqAlgebraicIndependent (valuationIdentity_24 s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ tendstoGtAtTop)
  exact ⟨{
    p := valuationIdentity_24 s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    valueNeZero_53 := fun b => (hY b).1
    down_up := h1
    hMap_36 := fun σ h => (h3 σ h).1
    hMap_96 := fun σ h => (h3 σ h).2.1
    pointsConditionDown := fun σ h => (h3 σ h).2.2.1
    pointsCondition_5 := fun σ h => (h3 σ h).2.2.2
    fourNeZeroFwd := add
    dependent := dep
    equations := eqn
    specIdentity := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero tendstoGtAtTop z0), e'.symm ▸ existsEqNegOfNatSmul, hξ⟩ }⟩
