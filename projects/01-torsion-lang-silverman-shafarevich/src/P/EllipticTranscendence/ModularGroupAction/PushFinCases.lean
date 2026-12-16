import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.HgoodPolynomial
import P.EllipticTranscendence.ModularGroupAction.IdealZero
import P.EllipticTranscendence.ModularGroupAction.PushIdentityOneSmul
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

theorem pushIdentity_6 (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem pushIdentity_21 (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem colIdentityEqPush_2 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : colIdentity (push g p) (push g r) = push g (colIdentity p r) := by
  rw [colIdentityEqPush, mulEqOne_73, one_smul]

theorem pushIdentity_13 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (heImpl : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have haddImpl : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [pushIdentity_6, map_add, map_add, pushIdentity_6, hp, hq]
  have hsmulImpl : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [pushIdentity_21, map_smul, map_smul, pushIdentity_21, hp]
  have hPushIdentity_6 : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (colIdentity p r)) = push h (θ (colIdentity p r)) := by
    intro p r hp hr
    rw [← colIdentityEqPush_2, hbrImpl, hp, hr, hbrImpl, colIdentityEqPush_2]
  have subalgebraInProof_4 : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := hsmulImpl e⁻¹ _ h0
    have eeImpl : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [eeImpl] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := hsmulImpl e'⁻¹ _ h2
    have eeImpl : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [heImpl]
    rwa [eeImpl] at this
  have E1Impl : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := hsmulImpl (1 / 2) _ (hPushIdentity_6 _ _ subalgebraInProof_4 E2)
    rwa [colIdentityIdentity_6] at this
  exact finCasesHsmul (fun q => θ (push g q) = push h (θ q)) haddImpl hsmulImpl subalgebraInProof_4 E1Impl E2

theorem algebIdentity_3 {n : ℕ} (α0 : cardCharZero n) {α α' : ℂ → Fin n → ℂ} (h : ValuationCondition α0 α)
    (he : ∀ u ∈ HsInProof, α u = α' u) : ValuationCondition α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem algebraMapIdentity_631 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) : algebraMapInProof_7 (g * h) z = algebraMapInProof_7 g (algebraMapInProof_7 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, mul_smul]

theorem arithmeticActionEqMul {n : ℕ} (γ gcdInProof_2 : Fin n → SL(2, ℤ)) (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) :
    arithmeticActionImpl γ (arithmeticActionInProof_3 gcdInProof_2 P u) = arithmeticActionInProof_3 (γ * gcdInProof_2) P u := by
  funext k
  simp only [arithmeticActionImpl, arithmeticActionInProof_3, Pi.mul_apply]
  rw [algebraMapIdentity_631 _ _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k)]

theorem overValuationCondition (lamInProof_82 : IndepConditionOverCondition) : IndepConditionColIdentityCondition_2 := by
  intro n X i hi k hk _ θ hbrImpl hθ γ hγ
  have hOver : ∀ (gcdInProof_2 : Fin n → SL(2, ℤ)) (P : cardCharZero n), Over P X.C →
      ValuationCondition X.α0 (arithmeticActionInProof_3 gcdInProof_2 P) →
      θ (push (γ i) (overInProof_3 gcdInProof_2 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (overInProof_3 gcdInProof_2 P X.S0 ⟨i, hi⟩)) := by
    intro gcdInProof_2 P hP hg
    have hξ := hgoodPolynomial n X gcdInProof_2 P hP hg
    have hg' : ValuationCondition X.α0 (arithmeticActionInProof_3 (γ * gcdInProof_2) P) :=
      algebIdentity_3 _ (hγ _ hg) (fun u hu => arithmeticActionEqMul γ gcdInProof_2 P hu)
    have hAevalIffEval := hgoodPolynomial n X (γ * gcdInProof_2) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ hAevalIffEval
    rw [← pushEqMul γ gcdInProof_2 P X.S0 ⟨k, hk⟩, ← pushEqMul γ gcdInProof_2 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨gcdInProof_2, colIdentityMemValuationSubring, hP1, hg1, e, he, hx1⟩, ⟨gcdInProof_3, BinaryPolynomialImpl, hP2, hg2, e', heImpl, hx2⟩⟩ := lamInProof_82 n X i hi
  have h0 := hOver gcdInProof_2 colIdentityMemValuationSubring hP1 hg1
  have h2 := hOver gcdInProof_3 BinaryPolynomialImpl hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact pushIdentity_13 θ hbrImpl (γ i) (γ k) e he.ne' h0 e' heImpl.ne' h2

end MatrixGroupsMaxSynthPendingDepthTheory

theorem pushInProof_10 (h : IndepConditionOverCondition) : IndepConditionColIdentityCondition_2 := MatrixGroupsMaxSynthPendingDepthTheory.overValuationCondition h

end JInvariantUnlikelyIntersections.I
