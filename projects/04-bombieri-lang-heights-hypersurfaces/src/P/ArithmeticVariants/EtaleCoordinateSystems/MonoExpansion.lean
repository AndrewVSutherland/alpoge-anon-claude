module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
import P.EffectiveLogDerivatives.TangentVectorBounds.Indep

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.EtaleCoordinates

private theorem algOfSize_31 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    AlgOfSize g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact MvPolynomialBoundedDegreeCondition.boundedDegree hg (MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
        (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _), by simp⟩

private theorem linearIndependentDual (X : EtaleCoordinates) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem verticalDual_3 (expansion : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {g : ℕ} (hg : 2 ≤ g) :
    X.SubmoduleSpanCondition_7 g X.D := by
  refine ⟨⟨X.vertical, linearIndependentDual X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact algOfSize_31 _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem ordNonneg (E : Finset Nat.Primes) : 0 ≤ eNNRealLeMetric E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem factorialBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.mulLeMax (i := 2) (by have := hG.powBoundInProof_7 g; omega) (by have := hG.addLeMax 2 g; omega)

private theorem clogLeExp {G H G' : ℕ → ℕ} (hG : ValuationCondition G) (hH : ValuationCondition H) (hGH : ∀ b, G^[99] b ≤ H b)
    (hPowBound_114 : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := factorialBound_2 hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.powBoundInProof_4 h3
  have h4Impl : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.mulLeMax h4Impl h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := hPowBound_114 g

theorem monoExpansion : LiftConditionSubmoduleCondition := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs algebraMapInProof_156 hΦ
  have hs : X.s ≤ n := hs
  have hG : ValuationCondition G := hA.1.1
  have hH : ValuationCondition H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have hPowBound_114 : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', toNatInProof_17, -⟩ := id algebraMapInProof_156
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have pNat_3 : X.IntermediateFieldValMaskMaskData (8 * (g + 1)) (G (8 * (g + 1))) J :=
    valuationConditionHk X mono values hG hg₂ (factorialBound_2 hG g)
      (fun b _ => (hG.powLeSize (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (hPowBound_114 b)))) algebraMapInProof_156
  have hΦ₂ := unfoldInProof_2 X hΦ hg₂
  have hD := verticalDual_3 expansion X (g := 8 * (g + 1)) (by omega)
  have hPowLeJ_5 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (clogLeExp hG hH hGH hPowBound_114 g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans toNatInProof_17.1 |>.trans_eq'
      (by push_cast; ring)
  have hG2Impl : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.addBound_4 _).trans' (by omega)
  have hJImpl : 0 < J := by nlinarith
  have hENNRealGt := ordNonneg E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (eNNRealLeMetric E + J / (2 * (g + 1))) J pNat_3 hΦ₂ hD.1 with hform | hbasis
  · exfalso
    have hPowIdentity_192 : X.DisjointSubgroupEquivCondition H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (factorialBound_2 hH g)
        (fun b _ => (hH.powLeSize (by norm_num) le_rfl).trans (hPowBound_114 b)) algebraMapInProof_156
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, maxNonnegative_10, latticeInProof_18, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (eNNRealLeMetric E + J / (2 * (g + 1))) J hPowIdentity_192 hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) hJImpl.le]) hform
    have h1 := below X' E Φ' r' g₁ v' J (by omega) maxNonnegative_10 latticeInProof_18 hv'
    have h0 : X.integralIdentityCoeffIdentity E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ eNNRealLeMetric E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have hFderivIdentity_6 : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left hJImpl.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left hJImpl.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine logBound_226 X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end Arithmetic.V.EffectiveLogDerivatives
