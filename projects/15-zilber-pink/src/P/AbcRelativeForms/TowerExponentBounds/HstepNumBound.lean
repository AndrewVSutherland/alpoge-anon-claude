import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData
import P.EffectiveVojtaInequality.FunctionFieldDerivations.NumBoundBound

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.EffectiveForm (Bounded)
open Fintype (card)

namespace EffectiveFormExplicitInequalities

theorem powBoundInProof_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem mulBoundInProof_164 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := powBoundInProof_231 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem addLePow_34 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end EffectiveFormExplicitInequalities

open EffectiveFormExplicitInequalities Arithmetic.V.EffectiveForm.ModelProximityRelations.LiftCondition_15 in
theorem hstepNumBound_2 : EffectiveFormExplicitInequalities := by
  intro hL a G G' hstepImpl numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := hstepImpl.1
  have hmono := hG.1
  have hdegImpl : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have coeffInProof_54 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundInProof n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', naturalInProof_42, hk'⟩ := hkill k κ A
  set valuationLtIsAlgebraic : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ valuationLtIsAlgebraic := by omega
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') A A κ E valuationLtIsAlgebraic Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have h1 := mulBoundInProof_164 hG g
  have h2 := mulBoundInProof_164 hG (G g)
  have h3 := mulBoundInProof_164 hG (G (G g))
  have h4 := mulBoundInProof_164 hG (G (G (G g)))
  have h5 := mulBoundInProof_164 hG (G (G (G (G g))))
  have h6Impl := mulBoundInProof_164 hG (G (G (G (G (G g)))))
  have h7 := mulBoundInProof_164 hG (G (G (G (G (G (G g))))))
  have h8Impl := mulBoundInProof_164 hG (G (G (G (G (G (G (G g)))))))
  have h9Impl := mulBoundInProof_164 hG (G (G (G (G (G (G (G (G g))))))))
  have ht2Impl : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hA3 : A ≤ G (G (G g)) := (addLePow_34 (by omega) ht2Impl).trans (powBoundInProof_231 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := naturalInProof_42.trans (hmono hsum)
  have hPosOfMulPosRight : valuationLtIsAlgebraic ≤ G (G (G (G (G (G g))))) := by omega
  have coefficientNormInProof_5 : G valuationLtIsAlgebraic ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans (le_trans ?_ (hstepImpl.2 g))
    have intermediateFieldIndepConditionMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepConditionMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valuationLtIsAlgebraic := by positivity
  have kInProof : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormInProof_5) kInProof.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hfam
  have hJImpl : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.logInProof)) kInProof.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (modularFormCard.valueNonneg_7 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainImpl F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.EffectiveFormLiftCondition_3.denNum_9 hL hP (le_max_left _ _) coefficientNormInProof_5 hJImpl.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hPDvdM hProdEqDerivation
    exact denNum_2 (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdegImpl _ _) (fun l => coeffInProof_54 l _ _) hProdEqDerivation hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM)) (le_max_right _ _)

end Arithmetic.RelativeForm
