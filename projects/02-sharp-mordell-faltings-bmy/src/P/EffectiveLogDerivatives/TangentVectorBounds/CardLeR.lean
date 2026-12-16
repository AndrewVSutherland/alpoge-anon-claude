import P.EffectiveLogDerivatives.TangentVectorBounds.DenBind
import P.EffectiveLogDerivatives.TangentVectorBounds.LogHeightEqFinrank

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module AbcStatement
open Fintype (card)

namespace DataImpl

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : DataImpl ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem aevalIdentity_497 (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.ackBound l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.aevalIdentity_309 l
  rw [D.aevalIdentity_338 hD, D.aevalIdentity_338 hN] at hx
  have hc : D.y D.b₀ ^ D.asIdealEqP l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.aevalIdentity_338 hD, h, mul_zero]

theorem logHeightBound_96 (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : NumberFieldQuotOfSizeCondition G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded g (D.p j k))
    (hf : ∀ i, Bounded g (D.f i).1 ∧ Bounded g (D.f i).2) (hι : card ι ≤ g) (hdegImpl : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, hDt⟩ := D.aevalIdentity_497 hom l
  have hb := D.boundedDegreeAckBound hg1 hp hf l.1 (D.ackBoundNeZero l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, hDt, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hd0Impl : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have addBoundCls : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := heightLeFinrank_6 D.y a D.b₀
    rw [← D.divEqInvMulEq, logHeightEqFinrank_2] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => addBoundCls a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hdegImpl
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ hd0Impl]
  rw [logHeightEqFinrank_2]
  calc (finrank ℚ F : ℝ) * ht (D.x l)
      ≤ finrank ℚ F * (G g * (1 + card ι * (logHeight D.y / finrank ℚ F))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) hd.le
        exact mul_le_mul_of_nonneg_left (by linarith) hG
    _ = finrank ℚ F * G g + G g * card ι * logHeight D.y := by linear_combination (G g : ℝ) * hc
    _ ≤ g * G g + G g * g * logHeight D.y := by
        have h1 := mul_le_mul_of_nonneg_right hd' hG
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hι' hG) hH
        linarith
    _ = g * G g * (1 + logHeight D.y) := by ring

theorem logHeightBound_6 (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : NumberFieldQuotOfSizeCondition G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded g (D.p j k))
    (hf : ∀ i, Bounded g (D.f i).1 ∧ Bounded g (D.f i).2) (hι : card ι ≤ g) (hdegImpl : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.logHeightBound_96 hom hQ hg1 hp hf hι hdegImpl l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem cardLeR_2 {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (OverSpecOpensData ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end DataImpl

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
