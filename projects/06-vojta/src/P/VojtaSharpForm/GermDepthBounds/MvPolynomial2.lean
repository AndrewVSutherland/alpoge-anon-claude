module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
public import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory (supportCoeffIdentity supportCoeffBound_2 supportCoeffBound supportCoeffLeNatAbs)
open Fintype (card)

namespace GermConditionCondition

def mvPolynomialInProof_103 (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem supportCoeffEqOne_9 {σ : Type} (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, supportCoeffLeNatAbs]
  rfl

theorem mvPolynomialInProof_733 {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    MatrixDerivationCondition N b (mvPolynomialInProof_103 s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [supportCoeffIdentity, supportCoeffEqOne_9, mul_one]
    refine (supportCoeffBound _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, supportCoeff (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (supportCoeffBound_2 _ _).trans (by rw [supportCoeffEqOne_9, supportCoeffEqOne_9])
      _ = s := by simp

theorem aevalEqSum_12 {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (mvPolynomialInProof_103 s) =
      -(∑ i, x i * w i) * z := by
  simp [mvPolynomialInProof_103, map_sum]

theorem dimBound_17 (a L : ℕ) : L + 2 + dimInProof a 1 + dimInProof (a + 2) 1 ≤ L + dimInProof a 2 := by
  simp only [dimInProof, pow_one]
  nlinarith

end GermConditionCondition

open GermConditionCondition in
theorem ltTwoPowSelfBasis : GermConditionCondition := by
  intro primesCondition_5 hPBound_6 _ finrankInProof_27 hVal hInv hCompInProof_10 pderivInProof_13 F _ 𝒢 a X L f v hR hf hvImpl
  obtain ⟨hsa, hALeL, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have hpowImpl : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, hNatDegreeLeN_2, hAevalGtElim, hAevalEqZero_3⟩ := hCompInProof_10 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have hAddEqBy_228 : ∀ o, 𝒢.CoeffEvalCondition X (L + 1) (y o) := by
    rintro (_ | i)
    · exact primesCondition_5 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (hPBound_6 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.CoeffEvalCondition X (L + 1 + dimInProof a 1) (aeval y (pderiv o Q)) := fun o =>
    finrankInProof_27 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard hAddEqBy_228 (hNatDegreeLeN_2 o)
  have pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a X (L + 1 + dimInProof a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (sizeInProof_2 hX1 le_rfl (sizeBound_2 ?_) hs)⟩
    have := dimBound_17 a L
    rw [dimEqOne]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    hVal F 𝒢 a X (L + 1 + dimInProof a 1) _ pNat_3 (hw none) hAevalEqZero_3
  have hui : 𝒢.CoeffEvalCondition X (L + 1 + dimInProof a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + dimInProof a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← pderivInProof_13 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v hAevalGtElim, mul_assoc, mul_inv_cancel₀ hAevalEqZero_3, mul_one]
  have hDim_13 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.CoeffEvalCondition X (L + 2 + dimInProof a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact primesCondition_5 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact primesCondition_5 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (hvImpl i)
    · exact primesCondition_5 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have hcardImpl : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + dimInProof a 1) :=
    (show 3 ≤ size 1 by decide).trans (sizeBound_2 (by omega))
  have hSumMemSupport : 𝒢.s ≤ X ^ size (L + 2 + dimInProof a 1) :=
    ((sizeBound_3 _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := finrankInProof_27 F 𝒢 (a + 2) X (L + 2 + dimInProof a 1) _ _ (mvPolynomialInProof_103 𝒢.s) (by omega)
    (by omega) hX hcardImpl hDim_13 (mvPolynomialInProof_733 hsize hSumMemSupport)
  rw [aevalEqSum_12, ← hvf] at key
  exact primesCondition_5 F 𝒢 X _ X _ _ hX1 le_rfl (dimBound_17 a L) key

end Arithmetic.V.SharpForm
