module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submoduleInProof_14 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittVectorDegrees.existsPrimeCharP 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWeightTheory.matrixInProof_227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWeightTheory.elimInrIffLab hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), pMemSubmodule.2 ⟨fun i => depIffSupport.2 fun a ha => ?_,
    fun v e he torsionPoints_2 => submoduleIffSig.2 fun I a ha => ?_⟩⟩
  ·
    have hupImpl := hP.up 0 i
    rw [show XNeZeroWeightTheory.matrixInProof_227 (WittVector p K) 0 = 1 from rfl, WittVectorDegrees.arithmeticActionEqEval, WittVectorDegrees.depEqQ] at hupImpl
    have hinj : Function.Injective fun w : elimInr (depInProof 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (hupImpl _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [XNeZeroWeightTheory.finsuppIdentity_14, div_le_iff₀ hpmImpl]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) hpmImpl.le]
  ·
    have hx := XNeZeroWeightTheory.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) hpmImpl.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((XNeZeroWeightTheory.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (XNeZeroWeightTheory.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, XNeZeroWeightTheory.sumIdentity_14, le_div_iff₀ hpmImpl]
    push_cast
    nlinarith

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
