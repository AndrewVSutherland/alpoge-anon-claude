module

public import P.BinaryFormInterpolation.NodePolynomials.MulDivByMonicCancelLeftNode
public import P.BinaryFormInterpolation.NodePolynomials.DifferentialEqAevalAeval
public import P.BinaryFormInterpolation.NodePolynomials.OfRealMulNonposOfNonposOfNonneg
public import P.BinaryFormInterpolation.NodePolynomials.MvPolynomial2
public import P.BinaryFormInterpolation.NodePolynomials.MvPolynomial

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem grpOverLeMul_3 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.intermediateFieldFrame / b) :
    (differentialEqAevalAeval (A.pl ℓ).T ((A.realize ℓ (F.subInProof_83 b B)).map F.matrixInProof_40) (fun s => matrixInProof_332 F b (s * b)) t).map
        (matrixInProof_332 F b (t * b)) ≤
      F.subInProof_137 ℓ (B (2 * F.intermediateFieldFrame - t * b)) b (2 * F.intermediateFieldFrame - t * b) := by
  have hm : t * b + b ≤ 2 * F.intermediateFieldFrame := by
    have h1 : t + 1 ≤ 2 * F.intermediateFieldFrame / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.intermediateFieldFrame / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.intermediateFieldFrame := Nat.div_mul_le_self _ _
  have hHiLeMul : NodeIfTrueTheory.matrixInProof_362 F (t * b) = 1 - NodeIfTrueTheory.matrixInProof_385 F (t * b) := by
    unfold NodeIfTrueTheory.matrixInProof_362 NodeIfTrueTheory.matrixInProof_385
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have hAddBound_17 : (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (NodeIfTrueTheory.matrixInProof_385 F (t * b)) ⊥).map
      (NodeIfTrueTheory.matrixInProof_362 F (t * b)) =
      A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (NodeIfTrueTheory.matrixInProof_385 F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (NodeIfTrueTheory.matrixInProof_385 F (t * b)) ⊥).1,
        arithmeticAction (A.pl ℓ).T.W (NodeIfTrueTheory.matrixInProof_362 F (t * b)) y = y := by
      intro y hy
      have h0 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 (SubmoduleSystem.Sub.iffIffConst.1 inf_le_right hy)
      simp only [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at h0
      rw [hHiLeMul, arithmeticActionIdentity_8, arithmeticActionEqEval, h0, sub_zero]
    ext x
    rw [SubmoduleSystem.Sub.specIffTop]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (NodeIfTrueTheory.matrixInProof_385 F (t * b)) ⊥).map F.matrixInProof_40).map
          (matrixInProof_332 F b (t * b)) :=
        SubmoduleSystem.Sub.monoIdentity _ (NodeIfTrueTheory.grpOverBound_17 F ℓ hb finiteIndexInProof_16 hB hfin ht)
    _ = (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (NodeIfTrueTheory.matrixInProof_385 F (t * b)) ⊥).map
          (NodeIfTrueTheory.matrixInProof_381 F b (t * b)) := by
        conv_lhs => rw [← hAddBound_17]
        rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity,
          NodeIfTrueTheory.matrixIdentity_405 F hm]
    _ ≤ _ := NodeIfTrueTheory.grpOverLeMul_4 F ℓ hb finiteIndexInProof_16 hB hfin ht

end ArtinLSeries.NodeInterpolation.NodeXPowCompTheory
