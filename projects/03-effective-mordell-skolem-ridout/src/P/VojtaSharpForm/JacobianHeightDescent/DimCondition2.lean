module
public import P.VojtaSharpForm.JacobianHeightDescent.System

@[expose] public section

namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition

namespace DimCondition_7

private theorem dimLeA {a A : ℕ} (hA : dimInProof a 3 ≤ A) : 2 * dimInProof a 1 + 3 ≤ A := by
  have hc : 1000 ≤ dimInProof a 1 := by simp only [dimInProof, pow_one]; omega
  have h3 : dimInProof a 3 = dimInProof a 1 * dimInProof a 1 * dimInProof a 1 := by simp only [dimInProof]; ring
  rw [h3] at hA
  have h4 : 3 * dimInProof a 1 ≤ dimInProof a 1 * dimInProof a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : dimInProof a 1 * dimInProof a 1 ≤ dimInProof a 1 * dimInProof a 1 * dimInProof a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem dimIdentity_29 (a A L i : ℕ) :
    A * (existsLogCard a A L (i + 1) + dimInProof a 1) = A * (A * (existsLogCard a A L i + dimInProof a 1)) + A * (dimInProof a 1 + 2) := by
  simp only [existsLogCard]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * dimInProof a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (existsLogCard a A L i + dimInProof a 1) + A * (dimInProof a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [existsLogCard, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * dimInProof a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [dimIdentity_29]
    have hA2 : 2 ≤ A := by omega
    set z := A * (existsLogCard a A L i + dimInProof a 1)
    set B := A * (dimInProof a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end DimCondition_7

theorem dimCondition_4 : DimCondition_7 := by
  intro a A L n hA hL hn
  have hA' := DimCondition_7.dimLeA hA
  have hb := DimCondition_7.bound hA' hL n
  have hc : n + 1 ≤ dimInProof a 1 := by
    simp only [dimInProof, pow_one]
    omega
  have : dimInProof a 1 + 2 ≤ A * (dimInProof a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
