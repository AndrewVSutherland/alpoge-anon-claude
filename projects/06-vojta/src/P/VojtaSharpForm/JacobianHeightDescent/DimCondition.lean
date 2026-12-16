module
public import P.VojtaSharpForm.JacobianHeightDescent.System

@[expose] public section

namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition

namespace DimCondition_4

theorem dimLeA_2 {a A : ℕ} (hA : dimInProof a 3 ≤ A) : dimInProof a 1 + 3 ≤ A := by
  have hc : 1000 ≤ dimInProof a 1 := by
    unfold dimInProof
    simp only [pow_one]
    omega
  have h3 : dimInProof a 3 = dimInProof a 1 ^ 3 := by
    unfold dimInProof
    rw [pow_one]
  have toIntegerInProof : dimInProof a 1 + 3 ≤ dimInProof a 1 ^ 3 := by
    rw [show dimInProof a 1 ^ 3 = dimInProof a 1 * dimInProof a 1 * dimInProof a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem lLeAdd_2 {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ existsLogCard a A L i ∧ existsLogCard a A L i ≤ existsLogCard a A L (i + 1) := by
  intro i
  have step : ∀ j, existsLogCard a A L j ≤ existsLogCard a A L (j + 1) := by
    intro j
    show existsLogCard a A L j ≤ A * (existsLogCard a A L j + dimInProof a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem dimLePow_3 {a A L : ℕ} (hA : dimInProof a 3 ≤ A) (hL : 0 < L) :
    ∀ i, existsLogCard a A L i + dimInProof a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := dimLeA_2 hA
  intro i
  induction i with
  | zero =>
    show L + dimInProof a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (existsLogCard a A L i + dimInProof a 1) + 2 + dimInProof a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (existsLogCard a A L i + dimInProof a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end DimCondition_4

theorem dimCondition : DimCondition_4 := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := DimCondition_4.dimLeA_2 hA; omega
  exact ⟨(DimCondition_4.lLeAdd_2 h1 i).1, (DimCondition_4.lLeAdd_2 h1 i).2, DimCondition_4.dimLePow_3 hA hL i⟩

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
