module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem leSelfPowHgood (hB : MvPolynomialDataCondition_10) (hD : PrimeMvPolynomialCondition_19) (h2 : PrimeZModCondition_18) (hS : PrimeMvPolynomialCondition_33) (hE : PrimeSupIdentityCondition) (h3 : PrimeMvPolynomialCondition_18) : MvPolynomialDataCondition_14 := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, hDl, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, hDl, ?_⟩
  intro ν hν p hp hpD sqrtInProof_32 x hx
  have hPBound : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hgood : SquarefreeCondition p a b Φ := hg p hp hpD (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ hgood hPBound
  obtain ⟨Q, E, T, hT, hEqInProof_35, hiso, hEb, hind, hNeInProof⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ hgood hν sqrtInProof_32 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨supIdentity p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, hNeInProof, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ hgood hν sqrtInProof_32 hT hEqInProof_35 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ hgood hPBound hr₁ hd₁ hr hd hind)

end Arithmetic.Roth.WittDerivationOperator
