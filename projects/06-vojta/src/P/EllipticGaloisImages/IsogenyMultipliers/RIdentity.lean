module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint

@[expose] public section

namespace Corollaries

variable {p : ℕ} [Fact p.Prime]

private theorem addIff_36 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h00Impl, h01Impl, h10Impl, h11Impl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00Impl, h01Impl, h10Impl, h11Impl]
theorem rEqAdd {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have mulIdentity_22 := e 0 0
  have hPermIdentity := e 0 1
  have subNeZero := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at mulIdentity_22 hPermIdentity subNeZero
  by_cases h01Impl : N 0 1 = 0
  · by_cases h10Impl : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          addIff_36.2 ⟨by ring, by simp [h01Impl], by simp [h10Impl], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have hFinCasesIdentity : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -hPermIdentity + (R 0 0 - R 1 1) * h01Impl
      have hENNRealIdentity_11 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination subNeZero - (R 1 1 - R 0 0) * h10Impl
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), addIff_36.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [h01Impl, mul_zero]
        exact (mul_eq_zero.mp hFinCasesIdentity).resolve_right hd
      · rw [h10Impl, mul_zero]
        exact (mul_eq_zero.mp hENNRealIdentity_11).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        addIff_36.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination mulIdentity_22
      · field_simp
        linear_combination subNeZero
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      addIff_36.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -mulIdentity_22
    · field_simp
      linear_combination -hPermIdentity

theorem rIdentity_12 {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (commuteInProof_56 : Commute R N) (commuteInProof_57 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := rEqAdd hN commuteInProof_56
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have isIntegralAdjoin_72 : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← isIntegralAdjoin_72, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := rEqAdd hR commuteInProof_57.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end Corollaries
