import P.EffectiveAbelianVarieties.ThetaValueHeights.ValuationLtOne

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem inlIdentityEqSym_2 (h : subringMvPolynomial Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlIdentity 4 Ω (4 • (a + weierstrassPIdentity l)) = ex (256 * sym a (weierstrassPIdentity l)) • inlIdentity 4 Ω (4 • a) := by
  have e1 : 4 • weierstrassPIdentity l = weierstrassPIdentity (4 • l) := by
    ext i <;> simp [weierstrassPIdentity]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.inlIdentityEqSym (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (weierstrassPIdentity l),
    symIdentity_21, symIdentity_20]
  congr 2
  push_cast; ring

theorem inlIdentityGt (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) 4) : OpensDifferentiableAtToMulData Ω 256 fun a => inlIdentity 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h (mvPolynomialEqAeval b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have hPowEqPowAdd_2 : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [inlIdentity]
  rw [hPowEqPowAdd_2, e, Prod.smul_fst, symEq_2, smulFstSmulSndEq, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3
