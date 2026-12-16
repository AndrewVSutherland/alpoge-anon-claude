module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem smulIdentity_19 (h₀ : NumberFieldTopFormModelCondition_14) (h₁ : NumberFieldLogCondition_26)
    (h₂ : NumberFieldSupportCondition_4) (h₃ : TopFormModelSmulCondition) (h₄ : NumberFieldTopFormModelCondition_7) (m : TopFormModel L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.eReal_2).Finite)
    (hvalImpl : ∀ w, m.eReal_2 w ≠ ⊤ ∧ m.eReal_2 w ≠ ⊥) (hreg : m.Regular) :
    (m.smul c hc).eReal = m.eReal := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.eReal_2 w = ((m.eReal_2 w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (hvalImpl w).1 (hvalImpl w).2).symm
  have hF' : ∀ w, (m.smul c hc).eReal_2 w = (((m.eReal_2 w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have hSupportEqBy_32 : (Function.support fun w => (m.eReal_2 w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have hSupportEqBy_41 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have hSmulEqBy : (m.smul c hc).Regular := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have hSupportEqBy_37 : (Function.support (m.smul c hc).eReal_2).Finite := by
    refine (hSupportEqBy_32.union hSupportEqBy_41).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have hAevalEqAlgebraMap_3 : ∀ w, (m.smul c hc).eReal_2 w ≠ ⊤ ∧ (m.smul c hc).eReal_2 w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).eReal_2 w).toReal = (m.eReal_2 w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have hExpBound_8 : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).eNNReal s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.eNNReal s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.eNNReal s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ hSmulEqBy hSupportEqBy_37 hAevalEqAlgebraMap_3, h₀ g L K m hreg hfin hvalImpl, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib hSupportEqBy_32 hSupportEqBy_41, hsa, Finset.sum_congr rfl fun s _ => hExpBound_8 s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end TopFormModel

theorem existsMvPolynomial_14 (h : MatrixSiegelCondition_62) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
      RingHomKerCondition L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold RingHomKerCondition
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem unfoldTopFormModelEq (h₅ : NumberFieldTopFormModelCondition_10) (h₆ : TopFormModelCoordCondition_3)
    (h₇ : TopFormModelCoordCondition_2) (h₈ : TopFormModelENNRealCondition) (m m' : TopFormModel L K g)
    (hValuationIff : m.SubringGenCondition_3 m') : m.eReal = m'.eReal := by
  have hfin : ∀ w, m.eReal_2 w = m'.eReal_2 w := by
    intro w
    unfold TopFormModel.eReal_2 TopFormModel.inLogLatticeAlgebraMap
    simp only [h₅ g L K m m' hValuationIff]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', hring⟩ := h₆ g L K m m'
  have hn : n.SubringGenCondition_3 n' := by
    have e₁ : m.natDegreeIdentity = n.natDegreeIdentity := by simp only [TopFormModel.natDegreeIdentity, hf, hx]
    have e₂ : m'.natDegreeIdentity = n'.natDegreeIdentity := by simp only [TopFormModel.natDegreeIdentity, hf', hx']
    unfold TopFormModel.SubringGenCondition_3
    rw [← e₁, ← e₂]
    exact hValuationIff
  have hExpBound_8 : ∀ s, m.eNNReal s = m'.eNNReal s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' hring hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold eReal TopFormModel.eReal_4
  simp only [hfin, hExpBound_8]

end TopFormModel

theorem topFormModel_7 (h₁ : MatrixSiegelCondition_22) (h₂ : ArithmeticAbelianHeightsCondition_160)
    (h₃ : MatrixSiegelCondition_29) (h₄ : ArithmeticAbelianHeightsCondition_358)
    (h₅ : ArithmeticAbelianHeightsCondition_248) : MatrixSiegelCondition_144 :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem existsMatrixSiegel (hP : MatrixSiegelCondition_62) (hR : MatrixSiegelCondition_144) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
        ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
          RingHomKerCondition L i τ M F ρ ∧ ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := existsMvPolynomial_14 hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end TopFormModel

theorem topFormModel_10 (h₁ : NumberFieldIsTranscendenceBasis) (h₂ : ArithmeticAbelianHeightsCondition_174) :
    NumberFieldTopFormModelCondition_16 :=
  h₂ h₁

end Arithmetic.AbelianHeights
