module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ExistsMatrixSiegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma eRealIdentity_11 (hF : NumberFieldTopFormModelCondition_10) (m m' : TopFormModel L K g)
    (hValuationIff : m.SubringGenCondition_3 m') : m.eReal_2 = m'.eReal_2 := by
  funext w
  unfold TopFormModel.eReal_2 TopFormModel.inLogLatticeAlgebraMap
  simp only [hF g L K m m' hValuationIff]

private lemma eRealIdentity_3 (hF : NumberFieldTopFormModelCondition_10) (m m' : TopFormModel L K g)
    (hValuationIff : m.SubringGenCondition_3 m') (hExpBound_8 : ∀ s, m.eNNReal s = m'.eNNReal s) :
    m.eReal = m'.eReal := by
  unfold eReal TopFormModel.eReal_4
  simp only [eRealIdentity_11 hF m m' hValuationIff, hExpBound_8]

omit [NumberField L] in
private lemma smulRegular (hS : TopFormModelSmulCondition) (m : TopFormModel L K g) (c : L) (hc : c ≠ 0)
    (hm : m.Regular) : (m.smul c hc).Regular := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have hscImpl : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using hscImpl
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end TopFormModel

theorem topFormModel_4 : ArithmeticAbelianHeightsCondition_352 := by
  intro isWeightedHomogeneous_33 logHeightInProof_16 evenIffTwoDvd_2 hVarArithmeticIdentity hclosedInProof_5 hmInProof_2 kInProof_4 hmInProof_3 g
  obtain ⟨M₁, hM₁, hA⟩ := isWeightedHomogeneous_33 g
  obtain ⟨M₂, hM₂, hB⟩ := logHeightInProof_16 g
  obtain ⟨M₃, hComputable, hC⟩ := evenIffTwoDvd_2 g
  obtain ⟨M₄, hComputable_2, hD⟩ := hclosedInProof_5 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have rationalInProof_4 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, charZeroSubEqZero⟩ := hA M hM d₁ τ hτ L i y hy hζ hdefImpl F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ hdefImpl F ρ hρ m' hm'
  have hNeInProof := hC M hM d₃ τ hτ L i y hy hζ hdefImpl F ρ hρ m' hm'
  have hvalImpl : ∀ w, m'.eReal_2 w ≠ ⊤ ∧ m'.eReal_2 w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), hNeInProof w⟩
  have hp : (m'.smul a ha).Regular := TopFormModel.smulRegular hmInProof_3 m' a ha hm'
  have hValuationIff : m.SubringGenCondition_3 (m'.smul a ha) := by
    change m.natDegreeIdentity = (m'.smul a ha).natDegreeIdentity
    rw [hmInProof_2, charZeroSubEqZero]
  have hExpBound_8 : ∀ s, m.eNNReal s = (m'.smul a ha).eNNReal s :=
    hD M hM rationalInProof_4 τ hτ L i y hy hζ hdefImpl F ρ hρ m (m'.smul a ha) hp hValuationIff
  rw [TopFormModel.eRealIdentity_3 kInProof_4 m (m'.smul a ha) hValuationIff hExpBound_8,
    TopFormModel.smulEqEReal hVarArithmeticIdentity m' a ha hfin hvalImpl hm']

end Arithmetic.AbelianHeights
