module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.DvdDvd

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module

private theorem xIdentity_189 {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem dvdDvd_6
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hMulDistinct_2 : MatrixMvPolynomialCondition_34)
    (hconstInProof_3 : IsPrimitiveRootExpCondition) (sumElimInProof_5 : NumberFieldCondition_17) (hTB : CoprimeModLtCondition)
    (hTS : ExpModLtCondition) (hconstInProof_2 : MatrixMvPolynomialCondition_21)
    (hPointSubmoduleBound : MatrixMvPolynomialCondition_22) : MatrixSiegelCondition_124 := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := evalEvalInProof_14 g
  obtain ⟨M₃, hComputable, h₃⟩ := hIn g
  obtain ⟨M₄, hComputable_2, h₄⟩ := hClosureMembership g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have rationalInProof_4 : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, iSupConstZero⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, hIsPrimitiveRoot⟩, k, hk, mulIdentity_8⟩ := hconstInProof_3 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := hTB g M hM k hk
  obtain ⟨φ, hφ⟩ := sumElimInProof_5 L i s
  have hCardEqMulLeMul : φ (expInProof_17 M 1) = expInProof_17 M k := by
    rw [← hIsPrimitiveRoot, hφ]
    exact mulIdentity_8 ζ hIsPrimitiveRoot
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk hCardEqMulLeMul σ hσ τ hτ
  obtain ⟨hrel, -⟩ := hconstInProof_2 g M L i s φ τ τ' σ (expInProof_14 M k) hφ hiff
  have hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ (expInProof_14 M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖expInProof_14 M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, expInProof_14 M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, expInProof_14 M k, hτ', hε, hkerImpl, hMulDistinct_2 g M hM L i τ F ρ hτ hρ,
    hPointSubmoduleBound g M L i s φ τ τ' σ _ hε0 hφ hdefImpl hiff (fun p hp hP => h₄ M hM rationalInProof_4 τ' hτ' p hp hP) F ρ hρ,
    iSupConstZero τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε hkerImpl⟩

theorem dimPositivi (hLF : IntermediateFieldAlgebraicClosure_3) (eReal_10 : IntermediateFieldAlgebraicClosure_4)
    (hMem_2 : IntermediateFieldAlgebraicClosure_5) (hMem : MatrixSiegelCondition_38)
    (eReal_12 : MatrixSiegelCondition_137) (isWeightedHomogeneous_33 : MatrixSiegelCondition_71) (primeCondition_23 : MatrixSiegelCondition_154)
    (wittVector_117 : NumberFieldIsGaloisCondition_34)
    (hFLeM_2 : FiniteDimensionalIsCompositum) (hBC : NumberFieldIsCompositumCondition_5)
    (iSupConstZero_3 : AbelianVarietyFunctionFieldCondition) : IntermediateFieldAlgebraicClosure_7 := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, isIntegralInProof_181⟩ := hA
  obtain ⟨U, t, u, N, hBy⟩ := isIntegralInProof_181
  obtain ⟨M₁, hM₁, h₁⟩ := hMem A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := eReal_12 A.dim
  obtain ⟨M₃, hComputable, h₃⟩ := isWeightedHomogeneous_33 A.dim
  obtain ⟨M₄, hComputable_2, h₄⟩ := primeCondition_23 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have h8Impl : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have rationalInProof_4 : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := hLF _ hM h8Impl A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, schemeInProof_20, -, hi, hy, hζ, hdescInProof, -⟩ :=
    hL K A σ Ω S rfl rfl mvPowerSeriesPderiv ⟨U, t, u, N, hBy⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := eReal_10 _ hM h8Impl K A σ Ω mvPowerSeriesPderiv ⟨U, t, u, N, hBy⟩ L j i y hi hy hdescInProof
  have hdefImpl := hMem_2 _ hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv hBy L j i y hi hy hdescInProof
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω mvPowerSeriesPderiv L i y hy hζ hdefImpl F ρ hρ
  have hLogBound_36 := h₃ _ hM d₃ Ω mvPowerSeriesPderiv L i y hy hζ hdefImpl F ρ hρ
  have hmult := h₄ _ hM rationalInProof_4 Ω mvPowerSeriesPderiv L i y hy hζ hdefImpl F ρ hρ
  obtain ⟨m, hm, m', hm', hcoImpl, hcf, completionEqZero⟩ :=
    wittVector_117 A.dim K L A.functionField _ φ hcomp hLogBound_36 hmult ⟨m₁, hm₁⟩
      (hFLeM_2 A.dim K L A.functionField _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.functionField _ φ hcomp (iSupConstZero_3 K A) m m' hm hm' hcoImpl hcf completionEqZero
  have hu := h₂ _ hM d₂ Ω mvPowerSeriesPderiv L i y hy hζ hdefImpl F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, xIdentity_189 hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem hmDim (hLF : IntermediateFieldAlgebraicClosure_3) (eReal_10 : IntermediateFieldAlgebraicClosure_4)
    (hMem_2 : IntermediateFieldAlgebraicClosure_5) (eReal_12 : MatrixSiegelCondition_137)
    (eReal_34 : NumberFieldIsCompositumCondition) (hBC : NumberFieldIsCompositumCondition_5)
    (iSupConstZero_3 : AbelianVarietyFunctionFieldCondition) : IntermediateFieldAlgebraicClosure_6 := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, isIntegralInProof_181⟩ := hA
  obtain ⟨U, t, u, N, hBy⟩ := isIntegralInProof_181
  obtain ⟨M₂, hM₂, h₂⟩ := eReal_12 A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have h8Impl : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := hLF _ hM h8Impl A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, schemeInProof_20, -, hi, hy, hζ, hdescInProof, -⟩ :=
    hL K A σ Ω S rfl rfl mvPowerSeriesPderiv ⟨U, t, u, N, hBy⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := eReal_10 _ hM h8Impl K A σ Ω mvPowerSeriesPderiv ⟨U, t, u, N, hBy⟩ L j i y hi hy hdescInProof
  have hdefImpl := hMem_2 _ hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv hBy L j i y hi hy hdescInProof
  obtain ⟨n, hcoImpl, hcf, completionEqZero⟩ := eReal_34 A.dim K L A.functionField _ φ hcomp m
  obtain ⟨n', hIdealEqTop_4, hAddIdentity_91, hHaHab⟩ := eReal_34 A.dim K L A.functionField _ φ hcomp m'
  have hn : TopFormModel.Regular n := fun s => by rw [completionEqZero s]; exact hm _
  have hn' : TopFormModel.Regular n' := fun s => by rw [hHaHab s]; exact hm' _
  have hh := hBC A.dim K L A.functionField _ φ hcomp (iSupConstZero_3 K A) m n hm hn hcoImpl hcf completionEqZero
  have hh' := hBC A.dim K L A.functionField _ φ hcomp (iSupConstZero_3 K A) m' n' hm' hn' hIdealEqTop_4 hAddIdentity_91 hHaHab
  have hu := h₂ _ hM d₂ Ω mvPowerSeriesPderiv L i y hy hζ hdefImpl F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact xIdentity_189 hk (by rw [← hh, ← hh', hu])

end Arithmetic.AbelianHeights
