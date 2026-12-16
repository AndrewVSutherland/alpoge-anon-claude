module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.NumberFieldTopFormModelCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

theorem arithmeticAbelianHeights_211 (h₁ : MatrixSiegelCondition_115) (h₂ : IsOpenMeasurableSetCondition)
    (h₃ : MatrixSiegelCondition_70) (h₄ : MatrixSiegelCondition_68) (h₅ : ArithmeticAbelianHeightsCondition_189)
    (h₆ : ArithmeticAbelianHeightsCondition_171) : MvPolynomialMatrixCondition_15 :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem dvdDvd_4
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hconstInProof : MatrixSiegelCondition_29)
    (reflInProof_12 : MatrixSiegelCondition_34) (hconstInProof_3 : IsPrimitiveRootExpCondition) (sumElimInProof_5 : NumberFieldCondition_17)
    (hTB : CoprimeModLtCondition) (hTS : ExpModLtCondition) (logSc : NumberFieldMvPolynomialCondition_74)
    (onePointData : MatrixSiegelCondition_115) (hconstInProof_2 : MatrixMvPolynomialCondition_21)
    (hPointSubmoduleBound : MatrixMvPolynomialCondition_22) (hK : MatrixDetCondition_18)
    (pderivInProof_11 : MvPolynomialTopFormModelCondition) (hLe : MvPolynomialMatrixCondition_15) (leOfDvd_2 : MvPolynomialTopFormModelCondition_2) :
    MatrixSiegelCondition_72 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := evalEvalInProof_14 g
  obtain ⟨M₃, hComputable, h₃⟩ := hIn g
  obtain ⟨M₄, hComputable_2, h₄⟩ := hClosureMembership g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have rationalInProof_4 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
    intro h
    have hmem : X (arithmeticAbelianHeights_5 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact reflInProof_12 g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact leOfDvd_2 M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, hcoord, hcoeff, hchart⟩ := pderivInProof_11 g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, finrankLog_3, -, -, iSupConstZero⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, hIsPrimitiveRoot⟩, k, hk, mulIdentity_8⟩ := hconstInProof_3 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := hTB g M hM k hk
  obtain ⟨φ, hφ⟩ := sumElimInProof_5 L i s
  have hCardEqMulLeMul : φ (expInProof_17 M 1) = expInProof_17 M k := by
    rw [← hIsPrimitiveRoot, hφ]
    exact mulIdentity_8 ζ hIsPrimitiveRoot
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk hCardEqMulLeMul σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := hconstInProof_2 g M L i s φ τ τ' σ (expInProof_14 M k) hφ hiff
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
  have hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ (expInProof_14 M k) :=
    hρ.trans hrel
  have htwImpl := hconst' y infinitePlaceInProof κ₁ hInfinitePlaceNonneg hconst
  have hε : ∀ c, ‖expInProof_14 M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk mulIdentity_8 σ hσ τ' (κ₁ * φ infinitePlaceInProof) hτ' hkerImpl htwImpl
  have hfd : mvPolynomialCoeff hM m s τ' σ (expInProof_14 M k) =
      mvPolynomialCoeff hM m₀ s τ' σ (expInProof_14 M k) := by
    funext z
    simp only [mvPolynomialCoeff, ← hcoord, ← hcoeff]
  have hd : ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ (expInProof_14 M k) z =
      (κ₁ * φ infinitePlaceInProof) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ infinitePlaceInProof ≠ 0 :=
    hK g M τ' σ (expInProof_14 M k) (s ∘ y) (κ₁ * φ infinitePlaceInProof) b₀ hb₀ hε (finrankLog_3 τ' hτ') htwImpl
  have hc : (κ₁ * φ infinitePlaceInProof) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := iSupConstZero τ hτ L i y ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ F ρ hρ s τ' σ (expInProof_14 M k) hτ' hε hkerImpl
    have hgeImpl := logSc g M hM L F ρ s τ' σ (expInProof_14 M k) m _ hτ' hε hkerImpl hsep hd
    refine lt_of_lt_of_le ?_ hgeImpl
    have hdetImpl : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hdetImpl).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, expInProof_14 M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hExpIdentity_82 := hPointSubmoduleBound g M L i s φ τ τ' σ (expInProof_14 M k) hε0 hφ hdefImpl hiff
      (fun p hp hP => h₄ M hM rationalInProof_4 τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact hconstInProof g M hg L i τ hτ P hP d
    have hle := hLe g M hM L F ρ s τ' σ (expInProof_14 M k) m _ hτ' hε hkerImpl hhom hExpIdentity_82 hchart hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (onePointData g τ' M hτ').2)

theorem dvdDvd_9 (hR : MatrixSiegelCondition_72) (hH : MatrixSiegelCondition_141) :
    MatrixSiegelCondition_38 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ hdefImpl F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ hdefImpl F ρ hρ m hm⟩

end Arithmetic.AbelianHeights
