module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem VariableChangeCondition.symm {W W' : WeierstrassCurve ℤ_[p]} (h : VariableChangeCondition W W') :
    VariableChangeCondition W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem VariableChangeCondition.variableChangeEq {W W' : WeierstrassCurve ℤ_[p]} (h : VariableChangeCondition W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem VariableChangeCondition.variableChangeCEq {W W' : WeierstrassCurve ℤ_[p]} (h : VariableChangeCondition W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem HasCoefficientOrders.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ hJumpEqJumpLift_2 : ℕ} (h : HasCoefficientOrders W j₁ j₂ j₃ j₄ hJumpEqJumpLift_2)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ hJumpEqJumpLift_2 := by omega) :
    HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem HasCuspAtOrigin.mulIdentity_10 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have hNormLtOne : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have hNormLtOne_2 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, hNormLtOne, hNormLtOne_2]; ring
  · rw [c₄, hb₂, hNormLtOne]; ring

private theorem HasCoefficientOrders.differentiableOnIdentity_2 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : HasCuspAtOrigin W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    HasCoefficientOrders.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem HasCoefficientOrders.powDivisibility_49 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem HasCoefficientOrders.powDivisibility_80 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders.powDivisibility_93 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders.powDvdCubicDisc_3 {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [cubicDisc, h₂, h₄, h₆]; ring

private def hasCuspAtOriginHasCoefficient (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => HasCuspAtOrigin W
  | 2 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => HasCoefficientOrders W 1 1 2 2 3
  | 5 => HasCoefficientOrders W 1 1 2 3 4
  | 6 => HasCoefficientOrders W 1 2 2 3 4
  | 7 => HasCoefficientOrders W 1 2 3 3 5
  | 8 => HasCoefficientOrders W 1 2 3 4 5
  | _ + 9 => HasCoefficientOrders W 1 2 3 4 6

private theorem hasCuspAtOriginHasCoefficient.hasCoefficientOrdersPowDvdPowMap {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, hasCuspAtOriginHasCoefficient W (i + 1) → hasCuspAtOriginHasCoefficient W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨HasCoefficientOrders.differentiableOnIdentity_2 h,
      (pow_dvd_pow _ (by norm_num)).trans (h : HasCoefficientOrders W 1 1 2 2 3).2.2.2.2,
      HasCoefficientOrders.powDivisibility_49 h⟩
  | 4, h => HasCoefficientOrders.mono (j₄ := 3) (hJumpEqJumpLift_2 := 4) h
  | 5, h => HasCoefficientOrders.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => HasCoefficientOrders.mono (j₃ := 3) (j₄ := 3) (hJumpEqJumpLift_2 := 5) h
  | 7, h => HasCoefficientOrders.mono (j₄ := 4) (hJumpEqJumpLift_2 := 5) h
  | 8, h => HasCoefficientOrders.mono (hJumpEqJumpLift_2 := 6) h
  | _ + 9, h => h

private theorem hasCuspAtOriginHasCoefficient.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : hasCuspAtOriginHasCoefficient W j)
    (hij : i ≤ j) : hasCuspAtOriginHasCoefficient W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (hasCuspAtOriginHasCoefficient.hasCoefficientOrdersPowDvdPowMap h) (by omega)

private def existsLogCard : KodairaSymbol → ℕ
  | .typeI _ => 0
  | .typeII => 1
  | .typeIII => 2
  | .typeIV => 3
  | .typeIStar 0 => 4
  | .typeIStar (_ + 1) => 5
  | .typeIVStar => 6
  | .typeIIIStar => 7
  | .typeIIStar => 8

private theorem factorialBound_2 (κ : KodairaSymbol) : existsLogCard κ ≤ 8 := by
  unfold existsLogCard; split <;> omega

private theorem kodairaSymbolIsTateForm {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : KodairaSymbol}, IsTateFormImpl W κ → hasCuspAtOriginHasCoefficient W (existsLogCard κ)
  | .typeI _, _ => trivial
  | .typeII, h => h.1
  | .typeIII, h => ⟨h.1, h.2.1⟩
  | .typeIV, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .typeIStar 0, h => h.1
  | .typeIStar (_ + 1), h => HasCoefficientOrders.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .typeIVStar, h => h.1
  | .typeIIIStar, h => h.1
  | .typeIIStar, h => h.1

private theorem kodairaSymbolIsTateForm_2 (hcusp : PrimeWeierstrassCurveCondition_10) (hTwoCubicEqAdd : PrimeWeierstrassCurveCondition_11)
    (htriple : PrimeWeierstrassCurveCondition_21) {W W' : WeierstrassCurve ℤ_[p]} (hT : VariableChangeCondition W' W) :
    ∀ {κ : KodairaSymbol}, IsTateFormImpl W κ → ¬ hasCuspAtOriginHasCoefficient W' (existsLogCard κ + 1)
  | .typeI n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := HasCuspAtOrigin.mulIdentity_10 (W := W') h'
    rw [← hT.variableChangeEq] at hΔ
    rw [← hT.variableChangeCEq] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .typeII, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .typeIII, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .typeIV, h, h' => by
    obtain ⟨hc, hHahnSeriesIdentity_4, hNormLtOne_3⟩ : hasCuspAtOriginHasCoefficient W' 3 := hasCuspAtOriginHasCoefficient.hasCoefficientOrdersPowDvdPowMap h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 hHahnSeriesIdentity_4 hNormLtOne_3 (HasCoefficientOrders.powDivisibility_80 h'))
  | .typeIStar 0, h, h' => h.2 ((hTwoCubicEqAdd p W' W hT).1 (HasCoefficientOrders.mono h') h.1
      (HasCoefficientOrders.powDvdCubicDisc_3 h'))
  | .typeIStar (_ + 1), h, h' => h.1.2 ((hTwoCubicEqAdd p W' W hT).2 (HasCoefficientOrders.mono h')
      (HasCoefficientOrders.mono h.1.1) (h' : HasCoefficientOrders W' 1 2 2 3 4).2.1)
  | .typeIVStar, h, h' => h.2 ((htriple p W' W hT).1 (HasCoefficientOrders.mono h') h.1
      (HasCoefficientOrders.powDivisibility_93 h'))
  | .typeIIIStar, h, h' => h.2 ((htriple p W' W hT).2.1 (HasCoefficientOrders.mono h') h.1
      (h' : HasCoefficientOrders W' 1 2 3 4 5).2.2.2.1)
  | .typeIIStar, h, h' => h.2 ((htriple p W' W hT).2.2 (HasCoefficientOrders.mono h') h.1
      (h' : HasCoefficientOrders W' 1 2 3 4 6).2.2.2.2)

private theorem HasStarOrders.gIdentity_32 {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : HasStarOrders W m)
    (hnm : n < m) : HasStarOrders W n ∧ ¬ SatisfiesStarCondition W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨HasCoefficientOrders.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold SatisfiesStarCondition
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem nEqM {W W' : WeierstrassCurve ℤ_[p]} (hT : VariableChangeCondition W W') {n m : ℕ}
    (h : IsTateFormImpl W (.typeI n)) (h' : IsTateFormImpl W' (.typeI m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.variableChangeEq] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem mStrictBound_4 (hstar : PrimeWeierstrassCurveCondition_24) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : VariableChangeCondition W W') {n m : ℕ} (h : IsTateFormImpl W (.typeIStar (n + 1)))
    (h' : IsTateFormImpl W' (.typeIStar (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := HasStarOrders.gIdentity_32 h'.1 (n := n + 1) (by omega)
  h''.2 (hstar p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem hcuspHtriple : CorollariesConductorCountCondition_16 := by
  intro hcusp hTwoCubicEqAdd htriple hstar p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => kodairaSymbolIsTateForm_2 hcusp hTwoCubicEqAdd htriple hT' hW
    (hasCuspAtOriginHasCoefficient.mono (j := 9) h (by have := factorialBound_2 κ; omega))⟩
  rcases lt_trichotomy (existsLogCard κ) (existsLogCard κ') with hlt | heq | hlt
  · exact (kodairaSymbolIsTateForm_2 hcusp hTwoCubicEqAdd htriple hT' hW
      (hasCuspAtOriginHasCoefficient.mono (kodairaSymbolIsTateForm hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [existsLogCard] at heq <;> first | rfl | omega | skip
    · rw [nEqM hT hW hW']
    · rw [le_antisymm (not_lt.1 (mStrictBound_4 hstar hT' hW' hW))
        (not_lt.1 (mStrictBound_4 hstar hT hW hW'))]
  · exact (kodairaSymbolIsTateForm_2 hcusp hTwoCubicEqAdd htriple hT hW'
      (hasCuspAtOriginHasCoefficient.mono (kodairaSymbolIsTateForm hW) hlt)).elim

end Corollaries.ConductorCount
