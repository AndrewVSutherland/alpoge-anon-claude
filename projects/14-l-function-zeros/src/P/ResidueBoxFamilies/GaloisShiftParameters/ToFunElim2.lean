module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.GaloisShiftParameters.ScIndepConditionCondition2
public import P.ResidueBoxFamilies.GaloisShiftParameters.ScIndepConditionCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.MatrixNeZeroCondition2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

def ScIndepConditionCondition : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS countableAlgebraicNumbers : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ countableAlgebraicNumbers → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc sc' : UltrafilterTendstoAtTopRepData) (h : ℝ) (k₀ : ℤ), IndepCondition countableAlgebraicNumbers B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc' →
      AddBoundThinThinData ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → LogCondition_9 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ EsImpl cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AddMonoidAlgebraCondition η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ EsImpl → (2 : ℝ) ^ EsImpl ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      matrixMatrix_3 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      MvPolynomialMatrixCarrier_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (artinLSeries_16 e₀ EsImpl) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', MeasurableCondition n ((MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1).of_applyInProof h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.AtTopMeasureCondition sc' Q ((MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1).of_applyInProof (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (mvPolynomialInProof_2 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def toFunElim_14 (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem maxLeOfMaxLeLeft : ScIndepConditionCondition := by
  obtain ⟨c₁, hF⟩ := maxSc
  obtain ⟨c₂, hM⟩ := hdropDBound
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B
  refine ⟨max x₁ x₂, fun x hx η hη existsCongr n hn hnx w sc sc' h k₀ hSet hk₀ hSideHM hn' hT' hY' heImpl hByIdentity hSE hSup q _ hq1Impl
    hq2Impl r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hD
    hR st => ?_⟩
  obtain ⟨hlq, hIsSaturatedIdentity, sinInProof_4, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη existsCongr n hn hnx w sc sc' h k₀ hSet hk₀ hSideHM
    hn' hT' hY' heImpl hByIdentity hSE hSup q hq1Impl hq2Impl r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30
    hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, hPowBound_73, hR₁, hε₁, hErrBound, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη existsCongr n hn hnx w sc sc' h k₀
    hSet hk₀ hSideHM hn' hT' hY' heImpl hByIdentity hSE hSup q hq1Impl hq2Impl r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg
    differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hD hR st
  have hzeroImpl : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (MatrixInProof.matrixInProof_42 fun k => g (toFunElim_14 N r n M' hr (Sum.inr b)).1 k -
        ((toFunElim_14 N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, hIsSaturatedIdentity, sinInProof_4, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, hPowBound_73, hR₁, hErrBound, ?_⟩
  exact hcellOfApply (toFunElim_14 N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1) hByIdentity hlq hε₁ hzeroImpl
    (fun b => hcell _ (Nat.le_add_right r _)) s

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
