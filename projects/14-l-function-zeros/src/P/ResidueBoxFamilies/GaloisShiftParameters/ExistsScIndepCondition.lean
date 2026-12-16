module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.GaloisShiftParameters.ToFunElim2
public import P.ResidueBoxFamilies.GaloisShiftParameters.MatrixNeZeroCondition
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem artinLSeriesEq_8 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.AtTopMeasureCondition sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem matrixIdentity_917 (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f (k + k₀) - k') h η =
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (MatrixInProof.matrixInProof_42 fun k => f (k + k₀) - k') = MatrixInProof.shift (MatrixInProof.matrixInProof_42 fun k => f k - k') (-k₀) := by
    funext j k
    simp [MatrixInProof.shift, MatrixInProof.matrixInProof_42, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, MatrixInProof.ofApplyEqShift _ hh hη]

theorem existsScIndepCondition : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS countableAlgebraicNumbers : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ countableAlgebraicNumbers → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc sc' : UltrafilterTendstoAtTopRepData) (h : ℝ) (k₀ : ℤ), IndepCondition countableAlgebraicNumbers B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc' →
      AddBoundThinThinData ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → LogCondition_9 w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), MeasurableCondition n p → ∀ J : w.AtTopMeasureCondition sc q p,
        ∃ J' : w.AtTopMeasureCondition sc' q p, J'.Y = J.Y) →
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
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.AtTopMeasureCondition sc q (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.GenusTailGtCondition J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := HcellSqrtTheory.maxLeOfMaxLeLeft
  refine ⟨c₀, fun A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B
  refine ⟨x₀, fun x hx η hη existsCongr n hn hnx w sc sc' h k₀ hSet hk₀ hSideHM hn' hT' hY' heImpl hByIdentity hSE hSup hJImpl q _ hq1Impl hq2Impl
    r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, hIsSaturatedIdentity, hsup, D₁, R₁, o₁, ε₁, hPowBound_73, hR₁, hErrBound, ⟨s⟩⟩ :=
    hx₀ x hx η hη existsCongr n hn hnx w sc sc' h k₀ hSet hk₀ hSideHM hn' hT' hY' heImpl hByIdentity hSE hSup q hq1Impl hq2Impl
      r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _) hSet.hPowLeH
  have hT := fun α : Fin N × Fin n × Fin M' => hJImpl q _ (hIsSaturatedIdentity α) (J α)
  choose J' hJ' using hT
  let labOfApply : ∀ α : Fin N × Fin n × Fin M',
      w.AtTopMeasureCondition sc' q ((MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1).of_applyInProof (h * Real.exp (-(k₀ * η))) η) :=
    fun α => matrixIdentity_917 (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have hHJIdentity_2 : ∀ α, (labOfApply α).Y = (J α).Y := fun α => (artinLSeriesEq_8 _ _).trans (hJ' α)
  have key := HcellSqrtTheory.hcellDist s hByIdentity hlq hsup hPowBound_73 hR₁ labOfApply X hX
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 J X = w.spanUniv_2 labOfApply X := by
    unfold PairMemDomUpperData.spanUniv_2
    congr 1
    funext α
    rw [hHJIdentity_2 α]
  rw [hArtinLSeriesIdentity_3]
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ key le_rfl le_rfl hErrBound

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
