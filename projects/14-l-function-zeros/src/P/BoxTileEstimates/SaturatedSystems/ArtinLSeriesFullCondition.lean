module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.BoxTileEstimates.SaturatedSystems.HEAddGt
import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
import P.BoxTileEstimates.SaturatedSystems.TransitionMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def ArtinLSeriesFullCondition : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : FamImpl w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : FamImpl w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le zMod_2 ξ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ FamilyOperations.RationalPointInProof ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ FamilyOperations.RationalPointInProof y (sc.G ^ 5) (sc.G ^ 31) o ∧
      ArithmeticSearchHeightsCondition sc τ' ξ (coreInProof sc.n ϖ m k g f) ε ∧
      ArithmeticSearchHeightsCondition sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-(A : ℝ))

theorem existsLogExp_9 (polynomialPadicAlgCl_2 : ArtinLSeriesFullCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A : ℝ))) (coreInProof sc.n ϖ m k g f P) (coreInProof_21 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, polynomialPadicAlgCl_2⟩ := polynomialPadicAlgCl_2
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := polynomialPadicAlgCl_2 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR hWEqPolynomial hG hByIdentity hPowEqPowLePowRight he Θ r m k hm hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hβ hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, hZImpl, hZT, hLogIdentity_198, hΛ, hτ, tendstoAtTop_25, hq1Impl, hSubalgebraIdentity_13, hQ, logInProof_156, hθ, cardInProof_127, hle, ho,
    rationalPoint_11, hyR, hξ, hy, hSubMemPow, hε2⟩ := hc w sc g hR hWEqPolynomial hG hByIdentity hPowEqPowLePowRight he Θ r m k hm hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hβ hη ϖ i₀
      hi₀ hLeTransIdentity_34 hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have eqvInProof_54 := fun P => eqvCore (w := w) sc.n ϖ m k g hf P
  have isAlgebraicInProof_148 := fun P => zModGtCone (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := ContainsSpecialLinearImpl.addGtSpan_2 (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) hByIdentity he hΛ hZImpl hZT
    hLogIdentity_198 hτ tendstoAtTop_25 cardInProof_127 (fun _ => hq1Impl) (fun _ => hSubalgebraIdentity_13) (fun _ => hQ) (fun _ => logInProof_156) _ hθ hle ho rationalPoint_11 hyR eqvInProof_54 isAlgebraicInProof_148 hξ hy
  have hToRealEqENNReal : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans hSubMemPow)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨errInProof_14, hSumMemRange⟩ => ⟨errInProof_14, fun hP => hSumMemRange ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine hEAddGt r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [coreInProof, coreInProof_21, dif_neg h7, dist_self]
    exact hToRealEqENNReal.le

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
