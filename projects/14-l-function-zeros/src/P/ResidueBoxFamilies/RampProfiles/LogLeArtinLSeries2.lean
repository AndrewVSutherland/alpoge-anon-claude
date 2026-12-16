module

public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsScExp
public import P.EntropyEstimates.ScaleWindowEstimates.ZModLePow
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLaurentPolynomial
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem existsPrimeExp_2 (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ArtinLSeries.NeZeroFamZModCellData w sc q a, ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X →
        |radius (ζ.Y X) ^ 2 - rangeIoi sc.n a a| ≤ 1 / sc.T ∧
          |conePairing (ζ.Y X) (entropyFiltration w.A.toGaussianGeometry X) - rangeIoi_2 sc.n a| ≤ 1 / sc.T ∧
          w.IsHomogeneousSubalgebraCondition (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := InvAntiPowLeOfLeOneTheory.zModLeMul_4 hS
  obtain ⟨cBImpl, hordle⟩ := InvAntiPowLeOfLeOneTheory.existsNeZeroLaurentPolynomial hS
  obtain ⟨cN, hMatrixBound_9⟩ := InvAntiPowLeOfLeOneTheory.existsNeZeroLog_17 hS
  obtain ⟨spanBoundSubmodule, hIn⟩ := InvAntiPowLeOfLeOneTheory.existsScExp hS (cBImpl + cN)
  refine ⟨cS + cBImpl + spanBoundSubmodule, ?_⟩
  intro w sc g hR hG q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q _ hq logInProof_150
  have hsetImpl : InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero (cS + cBImpl + spanBoundSubmodule) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hL, hm, hst, hle, hon, hIcoInclusion, hq, logInProof_150⟩
  obtain ⟨hMap_15, hBijectiveKerEqSpanEq, hMonoInProof, hPowEqLeTrans_13, Q₀, _, inrInProof_38, hLtOfLeOfLtLeMaxRight, hLogEqBy_21, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (hsetImpl.mono (by omega))
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have indepFunGt : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → ∃ B₀ : MixedSampleSpace → ZMod Q₀, IsUniformLocal (pairVariables B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := isRatLeSqrt (ZMod Q₀) hX.1
    exact ⟨E, indepIff.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toFamImpl := FamImpl.proj (InvAntiPowLeOfLeOneTheory.famZMod_3 J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ hLogLePow_12 J B X hBX
    have hHBXIdentity : IsUniformLocal (pairVariables B X) := hBX
    obtain ⟨B₀, hB₀⟩ := indepFunGt X (indepIff.1 hHBXIdentity).2.1
    show dist _ ((FamImpl.proj (InvAntiPowLeOfLeOneTheory.famZMod_3 J₀ q)).Y X ⊞₂ _) ≤ _
    rw [FamImpl.projIdentity_3 _ B₀ X hB₀, InvAntiPowLeOfLeOneTheory.famZModIdentity]
    have h1 := hSt w sc g q₀ l L m a q (hsetImpl.mono (by omega)) Q hQ hLogLePow_12 J B X hHBXIdentity
    have h2 := hordle (cBImpl + cN) (by omega) w sc g q₀ l L m a q (hsetImpl.mono (by omega)) hMap_15 hBijectiveKerEqSpanEq hMonoInProof Q hQ hLogLePow_12
      Q₀ inrInProof_38 hLogEqBy_21 J J₀ B B₀ X hHBXIdentity hB₀
    have h3 : dist (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
        (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ 3 / (4 * sc.T) := by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have hT0Impl : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := indepFunGt X hX
    show |radius ((FamImpl.proj (InvAntiPowLeOfLeOneTheory.famZMod_3 J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |conePairing ((FamImpl.proj (InvAntiPowLeOfLeOneTheory.famZMod_3 J₀ q)).Y X) _ - _| ≤ _ ∧
      w.IsHomogeneousSubalgebraCondition ((FamImpl.proj (InvAntiPowLeOfLeOneTheory.famZMod_3 J₀ q)).Y X) _ _ _
    rw [FamImpl.projIdentity_3 _ B₀ X hB₀, InvAntiPowLeOfLeOneTheory.famZModIdentity]
    have hA1 : 1 ≤ (InvAntiPowLeOfLeOneTheory.laurentPolynomial_2 sc (cBImpl + cN) hMap_15 hBijectiveKerEqSpanEq).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have polynomialCondition_12 : (q : ℝ) * (InvAntiPowLeOfLeOneTheory.laurentPolynomial_2 sc (cBImpl + cN) hMap_15 hBijectiveKerEqSpanEq).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hLtOfLeOfLtLeMaxRight
    obtain ⟨hn, hip, y, hy, hd⟩ := hMatrixBound_9 w _ g q₀ l L m a q (hMonoInProof.mono (by omega)) Q₀ polynomialCondition_12 hLogEqBy_21 J₀ B₀ X hB₀
    have hTT : 1 / (InvAntiPowLeOfLeOneTheory.laurentPolynomial_2 sc (cBImpl + cN) hMap_15 hBijectiveKerEqSpanEq).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have liftInProof_38 : (InvAntiPowLeOfLeOneTheory.laurentPolynomial_2 sc (cBImpl + cN) hMap_15 hBijectiveKerEqSpanEq).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, InvAntiPowLeOfLeOneTheory.powEqG (by linarith [sc.maxBound])]
      · rw [max_eq_left h]; exact hPowEqLeTrans_13
    replace hy := hy.mono liftInProof_38 liftInProof_38
    exact ⟨hn.trans hTT, hip.trans hTT, y, hy, hd.trans hTT⟩

theorem logLeArtinLSeries (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ArtinLSeries.NeZeroFamZModCellData w sc q a, ArtinLSeries.ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
  obtain ⟨c, hc⟩ := existsPrimeExp_2 hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hexpImpl a m hm ha ha1Impl hon hIcoInclusion q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hexpImpl a m hm ha ha1Impl hon hIcoInclusion q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end ArtinLSeries.MatrixDimDimData
