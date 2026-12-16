module

public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def UltrafilterTendstoTendstoCharZero (c : ℕ) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  ParWidthFactorialBoundTestData c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ MeasurableCondition m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.LamCondition a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem UltrafilterTendstoTendstoCharZero.mono {c c' : ℕ} (h : c' ≤ c) {s : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q) : UltrafilterTendstoTendstoCharZero c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, hq, differentiableOnEqExp⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.tEqLeSelfPowLe]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨ParWidthFactorialBoundTestData.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, h6Impl, h7, h8Impl, h9Impl, le_trans ?_ hq, differentiableOnEqExp⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def laurentPolynomial_2 (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (by linarith [sc.tEqLeSelfPowLe])
  tEqLeSelfPowLe := by linarith [sc.tEqLeSelfPowLe]
  maxBound := le_max_left _ _
  valuePos := by have := sc.tEqLeSelfPowLe; positivity
  addLeLog := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.tEqLeSelfPowLe]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := by
    have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
    refine sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  hPowBound := by
    have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
    have hG1Impl : 1 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe]
    have he0 := sc.valuePos
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hG1Impl (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.hPowBound
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem xLePow_34 {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem powEqG {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def depMvPolynomial_3 (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def famZMod_3 {s : UltrafilterTendstoAtTopRepData} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.AtTopMeasureCondition s Q₀ a) (q : ℕ) [NeZero q] :
    FamImpl w (ZMod Q₀ × ZMod q) :=
  FamImpl.famInProof_4
    (FamImpl.comapSubmodule J₀.toNeZeroSubmoduleZModDigitsData.toFamImpl (depMvPolynomial_3 Q₀ q) fun Z hZImpl =>
      (show IsUniformLocal (pairVariables (fun o => (Z o).1) fun o => (Z o).2) from hZImpl).addGt (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.computableGt)
    (FamImpl.comapSubmodule (FamImpl.filterLocal 1) Prod.fst fun Z hZImpl =>
      (show IsUniformLocal (pairVariables (fun o => (Z o).1) fun o => (Z o).2) from hZImpl).computableGt)

theorem famZModIdentity {s : UltrafilterTendstoAtTopRepData} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.AtTopMeasureCondition s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : MixedSampleSpace → ZMod Q₀) (X : MixedSampleSpace → ZMod q) :
    (famZMod_3 J₀ q).Y (pairVariables B₀ X) = J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀ := by
  simp only [famZMod_3, FamImpl.famInProof_4, FamImpl.comapSubmodule, FamImpl.filterLocal, one_smul]
  rfl

end ArtinLSeries.InvAntiPowLeOfLeOneTheory
