module
public import P.ResidueConePoints.CoordinateUpdates.ConeRange
public import P.ResidueConePoints.CoordinateUpdates.IndepLeCone
public import P.ResidueConePoints.CoordinateUpdates.CardLeRange
public import P.ResidueConePoints.CoordinateUpdates.OnePointLeInsert
import P.ResidueConePoints.CoordinateUpdates.ConeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem onePointCard (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (s : Option ℤ) (hs : onePointZMod_18 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hIABound : i ∉ A) (hMvPolynomialLeMax : j ∉ A) (infinitePlaceInProof : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : eventProbability (fun ω => submoduleZMod_31 E i j s ω ≠ infinitePlaceInProof (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, eventProbability (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ matrixInProof_20) :
    let x := coneSubmoduleZMod S n b E i j
    ∀ r, radius (fibZMod p N (onePoint_5 x) r) ^ 2 + 2 * N.card * coneRange p n b i j A t -
        matrixCard_3 matrixInProof_20 T τ (Fintype.card I) N.card ≤
      radius (fibZMod p (insert (onePointZMod_18 p s) N) (Function.update (onePoint_5 x) (onePointZMod_18 p s) (t • entropyFiltration W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, overIndep_2, argInProof_12, h1, h2⟩ :=
    indepLeCone S b N hW hT hn hij hcard hb hMatrixBound_2 hsupp hint hOnePointNotMemN hk hMatrixBound hτ hCardLeG E hE s hs Z hZImpl hΘ A
      hIABound hMvPolynomialLeMax infinitePlaceInProof κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ windowRange p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ windowRange p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(hMatrixBound m μ h0).2.1, (hMatrixBound m μ h0).2.2⟩
  have hex := onePointLeInsert S i j b N hW hij hb hint' hd hOnePointNotMemN hk E'' hU hs hF overIndep_2 A hIABound hMvPolynomialLeMax argInProof_12 t r
  have hnum := cardLeRange hW hT hn (hb i) (hb j) (fun m μ => hMatrixBound_2 i m μ) (hsupp i) hint N hk hMatrixBound t ht
  simp only [ECoeToNNRealTheory.coneIdentity_13] at hex ⊢
  have hφ : 0 ≤ binEntropyBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold binEntropyBound
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * binEntropyBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have hcoordEach_2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
  have h4 : matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hcoordEach_2 hB
  have h5 : matrixInProof_20 ^ 2 * T ^ 4 ≤ matrixInProof_20 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * binEntropyBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have realInProof_64 : 2 * (10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * binEntropyBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * matrixInProof_20 ^ 2 * T ^ 2 ≤
      matrixCard_3 matrixInProof_20 T τ (Fintype.card I) N.card := by
    unfold matrixCard_3
    nlinarith
  unfold coneRange
  linear_combination h1 + hex + h2 + 2 * hnum + realInProof_64

end ZeroFreeHalfPlane.Field
