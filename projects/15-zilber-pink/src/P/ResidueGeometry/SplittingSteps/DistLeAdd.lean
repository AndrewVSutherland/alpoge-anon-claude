module

public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction
variable {K : Type} [Field K] [Infinite K] {W : GaussianGeometry K} [W.IsDense] {L : SubBoundedLatticeHomData W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}


private theorem dLeMul {ϑ P d B : ℝ} (hP : 0 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd hValuePos_4).trans (by nlinarith)
private theorem powLeAdd_21 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem distLeAdd_8 {π P τ ϑ R m : ℝ} {N : ℕ} {x pointSubmodule z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ mvPolynomialInProof_1018 ξ : L2Filtration L.S} (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hRP : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : IsUniformLocal E) (hi : Indep E Z)
    (hx : ∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ StepCondition (pointSubmodule i) R ∧ dist (pointSubmodule i) (x i) ≤ τ) (n₀ : IsPolarToInvariants x₀)
    (f₀ : IsFixedByStabilizer E x₀) (hz : ∀ i, IsFixedByStabilizer Z (z i) ∧ StepCondition (z i) R ∧ radius (z i) ≤ m) (hχ : StepCondition χ R)
    (fin : L.stepSub_2 χ ≠ ∞) (stepSub_4 : ϑ * (L.stepSub_2 χ).toReal ≤ 1)
    (isOpenMemTarget : ∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ 3) (distLeMul_2 : dist (L.evalIdentity_14 c₀ χ) x₀ ≤ 3)
    (h₀ : L.StepSubSubalgebraEndCondition ν ϑ z mvPolynomialInProof_1018) (r₀ : StepCondition mvPolynomialInProof_1018 R)
    (submoduleMatrixEvalIdentity : ∀ c, IsFixedByStabilizer Z (L.evalIdentity_14 c mvPolynomialInProof_1018)) (h : L.StepSubSubalgebraEndCondition ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ)
    (r : StepCondition ξ (2 * R)) :
    dist (L.evalIdentity_14 c₀ ξ) (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have hLeTransIdentity_21 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.sizeLePow L.hOneIdentity_3
  have isSymmInProof_32 : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (valueNonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left isSymmInProof_32 hP]
  have nz : ∀ i, radius (z i) ≤ P := fun i => (((hz i).2.1.filterLeB W.mass).1).trans hRP
  have hA : ∀ i, radius (pointSubmodule i ⊞₂ z i) ≤ 2 * P := fun i => (spanLeCard _ _).trans <| by
    linarith [(((hx i).2.2.1.filterLeB W.mass).1).trans hRP, nz i]
  have hENNRealIdentity_7 := dLeMul hP₀.le hValuePos_4 ENNReal.toReal_nonneg stepSub_4
  have d₀ := dLeMul hP₀.le hValuePos_4 ENNReal.toReal_nonneg (completionIdentityLeToReal h₀ hLeTransIdentity_21 nz).2
  have d := dLeMul hP₀.le hValuePos_4 ENNReal.toReal_nonneg (completionIdentityLeToReal h hLeTransIdentity_21 hA).2
  have hAddNeZero_3 : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hAddNeZero_3 (add_le_add hENNRealIdentity_7 d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have notBallCountable : ∀ i, dist (pointSubmodule i) (L.evalIdentity_14 (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (pointSubmodule i) (x i) (L.evalIdentity_14 (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.evalIdentity_14 (ν i) χ), isOpenMemTarget i]
  have up := aevalEqZero_3 hν hLeTransIdentity_21 hR (by linarith) (fun i => (hz i).2.2) hχ fin notBallCountable h₀ r₀ isSymmInProof_32 hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, hLow_2, low⟩ := finitePlaceEqFinrank L hν hπ hLeTransIdentity_21 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' isSymmInProof_32 <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul hAddNeZero_3 d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ isSymmInProof_32
  have signIdentity : dist (χ ⊞₂ mvPolynomialInProof_1018) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ mvPolynomialInProof_1018), h.2 _ (toRealDistinct hχ r₀ fin h₀.1).1, h₀.2 ζ hLow_2,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.distBound_40 c₀ ξ (χ ⊞₂ mvPolynomialInProof_1018)).trans_eq (dist_comm _ _)) 2
  have supportIdentity : ∀ {y u : W.M.F}, IsPolarToInvariants y → IsFixedByStabilizer E y → IsFixedByStabilizer Z u → conePairing u y = 0 := fun hy xEqZero primeInProof => by
    rw [matrixIdentity]
    simpa using (distIdentity_2 hi hy (fun p _ => (matrixEqZero_2 p).le) (by simpa using hy) xEqZero
      (submoduleMatrixIsClosed E).1.zero (submoduleMatrixIsClosed Z).1.zero primeInProof).2.1
  have b := distLePow_14 hν hR hχ fin r₀ h₀.1 (mBound_10 h₀ hLeTransIdentity_21 fun i => (hz i).2.2) isOpenMemTarget distLeMul_2
    (fun i => supportIdentity (hx i).1 (hx i).2.1 (submoduleMatrixEvalIdentity _)) (supportIdentity n₀ f₀ (submoduleMatrixEvalIdentity _)) hε'
  have c := distBound (L.evalIdentity_14 c₀ χ) (L.evalIdentity_14 c₀ mvPolynomialInProof_1018) x₀ (L.evalIdentity_14 c₀ mvPolynomialInProof_1018)
  rw [dist_self, add_zero] at c
  have triImpl := dist_triangle4 (L.evalIdentity_14 c₀ ξ) (L.evalIdentity_14 c₀ (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 c₀ χ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018)
    (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (powLeAdd_21 hm (a.trans signIdentity)
    (b.trans (by linarith)))
end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
