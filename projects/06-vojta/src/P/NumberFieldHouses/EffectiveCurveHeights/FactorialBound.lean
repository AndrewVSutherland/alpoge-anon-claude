import P.NumberFieldHouses.EffectiveCurveHeights.AddBound
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic3
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial ArithmeticProofFramework
open D (primeWittVector)
open modularFormCard (varLocalHeight)

section
variable {F : Type} [Field F] [NumberField F]

theorem abcStatementLePow (hS : NumberFieldNatDegreeCondition) (hR : NumberFieldPolynomialCondition) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {matrixSubmoduleZMod : (𝓞 F)[X][X]}
    (hG : DepTauCardDepData a N matrixSubmoduleZMod) {Λ : ℝ} (hΛ : Bd matrixSubmoduleZMod Λ) (realInProof_92 : (N : ℝ) ≤ Λ) (hNeInProof : idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod)) ≠ 0)
    {t : F} (ht : (idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod))).eval t = 0) :
    AbcStatement.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + algebraMapIdentity a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans realInProof_92
  have hmapImpl : (idealEqLog matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).map (algebraMap (𝓞 F) F) = idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod)) := by
    rw [derivative_map]
    exact D.normIdentity_4 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative matrixSubmoduleZMod).coeff i = matrixSubmoduleZMod.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : Bd (derivative matrixSubmoduleZMod) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.logBound_140 ((matrixSubmoduleZMod.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.logLeAdd_6 (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold varLocalHeight at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := matrixSubmoduleZMod) (by rw [hG.deg]; omega)]
      simp [varLocalHeight, house, h0]
  obtain ⟨hdegImpl, heightLeFinrank⟩ := hS a N F matrixSubmoduleZMod (derivative matrixSubmoduleZMod) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => hNeInProof (by rw [← hmapImpl, h, Polynomial.map_zero])) hdegImpl heightLeFinrank (by rw [hmapImpl]; exact ht)

end

theorem factorialBound_7 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd1Impl : 1 ≤ d) :
    algebraMapIdentity a N 1 ≤ algebraMapIdentity a N d ∧ 0 ≤ algebraMapIdentity a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ algebraMapIdentity a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ algebraMapIdentity a N d ∧ 120 * (d : ℝ) ≤ algebraMapIdentity a N d ∧ (N : ℝ) ≤ algebraMapIdentity a N d ∧
      (pImpl a N : ℝ) + 1 ≤ algebraMapIdentity a N d ^ 2 ∧ algebraMapIdentity a N d ≤ (primeWittVector (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ algebraMapIdentity a N d := by
  obtain ⟨-, k₂, -, k₄, hCBound_3, -, hJumpEqJumpLift_3, hDerivative_5⟩ := addLeMax_16 ha hN hd1Impl
  have hBc : algebraMapIdentity a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold algebraMapIdentity; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : algebraMapIdentity a N 1 ≤ algebraMapIdentity a N d := by
    unfold algebraMapIdentity; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ algebraMapIdentity a N 1 := by unfold algebraMapIdentity; positivity
  have hMatrixBound_2 : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ algebraMapIdentity a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold algebraMapIdentity
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have hNatDegreeLeN_3 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ algebraMapIdentity a N d := by
    refine le_trans ?_ hB1
    unfold algebraMapIdentity
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have hBd : 120 * (d : ℝ) ≤ algebraMapIdentity a N d := by rw [hBc]; exact_mod_cast hDerivative_5
  have hBN : (N : ℝ) ≤ algebraMapIdentity a N d := by rw [hBc]; exact_mod_cast hJumpEqJumpLift_3
  have hAlgebraMapIdentity_8 : (pImpl a N : ℝ) + 1 ≤ algebraMapIdentity a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have topInProof_63 : algebraMapIdentity a N d ≤ (primeWittVector (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have hMulLeB_3 : 20 * ((max a d : ℕ) : ℝ) ≤ algebraMapIdentity a N d := by rw [hBc]; exact_mod_cast hCBound_3
  exact ⟨hB1, hB0, hMatrixBound_2, hNatDegreeLeN_3, hBd, hBN, hAlgebraMapIdentity_8, topInProof_63, hMulLeB_3⟩

end Arithmetic.IntegralPoints
