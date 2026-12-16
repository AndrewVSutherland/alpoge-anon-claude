module

public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem comapSubmoduleEqAdd {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (A ⊓ B.comap t) = FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank (A.map t) + FiniteMassSubmoduleSystem.rank (A.map t ⊓ B) := by
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (A ⊓ B.comap t)
  have h2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2] at h1
  have h3 : A ⊓ B.comap t ⊓ SubmoduleSystem.Sub.comap t ⊥ = A ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneSetoid t bot_le)]
  rw [h3] at h1
  linarith

theorem stepConstIdentity_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (p : K × K) :
    (OfLeAddMulLipschitzWithTheory.stepConst 𝔟 h).fiber p = L2Filtration.ofLatticeElement (𝔟.fiber p) := by
  apply L2Filtration.ext
  funext a
  simp only [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp, L2Filtration.stepEqBot_2, OfLeAddMulLipschitzWithTheory.stepConst]
  split_ifs <;> simp [SaturatedFamily.constEqS]

theorem matrixBound_79 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    𝔟.matrixLimUnder g z R ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (-g 0 1, g 0 0))) z := by
  have hb := (limUnderLeMatrix hg (OfLeAddMulLipschitzWithTheory.stepConst 𝔟 h) z R hz).2
  rw [stepConstIdentity_2, matrixIdentity] at hb
  have hc : (OfLeAddMulLipschitzWithTheory.stepConst 𝔟 h).matrixLimUnder g z R = 𝔟.matrixLimUnder g z R := by
    unfold SaturatedFiltration.matrixLimUnder
    have hae : (fun a : ℝ => ((OfLeAddMulLipschitzWithTheory.stepConst 𝔟 h).step a).matrixLimUnder g z R - if a < 0 then z.firstMoment else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.matrixLimUnder g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [OfLeAddMulLipschitzWithTheory.stepConst, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.topIdentity_3]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [AntiSumRangeSuccTheory.constEqMatrix hg hz, ValBotLintegralLiminfLeTheory.matrixEqZero_16]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def matrixInProof_688 (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symPowMatrix !![(1 : ℤ), u; 0, 1] e

theorem matrixEqTrunc {K : Type} [Field K] (c : K) (q e : ℕ) :
    matrixInProof_66 !![1, -c; 0, 1] q e = trunc K q e * symPowMatrix !![1, c; 0, 1] e := by
  unfold matrixInProof_66
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← matrixIdentity_16]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, matrixEqOne_3]

theorem matrixEqTrunc_2 {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    intMatrixCast K (matrixInProof_688 u q e) = trunc K q e * symPowMatrix !![1, (u : K); 0, 1] e := by
  unfold matrixInProof_688 intMatrixCast
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, matrixIdentity_35]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matrixIdentity_398 (u : ℤ) (q e : ℕ) : matrixInProof_66 (zMod_9 u) q e = intMatrixCast ℚ (matrixInProof_688 u q e) := by
  rw [matrixEqTrunc_2, zMod_9, matrixEqTrunc]

theorem matrixIdentity_299 (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    matrixInProof_66 (toZeroMatrix (onePoint_9 P (u : ZMod P))) q e = intMatrixCast (AlgebraicClosureZMod P) (matrixInProof_688 u q e) := by
  have hk : submatrixEqMul P (u : ZMod P) = (u : AlgebraicClosureZMod P) := by
    unfold submatrixEqMul
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [matrixEqTrunc_2, ← hk, onePoint_9, toZeroMatrix, OnePoint.elim_some, matrixEqTrunc]

theorem matrixIdentity_399 (P : Nat.Primes) (v : ZMod P) : onePointMatrix (toZeroMatrix (onePoint_9 P v)) = (submatrixEqMul P v, 1) := by
  simp [onePointMatrix, onePoint_9, toZeroMatrix]

theorem matrixBound_43 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixInProof_66 g q e) ≤ 𝔟.supportMemIdeal g q := by
  have hF : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)
  have h1 : (symPowMatrix g e)⁻¹ * symPowMatrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symPowMatrix g e * (symPowMatrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixInProof_66
  rw [← SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e)) e

end ZeroFreeHalfPlane
