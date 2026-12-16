import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import P.ResidueGeometry.ResidueApproximation.NameIsRat
import P.ResidueGeometry.ResidueApproximation.CoeffConditionCondition
import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.ResidueGeometry.DenseGeometryEstimates.OrderPowBound
import P.ResidueGeometry.DenseGeometryEstimates.Split
import P.ResidueGeometry.DenseGeometryEstimates.HGStep
import P.ResidueGeometry.DenseGeometryEstimates.HyZMod
import P.ResidueGeometry.DenseGeometryEstimates.HEInd
import P.ResidueGeometry.DenseGeometryEstimates.LocLoc
import P.ResidueGeometry.DenseGeometryEstimates.ValuationIdentitySize
import P.ResidueGeometry.DenseGeometryEstimates.ImLmEqReLm
import P.ResidueGeometry.DenseGeometryEstimates.InsertNameValuePos
import P.ResidueGeometry.ResidueApproximation.ArithmeticLeRfl
import P.ResidueGeometry.ResidueApproximation.ArithmeticLeRfl2
import P.ResidueGeometry.ResidueApproximation.AccAdm
import P.ResidueGeometry.ResidueApproximation.PowZeroOneMul
import P.ResidueGeometry.ScaleRegimes.LamBound
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundUnfold
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundLtOfLtOfLe
import P.ResidueGeometry.ResidueBoundAssembly.SubmoduleEvalIff
import P.ResidueGeometry.ResidueBoundAssembly.HaveILeRfl
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundRed
import P.ResidueGeometry.ResidueBoundAssembly.LeastSymDistinct

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5 iffSubIffSubring xLeSubring)
open Arithmetic.E.DenseGeometryEstimates (CoeffConditionCondition_2)

namespace ArithmeticCondition_72

theorem depthLeMin {J t : ℝ} {n k : ℕ} (hJImpl : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJImpl]) hk)
      (by norm_num)).trans h

theorem tBound_3 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem numberFieldNonneg {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * arithmeticInProof_22 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * arithmeticInProof_22 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold arithmeticInProof_22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem exceptionalLeLogHeight {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [tBound_3 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end ArithmeticCondition_72

open ArithmeticCondition_72 in
theorem resPrimes (sizes : SubringArithmeticCondition_9) {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (h : d.NumberFieldAlgebraMapCondition 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ → Prop}
    (matrixNeZero : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          LamDenseIsDenseLamData (p := p) (A.res p) n l η,
        DenseGeometryEstimates.CoeffConditionCondition_2 S ∧ ∀ (j : Fin n) E, IsUniformLocal E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.evalEqZero_2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJImpl : t ^ (maxInProof_5 n * 530) ≤ J)
    (hDepPos_3 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        ScaleRegime.resLog d Q n 10 2 (maxInProof_5 n) (maxInProof_5 n * 530) J t := by
  have hb : 1 ≤ maxInProof_5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ maxInProof_5 n - 1 ∧
      maxInProof_2 2000 n + 4 ≤ maxInProof_5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ maxInProof_5 n * 530 := by
    unfold maxInProof_5; omega
  have m₁ : n ≤ maxInProof_2 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ maxInProof_2 2000 n := le_max_right _ _
  have m₃ : 10 ≤ maxInProof_2 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : subringInProof := ⟨maxInProof_2 2000 n, maxInProof_5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : ScaleRegime.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : ScaleRegime.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : ScaleRegime.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffSubIffSubring.1 ((Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by omega)).and
      (Arithmetic.ScaleRegime.lamBound_2.and
    (Arithmetic.ScaleRegime.lamBound 2 1 (xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSubring (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJImpl)
  have differentiableOnEqExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBound_3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ maxInProof_5 n / 2 ≤ l → l ≤ t ^ maxInProof_5 n → subringInProof.SubringLamCondition ⟨J, l⟩ :=
      fun l hl hl' => by
    have hpowImpl : t ^ (maxInProof_5 n - 1) ≤ l :=
      calc t ^ (maxInProof_5 n - 1) = t ^ (maxInProof_5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (maxInProof_5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ maxInProof_5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowImpl, ?_, differentiableOnEqExp⟩
    calc l ^ 530 ≤ (t ^ maxInProof_5 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) hpowImpl) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumIffAeval s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    matrixNeZero p _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' heightLeFinrank => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (maxInProof_5 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DenseGeometryEstimates.NatAbsMinCondition n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L heightLeFinrank
  have hErrBound := numberFieldNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨supportLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erImpl ⟨J, l⟩ 5) (e' := erImpl ⟨J, l⟩ 5) hErrBound hErrBound
  refine ⟨y, supportLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeLogHeight (b := maxInProof_5 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.ScaleRegime.valuationIdentity_5, Arithmetic.ScaleRegime.subringMembership, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnIdentity : DependsOn (fun ω => E ω ≠ submoduleInProof_2 _ L ω) (I : Set MixedAlphabetIndex) := fun ω ω' hω => by
      simp only [submoduleInProof_2, dependsOnIffElimInr.2 hI hω, dependsOnIffElimInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (submoduleSizeUnivEq hDependsOnIdentity).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.ScaleRegime.erImpl, e_t]; linarith)

end Arithmetic.E.WidthExponentTheory

end

end

namespace Arithmetic.E.WidthExponentTheory

open Arithmetic.E.DenseGeometryEstimates

theorem dependsOnHbaseOrder : SubringArithmeticCondition_9 := by
  have nameInProof_2 : PrimeNeZeroCondition_6 := spanIdentityNotMemErase
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have ihxInProof : SubringSubmoduleCondition := hbaseOrder
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have preInProof_5 : PrimeNeZeroCondition_8 := preHx hxShiftZMod
  have meanInProof_5 : PrimeNeZeroCondition_9 := boxBox
      (hunifAckMembership nameInProof_2 hcInjective hGStep) topIdentity_10
  have stepsInProof : SubringArithmeticCondition_5 := arithmeticLeRfl neZeroSupportMonomial ihxInProof rpowNonneg_2 meanInProof_5
  have hRootInProof_6 : SubringArithmeticCondition_6 := arithmeticLeRfl_2 ihxInProof rpowNonneg_2 namesSubmoduleSize stepsInProof
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 ihxInProof rpowNonneg_2 uXYInProof (locHat uXYInProof)
  have leOfDvd_2 : SubringArithmeticCondition := powZeroOneMul ihxInProof rpowNonneg_2 hRootInProof_6
      (insertNameValuePos nameInProof_2) zModLoc nameInProof
    zModLoc_3 zModLoc_2 submoduleZMod_54
  have schemeCondition_5 : PrimeNeZeroCondition_10 :=
    succPre toNNRealToNNRealCoe preInProof_5 (casesZero_2 hxShiftZMod preInProof_5) hEInd
  have hSubmoduleLamIdentity : SubringArithmeticCondition_3 := lamBound_25 ihxInProof rpowNonneg_2
      (accAdm ihxInProof rpowNonneg_2 uXYInProof submoduleLam) nameInProof
    hyZMod hyZMod_2 hGStep_2 schemeCondition_5 zModAbel
        (valuationIdentitySize uXYInProof) zModLoc zModLoc_2 locLoc_2
  have argumentInProof_2 : SubringArithmeticCondition_2 := admRound ihxInProof rpowNonneg_2 tEqSupport
  exact @sizesLeast ihxInProof leOfDvd_2 hSubmoduleLamIdentity argumentInProof_2 distInProof_4 logBoundUnfold algebraicClosureZMod_3 evalIdentity_9 submoduleHj
      logBoundLtOfLtOfLe arithmeticLeRfl_5
    arithmeticLeRfl_4 haveILeRfl htposFactorialBound unfoldCons submoduleEvalIff logBoundRed logBoundPlaceForm
        fibreWide numSucc
    leastSymDistinct

end Arithmetic.E.WidthExponentTheory
