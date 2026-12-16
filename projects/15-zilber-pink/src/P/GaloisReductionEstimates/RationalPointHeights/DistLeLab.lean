module
public import P.GaloisReductionEstimates.RationalPointHeights.ExistsSubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem addBound_167 {m : ℕ} [NeZero m] {D : MixedSampleSpace → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : eventProbability (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (hValueNonneg_50 : 0 ≤ τ₀) (isSymmInProof_32 : τ₀ ≤ 1 / 4) (inlInProof_57 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ binEntropyBound (2 * τ₀ + 2 * τ) T := by
  unfold binEntropyBound
  apply Real.sqrt_le_sqrt
  have hF := binEntropyBound_2 hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := eventProbability fun ω => D ω ≠ 0 with ht
  have ht0Impl : 0 ≤ t := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have submoduleDep_17 : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ht0Impl, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ht0Impl, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have differentiableOnEqExp : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem matrixLeDist {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x x' y : X) :
    conePairing x y - conePairing x' y ≤ dist x x' * radius y := by
  have h := ZeroSmulMetricSpaceTheory.matrixLeDist_3 x x' y 0
  rw [ZeroSmulMetricSpaceTheory.matrixEqZero, ZeroSmulMetricSpaceTheory.matrixEqZero] at h
  unfold radius
  linarith

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.distLeLab {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q b)
    (lab_2 : w.AtTopMeasureCondition sc hLogBound_2 a) {Z X : MixedSampleSpace → ZMod q} {U₀ : MixedSampleSpace → ZMod hLogBound_2} (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X)
    {τ₀ : ℝ} (hValueNonneg_50 : 0 ≤ τ₀) (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hAddDistinct : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) ≤ τ₀)
    {maxMatrix depGtSubring wz : w.A.M.F} (hda : dist maxMatrix (lab_2.Y U₀) ≤ sc.e)
    (distLab : dist wz (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) →
      dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm U₀) →
      dist (w.A.reduceFiltration P (lab_2.Y U₀)) (w.coneImpl P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.reduceFiltration P wz) (w.A.reduceFiltration P maxMatrix ⊞₂ w.A.reduceFiltration P depGtSubring) ≤ sc.e)
    (h4 : dist (w.A.reduceFiltration P depGtSubring) (entropyFiltration (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.reduceFiltration P (J.Y X)) (w.A.reduceFiltration P (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z)) ^ 2 ≤
      radius (J.Y X) ^ 2 + radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ^ 2 - 2 * rangeIoi sc.n b a +
        2 * (sc.e * radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) +
          (7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radius (J.Y X) + sc.e)) := by
  obtain ⟨hZu, hUuImpl, hIndepIff_8⟩ := indepIff.1 hZU
  have hZImpl : Loc Z := hZu.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.naturalInProof P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P hP).1
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPY _
  have hτ := sc.valuePos_2
  have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
  obtain ⟨SubmonoidSubmoduleCondition, hEX⟩ := zModLePow (m := (P : ℕ) ^ sc.n) hX
  have hLogEqBy_44 : ZModCondition_2 sc.τ SubmonoidSubmoduleCondition (lieLeNorm X) := hEX.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨supportSup, hSupportSupLeMul, hSupportSup⟩ := existsSubmoduleZMod (m := (P : ℕ) ^ sc.n) hZU
  have hZModConditionEqMono : ZModCondition_2 sc.τ supportSup (lieLeNorm U₀) := hSupportSupLeMul.mono (by
    have hq : (0 : ℝ) < hLogBound_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hLogBound_2)
    rw [div_le_iff₀ hq]
    have := lab_2.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have hfunImpl : IsDeterminedBy (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have hAddGt_2 : IsUniformLocal fun ω => supportSup ω + κ (Z ω) := (ENNRealIsDenseTheory.shift hZModConditionEqMono.1 hSupportSup hfunImpl).1
  have hsh := w.distLeAdd_11 P h7 lab_2.of_applyInProof lab_2.le_one hZImpl κ hZModConditionEqMono.1 hSupportSup hLogEqBy_44.1 hAddGt_2
  have hDloc : Loc fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω :=
    AbsSubLeExpectEqSumDivCardTheory.locGt (AbsSubLeExpectEqSumDivCardTheory.locGt hZModConditionEqMono.1.1 hZImpl fun u z => u + κ z) hLogEqBy_44.1.1 fun u v => u - v
  have hpr : eventProbability (fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : eventProbability (fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω ≠ 0) ≤ eventProbability (fun ω => supportSup ω ≠ submoduleInProof_2 _ (lieLeNorm U₀) ω) +
        eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω ∨ lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) := by
      apply AbsSubLeExpectEqSumDivCardTheory.addBound_5
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [submoduleInProof_2, hκ, lieLeNorm] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω ∨ lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) ≤
        eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) + eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) := by
      apply AbsSubLeExpectEqSumDivCardTheory.addBound_5
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [hZModConditionEqMono.2, hLogEqBy_44.2]
  have logInProof_153 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have hLLeY : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) hPY
    have := sc.hLogLeT
    have hn0Impl : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.hPowBound_2
    have he0 := sc.valuePos
    have hT := sc.tEqLeSelfPowLe
    have h1Impl : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h1Impl (by norm_num)
    have h3Impl : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have hCardEqBy := addBound_167 hDloc hpr hValueNonneg_50 isSymmInProof_32 hτ.le hτ1 logInProof_153
  set cbImpl := w.coneImpl P sc.n b SubmonoidSubmoduleCondition
  set mvPolynomialInProof_57 := w.coneImpl P sc.n a SubmonoidSubmoduleCondition ⊞₂ entropyFiltration (w.A.res P) Z
  have hG : rangeIoi sc.n b a ≤ conePairing cbImpl mvPolynomialInProof_57 :=
    w.matrixBound_39 P h7 (by exact_mod_cast hlo) lab_2.of_applyInProof J.of_applyInProof lab_2.supp J.supp hLogEqBy_44.1 hZImpl
  set u := w.A.reduceFiltration P (J.Y X)
  set v := w.A.reduceFiltration P (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z)
  have hu : dist u cbImpl ≤ sc.e := h1 SubmonoidSubmoduleCondition hLogEqBy_44
  have hvImpl : dist v mvPolynomialInProof_57 ≤ 7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.reduceFiltration P wz) ≤ 3 * sc.e := (w.distBound_9 P _ _).trans (by rw [dist_comm]; exact distLab)
    have d2 : dist (w.A.reduceFiltration P maxMatrix) (w.coneImpl P sc.n a supportSup) ≤ 2 * sc.e := by
      have := (w.distBound_9 P maxMatrix (lab_2.Y U₀)).trans hda
      have := h2 supportSup hZModConditionEqMono
      linarith [dist_triangle (w.A.reduceFiltration P maxMatrix) (w.A.reduceFiltration P (lab_2.Y U₀)) (w.coneImpl P sc.n a supportSup)]
    have d3 : dist (w.A.reduceFiltration P maxMatrix ⊞₂ w.A.reduceFiltration P depGtSubring) (w.coneImpl P sc.n a supportSup ⊞₂ entropyFiltration (w.A.res P) Z) ≤ 3 * sc.e := by
      have := ZeroSmulMetricSpaceTheory.distBound (w.A.reduceFiltration P maxMatrix) (w.A.reduceFiltration P depGtSubring) (w.coneImpl P sc.n a supportSup) (entropyFiltration (w.A.res P) Z)
      linarith
    have mulLePow : dist (w.coneImpl P sc.n a supportSup ⊞₂ entropyFiltration (w.A.res P) Z) mvPolynomialInProof_57 ≤ 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.reduceFiltration P wz) (w.A.reduceFiltration P maxMatrix ⊞₂ w.A.reduceFiltration P depGtSubring),
      dist_triangle v (w.A.reduceFiltration P maxMatrix ⊞₂ w.A.reduceFiltration P depGtSubring) (w.coneImpl P sc.n a supportSup ⊞₂ entropyFiltration (w.A.res P) Z),
      dist_triangle v (w.coneImpl P sc.n a supportSup ⊞₂ entropyFiltration (w.A.res P) Z) mvPolynomialInProof_57]
  have hnuImpl : radius u = radius (J.Y X) := ArithmeticGaussianGeometry.resIdentity_3 P _
  have hValuationLeOne : radius v = radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) := ArithmeticGaussianGeometry.resIdentity_3 P _
  have hAddEqBy_24 : radius cbImpl ≤ radius (J.Y X) + sc.e := by
    have := dist_triangle cbImpl u 0
    unfold radius at hnuImpl ⊢
    rw [dist_comm] at hu
    linarith
  have i1Impl : conePairing cbImpl v - conePairing u v ≤ dist cbImpl u * radius v := matrixLeDist cbImpl u v
  have i2Impl : conePairing mvPolynomialInProof_57 cbImpl - conePairing v cbImpl ≤ dist mvPolynomialInProof_57 v * radius cbImpl := matrixLeDist mvPolynomialInProof_57 v cbImpl
  rw [ZeroSmulMetricSpaceTheory.matrixIdentity mvPolynomialInProof_57 cbImpl, ZeroSmulMetricSpaceTheory.matrixIdentity v cbImpl] at i2Impl
  have p1 : dist cbImpl u * radius v ≤ sc.e * radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) := by
    rw [hValuationLeOne, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold radius; exact dist_nonneg)
  have p2 : dist mvPolynomialInProof_57 v * radius cbImpl ≤ (7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radius (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul hvImpl hAddEqBy_24 (by unfold radius; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := mvPolynomialInProof_57)])
  have hd : dist u v ^ 2 = radius u ^ 2 + radius v ^ 2 - 2 * conePairing u v := by unfold conePairing; ring
  rw [hd, hnuImpl, hValuationLeOne]
  linarith

end ZeroFreeHalfPlane
