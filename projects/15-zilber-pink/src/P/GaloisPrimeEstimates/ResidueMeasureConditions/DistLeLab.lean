module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard
public import P.GaloisReductionEstimates.RationalPointHeights.DistLeLab

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

theorem distLeLab {β : L ≃ₐ[ℚ] L} {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q b) (lab_2 : w.AtTopMeasureCondition sc β hLogBound_2 a) {Z X : MixedSampleSpace → expIdentity w.D q} {U₀ : MixedSampleSpace → expIdentity w.D hLogBound_2}
    (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X) {τ₀ : ℝ} (hValueNonneg_50 : 0 ≤ τ₀) (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hAddDistinct : eventProbability (fun ω => w.submoduleInProof_5 β X ω ≠ w.submoduleInProof_5 β Z ω + w.submoduleInProof_5 β U₀ ω) ≤ τ₀)
    {maxMatrix depGtSubring wz : w.W.M.F} (hda : dist maxMatrix (lab_2.Y U₀) ≤ sc.e)
    (distLab : dist wz (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β U₀) →
      dist (w.polynomialIdentity P (lab_2.Y U₀)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e)
    (h3 : dist (w.polynomialIdentity P wz) (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring) ≤ sc.e)
    (h4 : dist (w.polynomialIdentity P depGtSubring) (entropyFiltration (w.A.res P) Z) ≤ sc.e) :
    dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z)) ^ 2 ≤
      radius (J.Y X) ^ 2 + radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) ^ 2 - 2 * rangeIoi sc.n b a +
        2 * (sc.e * radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) +
          (7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radius (J.Y X) + sc.e)) := by
  obtain ⟨hZu, hUuImpl, hIndepIff_8⟩ := indepIff.1 hZU
  have hZImpl : Loc Z := hZu.1
  have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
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
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hrd : ∀ a, w.fractionRingAlgebraMap P sc.n a = w.primesZMod P hSp sc.n a := fun a => w.spanIdentity_12 hSp sc.n a
  obtain ⟨SubmonoidSubmoduleCondition, hEX⟩ := w.zModLePow hSp (n := sc.n) (β := β) hX
  have hLogEqBy_44 : w.DigitsCondition P sc.n sc.τ SubmonoidSubmoduleCondition (w.submoduleInProof_5 β X) := hEX.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.primesZMod P hSp sc.n (w.linearIndependentMemSubmodule β j)) := by
    obtain ⟨j, hj⟩ := w.existsIsUnit hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.hPowBound_2
    have he0 := sc.valuePos
    have hT := sc.tEqLeSelfPowLe
    have h1Impl : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h1Impl (by norm_num)
    have h3Impl : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have hLogLeU : (0 : ℝ) < hLogBound_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hLogBound_2)
  have hPowEqBy_233 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * hLogBound_2 := by
    have := lab_2.hat
    nlinarith
  have hmqImpl : (P : ℕ) ^ sc.n ≤ hLogBound_2 := by
    have hAddBound_30 : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ hLogBound_2 := by nlinarith
    exact_mod_cast this
  obtain ⟨supportSup, hSupportSup_3, hSupportSup, hSupportSup_2⟩ :=
    ZeroFreeHalfPlane.Field.zModBound_18 (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp sc.n) hρ hUuImpl hZImpl hIndepIff_8.symm hmqImpl
  have hZModConditionEqMono : w.DigitsCondition P sc.n sc.τ supportSup (w.submoduleInProof_5 β U₀) := by
    refine ⟨hSupportSup_3, ?_⟩
    simp only [hrd]
    refine hSupportSup_2.trans ?_
    rw [div_le_iff₀ hLogLeU]
    exact hPowEqBy_233
  set κ : expIdentity w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule β) c) with hκ
  have hfunImpl : IsDeterminedBy (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have hAddGt_2 : IsUniformLocal fun ω => supportSup ω + κ (Z ω) := (ENNRealIsDenseTheory.shift hZModConditionEqMono.1 hSupportSup hfunImpl).1
  have hsh := w.derivationInProof.distLeAdd_11 P h7 lab_2.of_applyInProof lab_2.le_one hZImpl κ hZModConditionEqMono.1 hSupportSup hLogEqBy_44.1 hAddGt_2
  have hDloc : Loc fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω :=
    AbsSubLeExpectEqSumDivCardTheory.locGt (AbsSubLeExpectEqSumDivCardTheory.locGt hZModConditionEqMono.1.1 hZImpl fun u z => u + κ z) hLogEqBy_44.1.1 fun u v => u - v
  have hpr : eventProbability (fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : eventProbability (fun ω => supportSup ω + κ (Z ω) - SubmonoidSubmoduleCondition ω ≠ 0) ≤ eventProbability (fun ω => supportSup ω ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β U₀ ω)) +
        eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β X ω) ∨ w.submoduleInProof_5 β X ω ≠ w.submoduleInProof_5 β Z ω + w.submoduleInProof_5 β U₀ ω) := by
      apply AbsSubLeExpectEqSumDivCardTheory.addBound_5
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, PairMemDomUpperData.submoduleInProof_5]
      abel
    have hC : eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β X ω) ∨ w.submoduleInProof_5 β X ω ≠ w.submoduleInProof_5 β Z ω + w.submoduleInProof_5 β U₀ ω) ≤
        eventProbability (fun ω => SubmonoidSubmoduleCondition ω ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β X ω)) + eventProbability (fun ω => w.submoduleInProof_5 β X ω ≠ w.submoduleInProof_5 β Z ω + w.submoduleInProof_5 β U₀ ω) := by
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
  have hCardEqBy := addBound_167 hDloc hpr hValueNonneg_50 isSymmInProof_32 hτ.le hτ1 logInProof_153
  set cbImpl : (w.A.res P).M.F := w.derivationInProof.coneImpl P sc.n b SubmonoidSubmoduleCondition
  set mvPolynomialInProof_57 : (w.A.res P).M.F := w.derivationInProof.coneImpl P sc.n a SubmonoidSubmoduleCondition ⊞₂ entropyFiltration (w.A.res P) Z
  set cUImpl : (w.A.res P).M.F := w.derivationInProof.coneImpl P sc.n a supportSup
  have hG : rangeIoi sc.n b a ≤ conePairing cbImpl mvPolynomialInProof_57 :=
    w.derivationInProof.matrixBound_39 P h7 (by exact_mod_cast hlo) lab_2.of_applyInProof J.of_applyInProof lab_2.supp J.supp hLogEqBy_44.1 hZImpl
  set u := w.polynomialIdentity P (J.Y X)
  set v := w.polynomialIdentity P (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z)
  have hu : dist u cbImpl ≤ sc.e := h1 SubmonoidSubmoduleCondition hLogEqBy_44
  have hvImpl : dist v mvPolynomialInProof_57 ≤ 7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.polynomialIdentity P wz) ≤ 3 * sc.e := (w.distBound_52 P _ _).trans (by rw [dist_comm]; exact distLab)
    have d2 : dist (w.polynomialIdentity P maxMatrix) (cUImpl) ≤ 2 * sc.e := by
      have := (w.distBound_52 P maxMatrix (lab_2.Y U₀)).trans hda
      have := h2 supportSup hZModConditionEqMono
      linarith [dist_triangle (w.polynomialIdentity P maxMatrix) (w.polynomialIdentity P (lab_2.Y U₀)) (cUImpl)]
    have d3 : dist (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring) (cUImpl ⊞₂ entropyFiltration (w.A.res P) Z) ≤ 3 * sc.e := by
      have := ZeroSmulMetricSpaceTheory.distBound (w.polynomialIdentity P maxMatrix) (w.polynomialIdentity P depGtSubring) (cUImpl) (entropyFiltration (w.A.res P) Z)
      linarith
    have mulLePow : dist (cUImpl ⊞₂ entropyFiltration (w.A.res P) Z) mvPolynomialInProof_57 ≤ 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T :=
      hsh.trans (by linarith [hCardEqBy])
    have t1 := dist_triangle v (w.polynomialIdentity P wz) (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring)
    have t2 := dist_triangle v (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring) (cUImpl ⊞₂ entropyFiltration (w.A.res P) Z)
    have t3Impl : dist v mvPolynomialInProof_57 ≤ dist v (cUImpl ⊞₂ entropyFiltration (w.A.res P) Z) +
        dist (cUImpl ⊞₂ entropyFiltration (w.A.res P) Z) mvPolynomialInProof_57 := dist_triangle _ _ _
    linarith
  have hnuImpl : radius u = radius (J.Y X) := (w.polynomialIdentityIdentity_4 hSp _).2
  have hValuationLeOne : radius v = radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) := (w.polynomialIdentityIdentity_4 hSp _).2
  have hAddEqBy_24 : radius cbImpl ≤ radius (J.Y X) + sc.e := by
    have := dist_triangle cbImpl u 0
    unfold radius at hnuImpl ⊢
    rw [dist_comm] at hu
    linarith
  have i1Impl : conePairing cbImpl v - conePairing u v ≤ dist cbImpl u * radius v := matrixLeDist cbImpl u v
  have i2Impl : conePairing mvPolynomialInProof_57 cbImpl - conePairing v cbImpl ≤ dist mvPolynomialInProof_57 v * radius cbImpl := matrixLeDist mvPolynomialInProof_57 v cbImpl
  rw [ZeroSmulMetricSpaceTheory.matrixIdentity mvPolynomialInProof_57 cbImpl, ZeroSmulMetricSpaceTheory.matrixIdentity v cbImpl] at i2Impl
  have p1 : dist cbImpl u * radius v ≤ sc.e * radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) := by
    rw [hValuationLeOne, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold radius; exact dist_nonneg)
  have p2 : dist mvPolynomialInProof_57 v * radius cbImpl ≤ (7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radius (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul hvImpl hAddEqBy_24 (by unfold radius; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := mvPolynomialInProof_57)])
  have hd : dist u v ^ 2 = radius u ^ 2 + radius v ^ 2 - 2 * conePairing u v := by unfold conePairing; ring
  rw [hd, hnuImpl, hValuationLeOne]
  linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
