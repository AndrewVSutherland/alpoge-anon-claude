import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem zModLoc_2 : PrimeNeZeroCondition_13 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hUNotMemP, hEvalDistinctEqPull⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : MixedSampleSpace → ZMod (p ^ j) := fun ω => (P ω).1
  set E : MixedSampleSpace → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pairVariables A E = P := rfl
  rw [← hP] at hUNotMemP hEvalDistinctEqPull
  refine sumInProof_3 hr.eqv hY.1 hUNotMemP ?_
  obtain ⟨powMemMem, subInProof_14, hIndepIff_32⟩ := indepIff.1 hUNotMemP
  have iA : Indep A (pairVariables E Z) := indepGt_2 hIndepIff_32 hEvalDistinctEqPull
  have submoduleZMod : IsDeterminedBy E (pairVariables E Z) := ENNRealIsDenseTheory.submoduleInjective _ _
  have hValuationSubringEqRangeStep : IsDeterminedBy Z (pairVariables E Z) := ENNRealIsDenseTheory.submoduleInjective_2 _ _
  set X : MixedSampleSpace → ZMod Q := x ∘ Z with hX
  set arithmeticRoth : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 X (lieLeNorm E) with hAlgebraMapCoeff
  set F : W.M.F := l • entropyFiltration W arithmeticRoth with hF
  have hArithmeticRothIdentity_3 : IsDeterminedBy arithmeticRoth (pairVariables E Z) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp [hAlgebraMapCoeff, hX, mvPolynomialPolynomial_2, lieLeNorm, h.1, h.2]
  have fa : IsFixedByStabilizer (pairVariables E Z) a := hS.fix.mono hValuationSubringEqRangeStep
  have submoduleZMod_2 : IsFixedByStabilizer (pairVariables E Z) F := submoduleMatrix_7 ((submoduleMatrix_3 ((subInProof_14.1.evalEqZero hS.loc).rootSharpMordellConjecture hArithmeticRothIdentity_3)).mono hArithmeticRothIdentity_3) l
  have primeInProof : IsFixedByStabilizer (pairVariables E Z) (a ⊞₂ F) := submoduleMatrixGt fa submoduleZMod_2
  have hYE : Y E = projFixedByStabilizer E (a ⊞₂ F) := by
    rw [hY.2 E subInProof_14 (ENNRealIsDenseTheory.indepInProof_3 hEvalDistinctEqPull (ENNRealIsDenseTheory.submoduleInjective_2 A E)), eqvIndep]
    refine projMonoEq (fun ω ω' h => by simp [lieLeNorm, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ENNRealIsDenseTheory.zModIdentity_13, ENNRealIsDenseTheory.zModIdentity_13] at this
  have proj : ∀ S : MixedSampleSpace → ZMod (p ^ j), IsUniformLocal S → Indep S (pairVariables E Z) →
      projFixedByStabilizer (pairVariables S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS algebraMapIdeal => by
    rw [hYE]
    exact distBoundUIdentityEq algebraMapIdeal submoduleZMod (hr.isCentered S uS) (hr.eqv.aevalEqU uS) primeInProof
  obtain ⟨-, -, -, ⟨differentiableOnEqExp, ht, htJ⟩, hCardEqBy⟩ := hN
  have hJImpl : 16 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
  have hDivPosIdentity : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Impl.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hDivPosIdentity (by linarith) (by norm_num)
  have hPowEqPowLePowOfLeOne_3 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hDivPosIdentity (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hZModIdentity_28, hShiftSubmoduleZMod⟩ := ENNRealIsDenseTheory.shift powMemMem iA submoduleZMod
  set Rx : MixedSampleSpace → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with castAddInProof_7
  obtain ⟨uD, frameFrame⟩ := ENNRealIsDenseTheory.shift (f := fun ω => -Rx ω) powMemMem iA fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp [castAddInProof_7, h.2]
  set D : MixedSampleSpace → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShiftArithmeticRoth_2, hShiftArithmeticRoth⟩ := ENNRealIsDenseTheory.shift (f := fun ω => κ (arithmeticRoth ω)) uD frameFrame fun ω ω' h =>
      congrArg κ (hArithmeticRothIdentity_3 ω ω' h)
  have wrap : eventProbability (fun ω => A ω + E ω ≠ D ω + κ (arithmeticRoth ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm E)) ω = lieLeNorm X ω + lieLeNorm E ω → A ω + E ω = D ω + κ (arithmeticRoth ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lieLeNorm, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, castAddInProof_7, hAlgebraMapCoeff, hX]
      rw [show ((mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (B := fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm E)) ω ≠ lieLeNorm X ω + lieLeNorm E ω)
      fun ω hNeInProof hw => hNeInProof (sub ω hw)).trans ?_
    have iX : Indep X (lieLeNorm E) := ENNRealIsDenseTheory.indepInProof_2
        (ENNRealIsDenseTheory.indepInProof_3 hEvalDistinctEqPull.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pairVariables, lieLeNorm] at h ⊢; rw [h.2]
    refine (submoduleZModLePow hS.valuationIdentity_2 iX (m := m) fun ω => (ENNRealIsDenseTheory.qBound E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJ0Impl.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hDivPosIdentity 5, pow_nonneg hDivPosIdentity 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (arithmeticRoth ω)) ≤ 1 := by
    refine (distLeBinEntropy_2 hr.eqv (valuationIffComap.1 hle) hZModIdentity_28 hShiftArithmeticRoth_2 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := differentiableOnEqExp.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analyticAtInProof : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have boundRange := hr.isCentered D uD
  have c2 : r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (F ⊞₂ a) := by
          rw [boxMidIdentityEq a F]
      _ = (r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ F) ⊞₂ a :=
          (distIdentity_3 hShiftArithmeticRoth (hr.isCentered _ hShiftArithmeticRoth_2) (hr.eqv.aevalEqU hShiftArithmeticRoth_2) submoduleZMod_2 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, addIdentity_10 hr.eqv hle uD
                                  (ENNRealIsDenseTheory.indepInProof_2 frameFrame hArithmeticRothIdentity_3) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (distIdentity_3 frameFrame boundRange (hr.eqv.aevalEqU uD) submoduleZMod_2 fa).2, boxMidIdentityEq F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (distIdentity_3 frameFrame boundRange (hr.eqv.aevalEqU uD) fa submoduleZMod_2).2
  have c3Impl : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(distIdentity_3 iA (hr.isCentered A powMemMem) (hr.eqv.aevalEqU powMemMem) fa submoduleZMod_2).2]
    refine (distBound_17 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, castAddInProof_7]
    have := hlo D uD (ENNRealIsDenseTheory.indepInProof_2 frameFrame hValuationSubringEqRangeStep)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hZModIdentity_28 hShiftSubmoduleZMod, ← proj _ powMemMem iA, projMonoEq (Z' := pairVariables A E) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (distBound_12 _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have hCardEqGcongr := (distBound_17 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at hCardEqGcongr ⊢
  linarith

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]

private theorem sqrtBound_7 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hj : j ≤ n)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : radius (entropyFiltration W E) ≤ t := by
  refine (logBound_37 submoduleInProof_64 submoduleInProof_68 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.existsNeZeroInjective.1)

private theorem distLeOne_4 {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : MixedSampleSpace → ZMod (p ^ j) × ZMod Q} (hU : IsUniformLocal U)
    (hU' : IsUniformLocal U')
    (hpr : eventProbability (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (entropyFiltration W U) (entropyFiltration W U') ≤ 1 := by
  obtain ⟨hNormLeX, h4, htJ⟩ := hN.existsNeZeroInjective
  have hJImpl : 16 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have inlInProof_57 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hJImpl
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have isOpenMemTarget := distLeBinEntropy_2 (x := entropyFiltration W) eqvSubmodule (ENNRealIsDenseTheory.oneSmulGe submoduleInProof_68) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have existsNeZeroInjective : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨inlInProof_57, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card inlInProof_57])
  have binEntropyBound := hN.binEntropyBound
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (entropyFiltration W U) (entropyFiltration W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (isOpenMemTarget.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem zMod_8 {j : ℕ} {Δ Γ : Type} {q : PrimePowerFiltrationRule W j} (hq : IsCenteredEquivariant q) (l : ℝ≥0)
    {A B : MixedSampleSpace → ZMod (p ^ j)}
    {K : MixedSampleSpace → Δ} {V : MixedSampleSpace → Γ} (hAB : IsUniformLocal (pairVariables A B)) (hK : Indep (pairVariables A B) K) (hV : IsDeterminedBy V K)
    {a : W.M.F}
    (ha : IsFixedByStabilizer K a) : (q B ⊞₂ l • entropyFiltration W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • entropyFiltration W V) =
      (q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) V) := by
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 hAB
  obtain ⟨uS, algebraMapIdeal⟩ := ENNRealIsDenseTheory.shift powMemMem hHBIdentity (ENNRealIsDenseTheory.submoduleInjectiveSubmodule B)
  have hK' : Indep (pairVariables (fun ω => A ω + B ω) B) K := hK.mono (by traceDivisibilityY) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule K)
  have locFinrankCondition : Loc V := hK.2.1.rootSharpMordellConjecture hV
  rw [boxMidIdentityEq (q B) (l • entropyFiltration W _), boxMidIdentityEq a (l • entropyFiltration W V),
    indepIndepGtEq algebraMapIdeal hK' ((matrixCondition uS.1).smul l) (submoduleMatrix_7 (submoduleMatrix_3 uS.1) l) (hq.isCentered B hComapEqHB) (hq.eqv.aevalEqU hComapEqHB)
      (submoduleMatrix_7 ((submoduleMatrix_3 locFinrankCondition).mono hV) l) ha, ← boxIdentity,
          ← (entropyFiltration_pair_and_orthogonal_of_indep (hK'.mono (ENNRealIsDenseTheory.submoduleInjective _ _) hV)).1]

theorem locLoc_2 : PrimeNeZeroCondition_46 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hqnImpl hm hH hν
  have hZImpl : Loc Z := hS.loc
  obtain ⟨E, subInProof_14, hBoundedDegreeIdentity_2⟩ := isRatLeSqrt (ZMod (p ^ j)) hZImpl
  obtain ⟨U, spanUniv_9, iU⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) (subInProof_14.1.evalEqZero hZImpl)
  obtain ⟨A, B, rfl⟩ : ∃ A B : MixedSampleSpace → ZMod (p ^ j), U = pairVariables A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 spanUniv_9
  obtain ⟨submoduleInProof_74, hSubmoduleShift⟩ := ENNRealIsDenseTheory.shift powMemMem hHBIdentity (ENNRealIsDenseTheory.submoduleInjectiveSubmodule B)
  obtain ⟨hIndepEqMvPolynomial, hElim_2⟩ := iU.elimInProof hBoundedDegreeIdentity_2
  have hIndepEqMono_19 : Indep (pairVariables A B) Z := iU.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (ENNRealIsDenseTheory.submoduleInjective_2 E Z)
  obtain ⟨inlInr_6, fractionRingMvPolynomial_13⟩ := ENNRealIsDenseTheory.shift (f := A) subInProof_14 hElim_2 (by traceDivisibilityY)
  have hIndepIdentity_105 : Indep (pairVariables A B) (pairVariables Z fun ω => E ω + A ω) :=
    (fractionRingMvPolynomial_13.elimInProof hIndepEqMono_19).2.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (by traceDivisibilityY)
  have hIndepEqMono_13 : Indep (pairVariables A B) (pairVariables Z E) := iU.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (by traceDivisibilityY)
  have hIndepEqMono_17 : Indep (fun ω => E ω + A ω) Z :=
      fractionRingMvPolynomial_13.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hBinEntropy : IsUniformLocal (pairVariables E A) :=
    indepIff.2 ⟨subInProof_14, powMemMem, (iU.mono (ENNRealIsDenseTheory.submoduleInjective A B) (ENNRealIsDenseTheory.submoduleInjective E Z)).symm⟩
  have hLamBound_4 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  set matrixLog := q B ⊞₂ l • entropyFiltration W (fun ω => A ω + B ω)
  have fx : IsFixedByStabilizer (pairVariables A B) matrixLog :=
    submoduleMatrixGt ((hq.eqv.aevalEqU hComapEqHB).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _))
        (submoduleMatrix_7 ((submoduleMatrix_3 submoduleInProof_74.1).mono (by traceDivisibilityY)) l)
  have casesZero : IsPolarToInvariants matrixLog :=
    (polynomialIffMatrixCondition hSubmoduleShift.symm (hq.isCentered B hComapEqHB) (hq.eqv.aevalEqU hComapEqHB) (submoduleMatrix_7 (submoduleMatrix_3 submoduleInProof_74.1) l)).2
        ((matrixCondition submoduleInProof_74.1).smul l)
  have hD : radius matrixLog ≤ 3 * ρ * l * t := by
    have h₁ := hqnImpl B hComapEqHB
    have h₂ := sqrtBound_7 (W := W) hN hj submoduleInProof_74
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right hLamBound_4 (mul_nonneg hl ht)]
  have toSubmoduleInProof_2 : shiftProj W l q A = projFixedByStabilizer A matrixLog := addIdentity_17 hq.eqv l spanUniv_9
  have key : ∀ {E' : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E' → Indep E' Z → Indep (pairVariables A B) (pairVariables Z E') →
      dist (projFixedByStabilizer (pairVariables A E') (matrixLog ⊞₂ (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))))) (shiftProj W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have fVImpl : IsDeterminedBy (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) (pairVariables Z E') := by traceDivisibilityY
    have hy : IsFixedByStabilizer (pairVariables Z E') (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) :=
      submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _))
          (submoduleMatrix_7 ((submoduleMatrix_3 ((hZImpl.evalEqZero u'.1).rootSharpMordellConjecture fVImpl)).mono fVImpl) l)
    have ye : Y E' = projFixedByStabilizer E' (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) := by
      rw [hY.2 E' u' i', eqvIndep, projMonoEq (fun ω ω' e => by simp [lieLeNorm, e])
          (ENNRealIsDenseTheory.zModValInjective E')]
    have := ENNRealIsDenseTheory.distLeMul_17 h' (ENNRealIsDenseTheory.submoduleInjective A B)
        (ENNRealIsDenseTheory.submoduleInjective_2 Z E') fx hy casesZero (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← toSubmoduleInProof_2]; exact hm.isCentered A powMemMem) hD (by rw [← ye]; exact hν E' u')
    rwa [← toSubmoduleInProof_2, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have hValuationIdentity_2 : ∀ ω, |(S ((pairVariables (pairVariables A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := ENNRealIsDenseTheory.qBound_3 (fun ω => A ω + B ω) ω
    have h₂ := ENNRealIsDenseTheory.qBound_3 E ω
    have h₃ := ENNRealIsDenseTheory.qBound_3 (fun ω => E ω + A ω) ω
    have h₄ := ENNRealIsDenseTheory.neZeroSubmoduleLe (fun ω => A ω + B ω) ω
    have h₅ := ENNRealIsDenseTheory.neZeroSubmoduleLe E ω
    have h₆ := ENNRealIsDenseTheory.neZeroSubmoduleLe (fun ω => E ω + A ω) ω
    have e : (S ((pairVariables (pairVariables A B) E) ω) : ℝ) =
        lieLeNorm (fun ω => A ω + B ω) ω + lieLeNorm E ω - lieLeNorm (fun ω => E ω + A ω) ω := by
      simp [S, pairVariables, lieLeNorm]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : submoduleInProof_2 (p ^ j) (S ∘ (pairVariables (pairVariables A B) E)) = B := funext fun ω => by
    simp only [submoduleInProof_2, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨dualNumberModel, mvPolynomialInl⟩, valuationLtOne⟩ := hH (pairVariables (pairVariables A B) E) S hIndepEqMvPolynomial hValuationIdentity_2 (by rw [hrs]; exact hComapEqHB)
  rw [hrs] at valuationLtOne
  have hSubmodule_5 : ∀ {Γ' : Type} {V : MixedSampleSpace → Γ'}, IsDeterminedBy V (pairVariables (pairVariables A B) E) → moveVar g V = V :=
      fun hV => vIdentity dualNumberModel hV
  have gAImpl : moveVar g A = A := hSubmodule_5 (by traceDivisibilityY)
  have gBImpl : moveVar g B = B := hSubmodule_5 (by traceDivisibilityY)
  have inlInProof_2 : moveVar g E = E := hSubmodule_5 (by traceDivisibilityY)
  have hIndepEqMono_21 : Indep (x ∘ Z) (pairVariables (pairVariables A B) E) :=
      hIndepEqMvPolynomial.symm.mono (fun ω ω' e => by simp [e]) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _)
  obtain ⟨u₁, i₁⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := lieLeNorm fun ω => E ω + A ω) hS.valuationIdentity_2 hIndepEqMono_21 (by traceDivisibilityY)
  obtain ⟨u₃, i₃⟩ :=
    ENNRealIsDenseTheory.indepInProof_7 (V := fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω)
        hS.valuationIdentity_2 hIndepEqMono_21 (by traceDivisibilityY)
  have hC : IsDeterminedBy (fun ω => A ω + B ω) (pairVariables (pairVariables A B) E) := by traceDivisibilityY
  have hAddIdentity_136 : IsUniformLocal (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω))) :=
    indepIff.2 ⟨submoduleInProof_74, u₁, (i₁.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) hC).symm⟩
  have hAddIdentity_119 : IsUniformLocal (pairVariables (fun ω => A ω + B ω)
      (mvPolynomialPolynomial_2 (x ∘ Z) fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω)) :=
    indepIff.2 ⟨submoduleInProof_74, u₃, (i₃.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) hC).symm⟩
  have hg₁ : moveVar g (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω))) =
      pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => E ω + A ω)) := by
    show pairVariables (fun ω => moveVar g A ω + moveVar g B ω)
        (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => moveVar g E ω + moveVar g A ω)) = _
    rw [gAImpl, gBImpl, inlInProof_2]
  have signIdentity : (l : ℝ) * dist (entropyFiltration W (moveVar g
      (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
      (entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) fun ω =>
               S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine distLeOne_4 hN hj hS.size.2.2 (hAddIdentity_136.locInProof g) hAddIdentity_119 ?_
    rw [hg₁]
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun ω hNeInProof e => hNeInProof (Prod.ext rfl ?_)).trans mvPolynomialInl
    show moveVar g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [mvPolynomialPolynomial_2, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
      mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [mvPolynomialPolynomial_2, S, pairVariables, lieLeNorm]
    push_cast
    ring
  have iooCarrier : entropyFiltration W (pairVariables (fun ω => A ω + B ω)
      (mvPolynomialPolynomial_2 (x ∘ Z) fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω)) =
      entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω = mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S (pairVariables (pairVariables A B) E ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
          mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S (pairVariables (pairVariables A B) E ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
          mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω' :=
                   congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have subInProof_6 : g • ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω)
      (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • entropyFiltration W (moveVar g (pairVariables (fun ω => A ω + B ω)
          (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) := by
    rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, (hq.eqv.aevalEqU hComapEqHB) g gBImpl, smul_comm, locIdentity g hAddIdentity_136.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W
      (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))) ≤ d + 1 := by
    rw [subInProof_6, ← iooCarrier]
    refine (distBound _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [boxMidIdentityEq (q B), boxMidIdentityEq (q B)]
      exact valuationLtOne
    · rw [RadialMetricAction.distIdentity]
      exact signIdentity
  have k₁ := key inlInr_6 hIndepEqMono_17 hIndepIdentity_105
  have k₂ := key subInProof_14 hBoundedDegreeIdentity_2 hIndepEqMono_13
  rw [zMod_8 hq l spanUniv_9 hIndepIdentity_105 (by traceDivisibilityY) (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _)),
    projMonoEq (Z' := pairVariables A E) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [zMod_8 hq l spanUniv_9 hIndepEqMono_13 (by traceDivisibilityY) (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _))] at k₂
  have towResolveRightMem := submoduleMatrix_11 (pairVariables A E)
    ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) g
        (hSubmodule_5 (by traceDivisibilityY))
  rw [locIdentity_3, hSubmodule_5 (by traceDivisibilityY)] at towResolveRightMem
  have mid := (distBound_12 (pairVariables A E) _ _).trans move
  rw [towResolveRightMem] at mid
  refine sumInProof_3 hY.1 (eqvInProof_6 hq.eqv l) hBinEntropy ?_
  rw [boxMidIdentityEq (Y _), boxMidIdentityEq (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (shiftProj W l q A ⊞₂ Y fun ω => E ω + A ω)
    (projFixedByStabilizer (pairVariables A E) ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W
        (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
    (projFixedByStabilizer (pairVariables A E) ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))))
    (shiftProj W l q A ⊞₂ Y E)]

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_9

theorem zModIdentity_161 {N n : ℕ} [NeZero N] {Δ : Type} {E : MixedSampleSpace → Fin n → ZMod N} {Z : MixedSampleSpace → Δ}
    (hE : IsUniformLocal E)
    (hi : Indep E Z) : ∃ E' : MixedSampleSpace → Fin (n + 1) → ZMod N, IsUniformLocal E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := isRatLeSqrt (ZMod N) (hE.1.evalEqZero hi.2.1)
  have hFE : Indep F E := hFi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule F) (ExportDependsOnTheory.submoduleInjective E Z)
  have hu : IsUniformLocal (pairVariables E F) := indepIff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pairVariables E F) Z := (hFi.elimInProof hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pairVariables E F ω), ExportDependsOnTheory.submoduleIndep hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (ExportDependsOnTheory.submoduleInjectiveSubmodule Z), fun ω a => ?_⟩
  simp [e, pairVariables]

end PrimeNeZeroCondition_9

theorem boxBox (labelInProof_2 : PrimeNeZeroCondition_47) (labelInProof : PrimeNeZeroCondition_43) : PrimeNeZeroCondition_9 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hq2Impl hη hI hu hA hk hlk hvImpl hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.topIdentity i).1]
      exact hI i (by omega)
    · rw [(c.topIdentity i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, IsFixedByStabilizer (submoduleSize I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).supportEqAlgebraMap (v a)).mono hsub).fderivIdentity).2 ω ω' e
  have hcP : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have hcKImpl : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hcP ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
            (by simpa only [map_intCast] using h))
  refine ⟨submoduleMatrix_7 (injectiveAlgebraicClosure hcKImpl label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hEImpl, hi', hHEHi⟩ := PrimeNeZeroCondition_9.zModIdentity_161 hE hi
  have hf : IsDeterminedBy (fun ω (a : Fin (n + 1)) => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) (submoduleSize I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [submoduleInProof_2, lieLeNorm, MvPolynomialReflMoveIntegerCases.X, coordVar, submoduleSize] at h ⊢
    rw [h]
  have hE'' : IsUniformLocal (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) :=
      (ENNRealIsDenseTheory.shift hEImpl hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) (submoduleSize I) :=
      (ENNRealIsDenseTheory.shift hEImpl hi' hf).2
  have s0 : submoduleZMod_26 E' i 0 = E := by
    funext ω a
    simp [submoduleZMod_26, hHEHi]
  have hValueNeZero_29 : submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i 0 =
      fun ω a => E ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω := by
    funext ω a
    simp [submoduleZMod_26, hHEHi]
  have ht : 0 < t := by linarith [hN.existsNeZeroInjective.2.1]
  have one := labelInProof_2 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hEImpl hi' label
  have two := labelInProof_2 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hE'' hi'' label
  rw [s0] at one
  rw [hValueNeZero_29] at two
  have evalBoundInProof := distBound_19 p hcKImpl
    (fun a => univInProof L n (submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => univInProof L n (submoduleZMod_26 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    labelInProof L c i (v a) hN hP hq hq2Impl hI hu hA (hvImpl a) hEImpl hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a =>
        univInProof L n (submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a =>
        univInProof L n (submoduleZMod_26 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk0Impl]
    exact evalBoundInProof.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.existsNeZeroInjective.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end Arithmetic.E.DenseGeometryEstimates

end

end
