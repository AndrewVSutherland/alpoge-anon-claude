module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.RationalPointApproximation.RationalPointSteps.ToExtExt
public import P.ResidueConePoints.TransvectionCones.ExistsSubmoduleZMod
public import P.ResidueConePoints.GaloisConjugateShifts.Submodule
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.HXConj
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.HggCurry
public import P.RationalPointApproximation.RationalPointSteps.ExistsPrimesIsUnit
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityGtSubmodule
public import P.ResidueConePoints.GaloisConjugateShifts.ToFunInvFun
public import P.ResidueConePoints.GaloisConjugateShifts.SmulApplySmulEqMul
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.ResidueConePoints.GaloisConjugateShifts.TopLeMul
public import P.ResidueConePoints.GaloisConjugateShifts.MonoDistTriangle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem existsNeZeroMatrix (w₀ : PairMemDomUpperData L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : PairMemDomUpperData L, w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData →
    ∀ {ω : TotalDegreeRegularCondition} {S G : ℝ}, w.UltrafilterFilterAtTopUniformOnData ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, AddMonoidAlgebraCondition ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → ContainsSpecialLinearImpl ω S n q₁ →
    w.MatrixPosCardBitsData ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.MatrixPosCardBitsData ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    MeasurableConditionCardCondition ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinLSeries_7 (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    CondSuccCondition w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i) (fun P _ => w.fractionRingAlgebraMap P n (τ • ϖ)) R B e δ →
    SubmoduleExpIdentityCondition w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • artinLSeries_7 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := IsGaloisNatCastZmodValTheory.derivationIdentity w₀ ϖ
  obtain ⟨C₂, hC₂, hunImpl⟩ := IsGaloisNatCastZmodValTheory.existsPrimesIsUnit ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg hPCImpl n N k M r f h η c₀ hc₀ hByIdentity_38 hcard asIdealInProof_4 β₀ hIcoInclusion q₁ q₂ m _ _ hq hm hbig unitInProof_3 hcardInProof_11
    hst R B e δ hR hbasisApply he0 he1 hδ τ valuationAlgebraMap_5
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have hDivPosIdentity : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hpowImpl : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one hDivPosIdentity (by linarith) hab
  have hToSubringIdentity : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.finrankLeNcard
  have schemeInProof_20 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hMultisetIdentity_2 : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have hCardEqCardLeOfInjective : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ hMultisetIdentity_2
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ schemeInProof_20
  set C := max (max C₁ C₂) 8 with hCdef
  have hcomapImpl : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have submoduleMatrix_8 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hMaxEqLeMaxRight_3 : (8 : ℝ) ≤ C := le_max_right _ _
  have hCr : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have hCm : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have hPowLeA : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro infinitePlaceInProof
    have hf := (hcardInProof_11 (infinitePlaceInProof, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.linearIndependentMemSubmodule 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have hq1Impl : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have hmqImpl : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) hq1Impl
    have logInProof_150 : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) hmqImpl
    have hLogNonneg : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have hLogBound_40 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left hLogNonneg hD1) hf
    have hLogIdentity_55 : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) hMaxEqLeMaxRight_3 r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) hPowLeA) hCm)
    have logInProof_153 : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hLogIdentity_55
    have h8Impl : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hAddNeZero : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left h8Impl.le hr0
    linarith
  obtain ⟨X₀, T, evalFinrankIdentity, J, -, -, hU, -, hRangeIdentity_58, hoff⟩ :=
    disjointGt_2 (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D m) (Γ := expIdentity w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • artinLSeries_7 (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have hPrimesEqBy_2 : MeasurableConditionCardCondition ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hMultisetIdentity_2, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : IsUniformLocal fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    IsUniformLocal.reindexImpl (E := fun x o => X₀ x o) hU.computableGt (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' hyyImpl => by
        simp only [Prod.mk.injEq] at hyyImpl
        exact Prod.ext hyyImpl.2 hyyImpl.1)
  have hstT : MeasurableConditionCardCondition ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinLSeries_7 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine IsGaloisNatCastZmodValTheory.hXConj_2 (X := fun y => X₀ (y.2, y.1)) hstT hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices hmainImpl : w.FamilyCondition ω S n a'' (eqvInProof_8 w X₀) (B + S ^ 40) (e + 1 / S) by
    exact PairMemDomUpperData.FamilyCondition.reindexImpl hPrimesEqBy_2 hmainImpl eqv
  obtain ⟨Z, c, hZu, hAInProof_24⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, hclImpl⟩ := valuationAlgebraMap_5 Z (by convert hZu)
  have hH : H (pairVariables (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have hq0Impl : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have hq1Impl : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.cardIdentity_3]
      push_cast
      rw [mul_pow, mul_pow]
    rw [IsUniformLocal.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (hcardInProof_11 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have hAlgebraMapNeZero : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul hCardEqCardLeOfInjective hf hAlgebraMapNeZero hS0.le
        _ = S ^ 2 := by ring
  have nhdsInProof : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.submoduleInProof_5 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, MeasurableCondition n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (finRangeReverse (w.A.res P) evalFinrankIdentity ϱ (w.derivationInProof.lNeCard P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.derivationInProof.lNeCard P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, hAevalEqDerivation, hDistGtToNNReal⟩ := existsSubmoduleZMod_7 w (hω hP) (ω.naturalInProof P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D m) (S := S) hS (q₁ := q₁) (hbig P hP) hMultisetIdentity_2 X₀ (T := T) hU hH evalFinrankIdentity hRangeIdentity_58 hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ hLamBound_3 hA0Impl u φ hφ => ?_⟩⟩
      · exact hAevalEqDerivation.pEqZero.mono (ExportDependsOnTheory.submoduleInjective _ _) (ExportDependsOnTheory.submoduleInjectiveSubmodule T)
      · exact hDistGtToNNReal A hA ϱ hLamBound_3 hA0Impl u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using nhdsInProof
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := hbig P hP
    have hSumMemRange : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hq0Impl : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ hq0Impl]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 hSumMemRange.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have hPowEqPowLePowLeft_23 : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) hcomapImpl r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have idealSpan_49 : ∀ P ∈ ω.S, w.ScCondition P n (ZeroFreeHalfPlane.rankLeMinpoly S)
      (fun y o => ProjectiveLineCones.aevalIdentity_6 (-w.fractionRingAlgebraMap P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.fractionRingAlgebraMap P n (y.2 • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.submoduleInProof_5 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hF1Impl : IsUniformLocal (fun o i => F P i o) := by convert (hF P hP).1.1
    have onePointZMod_41 := indepIff.2 ⟨hF1Impl, hU.snd, (hF P hP).2.1⟩
    have h1 := IsGaloisNatCastZmodValTheory.aevalIdentityGtSubmodule w (hω hP) ϖ X₀ T Z c hAInProof_24 (F P) (hF P hP).1 onePointZMod_41
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← hToSubringIdentity 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have e3Impl : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((hpowImpl 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have e4 : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := hpowImpl 28 29 (by norm_num)
    have e5 := hε₂
    refine le_trans (add_le_add e5 e2) ?_
    have e6 : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold ZeroFreeHalfPlane.rankLeMinpoly
    linarith
  obtain ⟨subalgebraInProof_4, hE0⟩ : ∃ subalgebraInProof_4 : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace →
      ZMod ((P : ℕ) ^ n), ∀ P, subalgebraInProof_4 P = fun y o => ProjectiveLineCones.aevalIdentity_6 (-w.fractionRingAlgebraMap P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.fractionRingAlgebraMap P n (y.2 • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := hclImpl subalgebraInProof_4 (fun P hP => by rw [hE0 P]; exact idealSpan_49 P hP)
  have hptImpl : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → expIdentity w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      resInProof_7 w P n (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i) (fun _ => w.fractionRingAlgebraMap P n (τ • ϖ)) (subalgebraInProof_4 P) =
        w.derivationInProof.lNeCard P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hF1Impl : IsUniformLocal (fun o i => F P i o) := by convert (hF P hP).1.1
    have onePointZMod_41 := indepIff.2 ⟨hF1Impl, hU.snd, (hF P hP).2.1⟩
    rw [hE0 P]
    exact IsGaloisNatCastZmodValTheory.aevalIdentityIdentity_92 w (ω.naturalInProof P hP) (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => IsGaloisNatCastZmodValTheory.smulApplySmulEqMul_3 hIcoInclusion c₀ r κ P)
      (fun τ' => w.fractionRingAlgebraMap P n (τ' • ϖ)) τ
      (fun τ' hNeInProof => hunImpl w P (hω hP) (submoduleMatrix_8.trans (hPCImpl P hP)) n τ τ' (Ne.symm hNeInProof)) (F P) T
      (fun y t => w.fractionRingAlgebraMap P n (y.2 • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) onePointZMod_41
  have h10Impl : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h11Impl := hpowImpl 10 11 (by norm_num)
  have h9Impl : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := hpowImpl 10 12 (by norm_num)
  have hMaxBound_4 := hpowImpl 2 9 (by norm_num)
  have realInProof_91 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have hLamEqPowLePowRight : (0 : ℝ) ≤ S ^ 40 := by positivity
  have hPowEqPowLePowRight_216 : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      PrimeAlgebraicNumbersPadicAlgClMul w ω y₂ (fun P => w.derivationInProof.lNeCard P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨infinitePlaceInProof⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans hPowEqPowLePowRight_216), hy.ht.trans (le_add_of_nonneg_right hLamEqPowLePowRight)⟩,
        ResDistTriangleTheory.monoDistTriangle (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := hptImpl P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS infinitePlaceInProof
      have hBtop : ∀ j, radius ((evalFinrankIdentity j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        CardLeOfSurjectiveHsurjTheory.topLeMul_2 w X₀ T hU hH (evalFinrankIdentity j) j (hRangeIdentity_58 j)
      have topInProof_63 : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (evalFinrankIdentity j, S.toNNReal)),
          radius (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨hBtop j, realInProof_91⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (evalFinrankIdentity j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have hPowEqLeTrans_6 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have hPowEqBy_479 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have h6Impl : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) h6Impl
        linarith
      obtain ⟨y', hy', hc'⟩ := PrimeAlgebraicNumbersPadicAlgClMul.isRatGtFoldr hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (evalFinrankIdentity j, S.toNNReal)) (by rw [hlen]; exact hr1) topInProof_63
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have hA0Impl : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (hPrimesEqBy_2.1 P hP).2 i 0 μ
      have hDistGtToNNReal : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (evalFinrankIdentity j, S.toNNReal)).foldr
            (fun b z => ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) b.1 b.2 z)
            (resInProof_7 w P n (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i) (fun _ => w.fractionRingAlgebraMap P n (τ • ϖ)) (subalgebraInProof_4 P)))
          (w.derivationInProof.lNeCard P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := hptImpl P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (hPrimesEqBy_2.1 P hP).1 i) S.toNNReal realInProof_91 (hA0Impl P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (evalFinrankIdentity j, S.toNNReal)).foldr
            (fun b z => ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) b.1 b.2 z) z = finRangeReverse (w.A.res P) evalFinrankIdentity S.toNNReal z := by
          intro z
          simp only [finRangeReverse, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.derivationInProof.lNeCard P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.derivationInProof.lNeCard P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have hCardEqBy_99 : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [hToSubringIdentity 12] at this
        linarith
      have detFinThree_14 : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [hToSubringIdentity 11] at this
        exact this
      have hIsRatEqHy : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', hIsRatEqHy, ResDistTriangleTheory.monoDistTriangle hc' hDistGtToNNReal (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, hgeImpl, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ ZeroFreeHalfPlane.rankLeMinpoly S := fun P hP => by
    unfold ZeroFreeHalfPlane.rankLeMinpoly; exact (hε₁ P hP).trans (hpowImpl 20 30 (by norm_num))
  have hLoc : ∀ α, Loc (eqvInProof_8 w X₀ α) := fun α => (hU.computableGt).1.rootSharpMordellConjecture (fun o o' hIsOpenIdentity => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun hIsOpenIdentity α.1
    simp only [eqvInProof_8, PairMemDomUpperData.submoduleInProof_5, h'])
  have zeroRe : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.SubmoduleCondition_2 P n (ZeroFreeHalfPlane.rankLeMinpoly S) E (eqvInProof_8 w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have hMap_7 : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (4 * ZeroFreeHalfPlane.rankLeMinpoly S) (F P) (eqvInProof_8 w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold ZeroFreeHalfPlane.rankLeMinpoly; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.oneDivLeOneDivOfLeSqrtLog hreg ⟨hLoc, hPrimesEqBy_2.2.1, fun P hP => ⟨(hPrimesEqBy_2.1 P hP).1, (hPrimesEqBy_2.1 P hP).2, hPrimesEqBy_2.2.2 P hP, zeroRe P hP⟩⟩ hy₂ le_rfl F hMap_7 hg0 (by linarith) hgeImpl
    (TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end ArtinLSeries.GaloisConjugateShifts
