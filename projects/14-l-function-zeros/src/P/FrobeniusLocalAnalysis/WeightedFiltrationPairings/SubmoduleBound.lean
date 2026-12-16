module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound
public import P.ResidueConePoints.CoordinateUpdates.ConeBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleBound_49 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (F : E.NeZeroSubmoduleExpIdentityMLeNData) (j : Fin F.M),
    eventProbability (fun o => E.w.submoduleInProof_5 1 (supportEqAlgebraMap F j) o ≠ E.w.submoduleInProof_5 1 F.X o + (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (F.elimInProof_4 j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hq0Impl : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hDivLeSelfIdentity_8 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hMulEqDivMulLeSelf_2 : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.submoduleInProof_5 1 (supportEqAlgebraMap F j) o ≠ E.w.submoduleInProof_5 1 F.X o + (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (F.elimInProof_4 j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have hvImpl : ∀ d, (supportEqAlgebraMap F j o d).val = (F.X o d).val + (F.elimInProof_4 j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.elimInProof_4 j o d)
      simp only [supportEqAlgebraMap, LocalResolutionData.coeffIdentity]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.elimInProof_4 j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, hvImpl, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 himp).trans ?_
  refine (ZeroFreeHalfPlane.Field.ENatCastValTheory.sumBound_4 _ _).trans ?_
  have hUX : IsUniformLocal F.X := submoduleSubmoduleHA (E' := fun ω k => F.elimInProof_4 k ω) F.valuationIdentity_2
  have hd : ∀ d, eventProbability (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have hDerivativeIdentity_3 : IsUniformLocal (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact IsUniformLocal.comp hUX (cardEqFintypeCardCardSubtype _ hs)
    have := ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 hDerivativeIdentity_3 (F.q - F.q₁)
    rwa [Nat.sub_sub_self hDivLeSelfIdentity_8] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.logBound.1
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by norm_num) hcR
  have hbT : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) hPowBound_72
  have hb0Impl : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hLoBound_3
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    simp only [LocalResolutionData.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.mBound
    have hpowImpl := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have hZImpl : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have hMulLeM : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast hq0Impl
  have hPowIdentity_394 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast hOneLeIffNeZeroIdentity
  have hToM : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hOneIdentity_12 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have infinitePlaceInProof_41 : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ hMulLeM (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast hMulEqDivMulLeSelf_2
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left hOneIdentity_12 (Nat.cast_nonneg _)
    linarith
  have hInjectiveEqRingHom : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ hb0Impl.le
    rwa [inv_mul_cancel₀ hb0Impl.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD infinitePlaceInProof_41 (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have inlInProof_57 : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right hInjectiveEqRingHom (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory

end
