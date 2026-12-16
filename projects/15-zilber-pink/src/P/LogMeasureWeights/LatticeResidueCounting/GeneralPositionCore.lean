module
public import P.LogMeasureWeights.LatticeResidueCounting.ValuationIff
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.AbsoluteValueCastCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace resLog
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem numberFieldBound (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zModIdentity_119 {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem numberFieldLeAlgebraMap_2 (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L) ≤ w.algebraMapInProof * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.reprInProof_2 β j = lieLeNorm (w.linearIndependentMemSubmodule β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold PairMemDomUpperData.reprInProof_2 lieLeNorm
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.numberFieldLeAlgebraMap β _

end resLog

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

theorem numberFieldLeAlgebraMap_3 (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof) (hζ : ζ ≤ S⁻¹ ^ 300) (hHImpl : 1 ≤ w.cardInProof_9 Y S)
    (j : w.D → Fin (w.cardInProof_9 Y S)) :
    NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ∧
      NumberField.house ((w.reprInProof_2 β j - T.u P : 𝓞 L) : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S := by
  have hr : 0 ≤ w.cardInProof_8 Y := by unfold PairMemDomUpperData.cardInProof_8; positivity
  have hfl : w.cardInProof_8 Y * S⁻¹ ^ 200 < (w.cardInProof_9 Y S : ℝ) + 1 := by
    unfold PairMemDomUpperData.cardInProof_9; exact Nat.lt_floor_add_one _
  have expInProof_149 : (1 : ℝ) ≤ w.cardInProof_9 Y S := by exact_mod_cast hHImpl
  have hInvNonnegIdentity : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have hIntegrableEqIntegrableFinsetSum : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hToSubringIdentity : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one hInvNonnegIdentity hIntegrableEqIntegrableFinsetSum (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.cardInProof_9 Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.cardInProof_8 Y := T.hNumberFieldLeCard P hP
      _ ≤ S⁻¹ ^ 300 * w.cardInProof_8 Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.cardInProof_8 Y := mul_le_mul_of_nonneg_right hToSubringIdentity hr
      _ ≤ (w.cardInProof_9 Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.cardInProof_9 Y S := by linarith
  have hJImpl := resLog.numberFieldLeAlgebraMap_2 w β j
  push_cast at hJImpl
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hcd : w.algebraMapInProof * Fintype.card w.D ≤ w.algebraMapInProof * w.algebraMapInProof := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L) ≤ 2 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S := by
    calc NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L) ≤ w.algebraMapInProof * Fintype.card w.D * ((w.cardInProof_9 Y S : ℝ) + 1) := hJImpl
      _ ≤ (w.algebraMapInProof * w.algebraMapInProof) * (2 * w.cardInProof_9 Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S := by ring
  have hc2Impl : 2 ≤ w.algebraMapInProof ^ 2 := by nlinarith
  have hCLeH : 2 * (w.cardInProof_9 Y S : ℝ) ≤ w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S :=
    mul_le_mul_of_nonneg_right hc2Impl (by linarith)
  have hAlgebraMapIdentity_99 : 0 ≤ w.algebraMapInProof ^ 2 * (w.cardInProof_9 Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.reprInProof_2 β j - T.u P : 𝓞 L) : L) = ((w.reprInProof_2 β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := resLog.numberFieldBound ((w.reprInProof_2 β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem generalPositionCore (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hYBound : Y < (P : ℕ))
    (hPY : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.algebraMapInProof ^ 10 ≤ S)
    (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : w.SubmoduleCondition_2 P n (PowLeNamesEtaSideData.rangeInProof_2 P n N') E (T.V β N'))
    (hτ : w.rangeCard_2 S P n Y N' ≤ 1) (hHImpl : 1 ≤ w.cardInProof_9 Y S) (h3 : 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y)
    (algebraMapInProof_158 : (2 * w.algebraMapInProof ^ 3 * w.cardInProof_9 Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.cardInProof_9 Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (sqrtLog_7 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N')) ≤ S) :
    GeneralPositionImpl.AbsoluteValueCastCondition (w.core P).W' n (E 0) (T.submoduleZMod_23 P n (E 1)) (w.cardInProof_6 Y N') (T.zMod_49 β P n (w.cardInProof_9 Y S) k)
      (w.rangeCardLog S P n Y N') (w.cardAlgebraMap Y S) (1 / (w.cardInProof_9 Y S : ℝ)) S
      (w.subfieldInProof_6 β (H' := w.cardInProof_9 Y S)) (w.reprInProof β (H' := w.cardInProof_9 Y S)) (T.reprInProof_3 β P (H' := w.cardInProof_9 Y S))
      (T.idealInProof P n) (T.subringInProof β N') := by
  have h0 : 0 < w.cardInProof_9 Y S := hHImpl
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have hMvPolynomialIdentity_8 : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have edgeInProof_7 := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S) =>
    T.coreIdeal β hIn hP hn hY hN hYBound hPY hQ hS hc hζ hE hτ hu
  have hslImpl : ∀ u : 𝓞 L, ((T.idealInProof P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.idealInProof P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.idealIdentity_14 hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have hIdealIdentity_37 : ∀ u : 𝓞 L, ((T.idealInProof P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.idealInProof P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := resLog.zModIdentity_119 hdP (hslImpl u)
    rwa [ZMod.natCast_self, add_zero] at e
  have hIdealIdentity_38 : ∀ u : 𝓞 L, ((T.idealInProof P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.idealInProof P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := resLog.zModIdentity_119 hMvPolynomialIdentity_8 (hslImpl u)
    push_cast
    exact e
  have hCore_5 : ∀ j : w.D → Fin (w.cardInProof_9 Y S), Nonempty (SubmoduleZModFinLamData (w.core P).W' n
      (T.idealInProof P n (false, w.reprInProof_2 β j - T.u P)) (E 0) (T.submoduleZMod_23 P n (E 1)) (w.cardInProof_6 Y N')
      (T.subringInProof β N' (false, w.reprInProof_2 β j - T.u P)) (T.subringInProof β N' (true, w.reprInProof_2 β j)) (w.rangeCardLog S P n Y N')) := by
    intro j
    have e := edgeInProof_7 _ (T.numberFieldLeAlgebraMap_3 β hP hS hc1 hd hζ hHImpl j).2
    rwa [sub_add_cancel] at e
  refine
    { zMod_36 := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      zMod_68 := ⟨fun _ => ⟨0, h0⟩⟩
      statement_eq_proof_type := ?_, edge := ?_, topIdentity := ?_, law := ?_, atom := ?_, off := ?_, hMBound_4 := ?_, submoduleInProof_187 := ?_ }
  · intro j
    have e := hIdealIdentity_37 (w.reprInProof_2 β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact edgeInProof_7 _ (T.numberFieldLeAlgebraMap_3 β hP hS hc1 hd hζ hHImpl j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.idealInProof P n (false, w.reprInProof_2 β j), T.subringInProof β N' (true, w.reprInProof_2 β j + T.u P), rfl,
        Or.inl (edgeInProof_7 _ (T.numberFieldLeAlgebraMap_3 β hP hS hc1 hd hζ hHImpl j).1)⟩
    | true =>
      exact ⟨T.idealInProof P n (false, w.reprInProof_2 β j - T.u P), T.subringInProof β N' (false, w.reprInProof_2 β j - T.u P),
        (hIdealIdentity_37 (w.reprInProof_2 β j)).symm, Or.inr (hCore_5 j)⟩
  · intro f C hf
    exact T.subfieldInProof_57 β hIn hP hS hc hζ hHImpl f C hf
  · intro c
    exact T.univFilter_22 β hIn hP hn hHImpl (by linarith) algebraMapInProof_158 c
  · intro θ
    exact (T.idealNotMemZMod β P n (w.cardInProof_9 Y S) k hk).2 θ
  · intro l
    exact (T.subringLeSqrt (w.core P).W' β hY hN l).trans sqrtLog_7
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.idealInProof P n (false, w.reprInProof_2 β j), T.subringInProof β N' (true, w.reprInProof_2 β j + T.u P),
        Or.inl ⟨rfl, edgeInProof_7 _ (T.numberFieldLeAlgebraMap_3 β hP hS hc1 hd hζ hHImpl j).1⟩⟩
    | true =>
      exact ⟨T.idealInProof P n (false, w.reprInProof_2 β j - T.u P), T.subringInProof β N' (false, w.reprInProof_2 β j - T.u P),
        Or.inr ⟨(hIdealIdentity_38 (w.reprInProof_2 β j)).symm, hCore_5 j⟩⟩

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
