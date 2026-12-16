module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneLeIffNeZeroNeZero_2 {E : LocalResolutionData L} {m r e : ℕ} (h0 : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e))
    (h4 : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4)) : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have hOneBound_29 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hOneBound_29 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ hOneBound_29).trans a3)
  · exact h23.trans a3.le

theorem artinLSeriesLocalResolutionData_12 {E : LocalResolutionData L} {m q q' : ℕ} {a b : MeasurableBddAboveCarrier L} (ha : E.MatrixPosCardBitsData m a q) (hb : E.MatrixPosCardBitsData m b q') :
    E.MatrixPosCardBitsData m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, reprIdentity]
  push_cast
  rfl

theorem zModIdentity_70 {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem finrankBoundEqZMod_2 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : MixedSampleSpace → expIdentity E.w.D q)
    (o : MixedSampleSpace) (j : E.w.D) : E.finrankBound r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [finrankBoundEqZMod, zModIdentity_70 d]

theorem finrankBoundIdentity_44 (E : LocalResolutionData L) {r e : ℕ} (hr : r ≤ e) {q₂ hEqInProof_50 q₀ subringMonomial : ℕ} [NeZero q₂] [NeZero hEqInProof_50]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ hEqInProof_50)
    (X : MixedSampleSpace → expIdentity E.w.D q₂) (Y : MixedSampleSpace → expIdentity E.w.D q₀) (H' : MixedSampleSpace → expIdentity E.w.D subringMonomial) :
    E.finrankBound r (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' hEqInProof_50) (E.coeffIdentity X Y)) = E.finrankBound r Y := by
  have primeInProof_32 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := primeInProof_32.trans h₂
  have rationalInProof_4 : E.P ^ r ∣ hEqInProof_50 := primeInProof_32.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [finrankBoundEqZMod_2 E r rationalInProof_4, finrankBoundEqZMod]
  simp only [LocalResolutionData.coeffIdentity, LocalResolutionData.submoduleExpIdentity_3, map_add, map_natCast]
  rw [zModIdentity_70 d₂, map_add, map_natCast, finrankBoundEqZMod_2 E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory

end
