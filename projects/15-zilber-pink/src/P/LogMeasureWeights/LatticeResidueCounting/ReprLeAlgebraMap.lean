module
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.CardAlgebraMap
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ElimInrDep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HouseNatMulHouseAddLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}

theorem cardPos_10 [NeZero Y] : 0 < w.cardInProof_8 Y := by
  unfold PairMemDomUpperData.cardInProof_8
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem houseNeZero (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) [NeZero Y] (hc : 0 < w.algebraMapInProof) :
    house ((T.H : L)⁻¹) ≤ w.algebraMapInProof / w.cardInProof_8 Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.cardInProof_8 Y := cardPos_10
  have hH : ∀ φ : L →+* ℂ, w.cardInProof_8 Y / w.algebraMapInProof ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [ZeroFreeHalfPlane.houseIffNorm (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem houseLeAlgebraMap (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : MixedSampleSpace) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.algebraMapInProof ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.algebraMapInProof_5.algebraMapInProof_12 β
  have hj : ∀ j, (|(w.linearIndependentMemSubmodule β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.linearIndependentMemSubmodule β).repr (T.U' β N' o) j = ((T.submoduleExpIdentity_8 β N' o j).val : ℤ) := reprIdentity _ _ _
    have e2 : (w.linearIndependentMemSubmodule β).repr (T.U β N' o) j = ((T.submoduleExpIdentity_9 β N' o j).val : ℤ) := reprIdentity _ _ _
    have h1 : ((T.submoduleExpIdentity_8 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.submoduleExpIdentity_8 β N' o j)
    have h2 : ((T.submoduleExpIdentity_9 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.submoduleExpIdentity_9 β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.submoduleExpIdentity_8 β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.submoduleExpIdentity_9 β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.normLeHeight _).trans ?_
  calc w.algebraMapInProof * ∑ j, (|(w.linearIndependentMemSubmodule β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.algebraMapInProof * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.algebraMapInProof * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.algebraMapInProof * (w.algebraMapInProof * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.algebraMapInProof ^ 2 * ((Y : ℝ) * N') := by ring

theorem houseLeAlgebraMap_2 (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : MixedSampleSpace) :
    house ((T.Yv β N' o : 𝓞 L) : L) ≤ w.algebraMapInProof ^ 4 * ((Y : ℝ) * N') / w.cardInProof_8 Y := by
  classical
  have hb := w.algebraMapInProof_5.algebraMapInProof_12 β
  have hc : 0 < w.algebraMapInProof := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.cardInProof_8 Y := cardPos_10
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.algebraMapInProof ^ 4 * ((Y : ℝ) * N') / w.cardInProof_8 Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨hAevalEqBy_6, hH0⟩ := houseNeZero T hc
  unfold PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.Yv
  split_ifs with hRangeNotMem
  · have hspec := hRangeNotMem.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hRangeNotMem.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((hRangeNotMem.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ hH0 ((hRangeNotMem.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have hinImpl : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.algebraMapInProof * (w.algebraMapInProof ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.hAlgebraMapBound_3 (houseLeAlgebraMap T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.algebraMapInProof / w.cardInProof_8 Y) * (w.algebraMapInProof * (w.algebraMapInProof ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul hAevalEqBy_6 hinImpl (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.algebraMapInProof ^ 4 * ((Y : ℝ) * N') / w.cardInProof_8 Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem reprLeAlgebraMap (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S) (o : MixedSampleSpace) (j : w.D) :
    (|(w.linearIndependentMemSubmodule β).repr (u * T.Yv β N' o) j| : ℝ) ≤ 4 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.linearIndependentMemSubmodule β).repr ((u + T.u P) * T.Yv β N' o) j| : ℝ) ≤ 4 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.algebraMapInProof_5.algebraMapInProof_12 β
  have hc1 : 1 ≤ w.algebraMapInProof := hb.one_le
  have hc : 0 < w.algebraMapInProof := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.cardInProof_8 Y := cardPos_10
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hHImpl : (w.cardInProof_9 Y S : ℝ) ≤ w.cardInProof_8 Y * S⁻¹ ^ 200 := by
    unfold PairMemDomUpperData.cardInProof_9
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have topInProof_64 := houseLeAlgebraMap_2 T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.cardInProof_8 Y →
      (|(w.linearIndependentMemSubmodule β).repr (x * T.Yv β N' o) j| : ℝ) ≤ w.algebraMapInProof ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.sumBound_7 _ j).trans ?_
    have hm : ((x * T.Yv β N' o : 𝓞 L) : L) = (x : L) * ((T.Yv β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.Yv β N' o : 𝓞 L) : L) ≤ (K * w.cardInProof_8 Y) * (w.algebraMapInProof ^ 4 * ((Y : ℝ) * N') / w.cardInProof_8 Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx topInProof_64 (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.cardInProof_8 Y) * (w.algebraMapInProof ^ 4 * ((Y : ℝ) * N') / w.cardInProof_8 Y) = w.algebraMapInProof ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.algebraMapInProof * house ((x * T.Yv β N' o : 𝓞 L) : L) ≤ w.algebraMapInProof * (w.algebraMapInProof ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.algebraMapInProof ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200) * w.cardInProof_8 Y := by
    calc house (u : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S := hu
      _ ≤ 3 * w.algebraMapInProof ^ 2 * (w.cardInProof_8 Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200) * w.cardInProof_8 Y := by ring
  have hAlgebraMapEqPowLePowRight_2 : w.algebraMapInProof ^ 5 ≤ w.algebraMapInProof ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have complexInProof_9 : 0 ≤ w.algebraMapInProof ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.algebraMapInProof ^ 5 * (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200) = 3 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.cardInProof_8 Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have hupImpl : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.cardInProof_8 Y :=
        (T.hNumberFieldLeCard P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200) * w.cardInProof_8 Y + S⁻¹ ^ 300 * w.cardInProof_8 Y := add_le_add hu' hupImpl
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have hAlgebraMapEqMulLeMul : w.algebraMapInProof ^ 5 * S⁻¹ ^ 300 ≤ w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 := mul_le_mul hAlgebraMapEqPowLePowRight_2 hs' (by positivity) (by positivity)
    have : w.algebraMapInProof ^ 5 * (3 * w.algebraMapInProof ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 + w.algebraMapInProof ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HouseNatMulHouseAddLeTheory
