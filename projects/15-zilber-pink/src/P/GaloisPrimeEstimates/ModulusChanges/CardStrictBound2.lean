module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem PairMemDomUpperData.spanEqZero_5 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  have h' : ∀ i ∈ s.toList, (u i).firstMoment = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact L2Filtration.valueEqZero_6
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [L2Filtration.addIdentity, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem PairMemDomUpperData.spanIdentity_20 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, MeasurableCondition n (a α))
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    boxSum s (fun i => w.derivationInProof.coneImpl P n (a (e i)) (E (e i))) =
      boxSum Finset.univ fun α => w.derivationInProof.coneImpl P n (a α) (E α) := by
  exact w.derivationInProof.spanIdentity_20 P n a ha E hE s e he ha0

theorem cardStrictBound (sc : UltrafilterTendstoAtTopRepData) (hc : w.algebraMapInProof ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.algebraMapInProof * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.hPowBound
  have hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  set d : ℝ := (Fintype.card w.D : ℝ)
  set c := w.algebraMapInProof
  have hG : 100 ≤ G := hT.trans hIndepGt
  have rangeConst : c ≤ G := hc.trans hIndepGt
  have hDLeCard : d ≤ G := hd.trans rangeConst
  have hc0 : 0 ≤ c := hd0Impl.trans hd
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have hPowEqPowLePowLeft_2 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have hValueNonneg_23 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have h8Impl : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
  rw [h8Impl]
  have hX2 : (G + e / 2) ^ 2 ≤ 4 * G ^ 2 := by nlinarith
  have hinner : G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 34 * G ^ 3 / e := by
    rw [show c * (G + e / 2) * (8 * (G + e / 2) / e) = 8 * c * (G + e / 2) ^ 2 / e by ring]
    have h1 : 8 * c * (G + e / 2) ^ 2 ≤ 32 * G ^ 3 := by
      have : 8 * c * (G + e / 2) ^ 2 ≤ 8 * G * (4 * G ^ 2) :=
        mul_le_mul (by linarith) hX2 (by positivity) (by positivity)
      nlinarith
    have h2 : (G + G) * e ≤ 2 * G ^ 3 := by nlinarith
    rw [le_div_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hnum : d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) ≤ 68 * G ^ 5 / e := by
    have hLogEqAddNonneg : 0 ≤ G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) := by positivity
    calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ G * (34 * G ^ 3 / e) * (2 * G) :=
          mul_le_mul (mul_le_mul hDLeCard hinner hLogEqAddNonneg (by linarith)) hS2 hS.le (by positivity)
      _ = 68 * G ^ 5 / e := by ring
  have hrhs : 68 * G ^ 5 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have h5 : 0 < G ^ 5 := by positivity
    have hPowIdentity_95 : (100 : ℝ) ≤ G ^ 15 := by
      calc (100 : ℝ) ≤ G := hG
        _ ≤ G ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    have : 68 * G ^ 5 < 72 / 5 * G ^ 20 := by
      have : G ^ 20 = G ^ 5 * G ^ 15 := by ring
      rw [this]; nlinarith
    nlinarith
  calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e))
      = d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hS]; linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
