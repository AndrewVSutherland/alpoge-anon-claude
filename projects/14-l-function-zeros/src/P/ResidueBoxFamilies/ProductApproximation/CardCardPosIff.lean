module
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight
public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.ResidueBoxFamilies.ProductApproximation.IdealBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open Classical

theorem idealIdentity_52 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : idealInProof_3 h η β r l = idealInProof_3 1 η β r l :=
  idealIdentity_31 hh η β r l

theorem rangeFilterLeR_3 (η β : ℝ) (r h₀ : ℕ) (x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    rangeFilter_13 η β r h₀ x k ≤ r := by
  unfold rangeFilter_13
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem rangeFilterLeR (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : ArtinLSeriesCutOutInWeightCarrier Φ β r h₀) (k : ℤ) :
    rangeFilter_12 η β r h₀ α k ≤ r :=
  rangeFilterLeR_3 η β r h₀ α.2.1 k

theorem matrixInProof_635 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : ArtinLSeriesCutOutInWeightCarrier_2 β r h₀) :
    matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      matrixInProof_106 r (rangeFilter_12 η β r h₀) (artinLSeriesCutOutInWeight_5 φ i x) :=
  matrixInProof_568 hh (by linarith) φ i x

theorem rangeFilter_27 {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    AddMonoidAlgebraCondition η (rangeFilter_12 η β r h₀ (Φ := Φ)) := by
  intro ℓ k hNeInProof
  obtain ⟨h1, h2⟩ := expBound_133 hβ' (expCondition_8 hNeInProof)
  exact ⟨kNonneg hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem expConditionRangeFilter {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (existsCongr : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    ExpCondition_14 (1 / 500) r η (rangeFilter_12 η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k hk1Impl hk2Impl => ?_, fun ℓ k hNeInProof => expBound_133 (by norm_num) (expCondition_8 hNeInProof)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((artinLSeriesCutOutInWeight (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [mulIdentity_308]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have hMulEqNNReal : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := idealBound_19 hη hr hl hMulEqNNReal hk1Impl hk2Impl
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (rangeFilter_13 η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold rangeFilter_13
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem ltSuccIffIsLt {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hl : (x.2 : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.mp x.2.isLt
  have hLe_105 : β ≤ 4 := by linarith
  unfold MatrixInProof.SubringLamCondition matrixInProof_167
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · exact antitoneGtIdeal hh η β r hl k (by omega)
  · exact idealLeOne_3 hh η hLe_105 r hl _ k
  · exact idealEqZero_3 hh η hLe_105 r _ (by omega) k
  · obtain ⟨h1, h2⟩ := expBound_133 hβ' ((iffUnfold_3 hh η β k).1 (idealReduceIte hNeInProof))
    exact ⟨hk₀.trans (kNonneg hη (by norm_num at h1; linarith)),
      kStrictBound_3 hη (by norm_num at h2 ⊢; linarith)⟩

theorem matrixRangeFilter {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (existsCongr : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (matrixInProof_106 r (rangeFilter_12 η (1 / 20) r h₀) α).SubringLamCondition r k₀ (logInProof_13 η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => rangeFilterLeR η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold MatrixInProof.SubringLamCondition matrixInProof_106 MatrixInProof.matrixInProof_42 artinLSeries_10
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at hNeInProof with hj
    · have hne' : rangeFilter_12 η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := rangeFilter_27 hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, kStrictBound_3 hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl hNeInProof

theorem cardBound_116 (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ β r h₀) ≤ Fintype.card Φ * ((artinLSeriesCutOutInWeight β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : ArtinLSeriesCutOutInWeightCarrier_2 β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem powLeCard_11 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((artinLSeriesCutOutInWeight (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) := by
  have hR := mulIdentity_308 r
  have hMulLeM : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((artinLSeriesCutOutInWeight (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) := by
    exact_mod_cast hc
  have hmodImpl : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have hSideEqLeTrans : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast hmodImpl
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem cardCardPosIff {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) := by
  have h := powLeCard_11 (r := r) hh
  have h0 : (0 : ℝ) < ((artinLSeriesCutOutInWeight (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end ArtinLSeries.CutOutInWeightImpl.PermCondition
