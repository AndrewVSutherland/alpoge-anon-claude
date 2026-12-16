module

public import P.ResidueConePoints.GaloisConjugateShifts.RangeInclusionCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FlatCondition

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts

theorem cardEqUnivFilter (n g : ℕ) :
    Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) = (univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem cardEqUniv_2 (n g : ℕ) :
    Fintype.card (RangeInclusionUnivFilterCarrier n g) = (Finset.univ \ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem cardEqRangeInclusion (n g : ℕ) :
    Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) + Fintype.card (RangeInclusionUnivFilterCarrier n g) = (rangeInclusion n + 1) * 2 ^ g := by
  rw [cardEqUnivFilter, cardEqUniv_2, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem cardIdentity_191 (N n M g : ℕ) : cardInProof_47 N n M g = N * n * M * Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) := by
  simp only [cardInProof_47, Fintype.card_prod, Fintype.card_fin]
  ring

theorem cardIdentity_182 (N n M g : ℕ) : cardInProof_42 N n M g = N * n * M * Fintype.card (RangeInclusionUnivFilterCarrier n g) := by
  simp only [cardInProof_42, Fintype.card_prod, Fintype.card_fin]
  ring

theorem addEqRangeInclusion_2 (N n M g : ℕ) :
    cardInProof_47 N n M g + cardInProof_42 N n M g = N * n * M * ((rangeInclusion n + 1) * 2 ^ g) := by
  rw [cardIdentity_191, cardIdentity_182, ← cardEqRangeInclusion, mul_add]

theorem mulBoundInProof_182 (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : cardInProof_42 N n M g ≤ 60 * cardInProof_47 N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := univLeUnivFilter (k := n) (r := rangeInclusion n) hn rfl hD
  rw [cardIdentity_182, cardIdentity_191, cardEqUniv_2, cardEqUnivFilter]
  calc N * n * M * (Finset.univ \ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)).card) := by ring

theorem oneLeCard_8 {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (rangeInclusion n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have hpowImpl : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [univFilter_18, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    hpowImpl]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem oneBound_195 {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ cardInProof_47 N n M g := by
  rw [cardIdentity_191]
  have h := oneLeCard_8 hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem equivFinLeTrans_2 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) (t : Fin (cardInProof_47 N n M g)) :
    ArtinLSeriesCondition_3 β₀ η n (cardInProof_44 (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := hIcoInclusion ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [cardInProof_44, h0, Nat.zero_sub]

theorem leCeilOnePos {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) (hLe_68 : β₀ ≤ 1 / 100) (hη : 0 < η) (derivationAlgebraicClosure : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (cardInProof_42 N n M g)) (b : Bool) :
    ArtinLSeriesCondition_3 β₀ η n (cardInProof_46 (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have hPowIdentity_261 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact derivationAlgebraicClosure
  have hknImpl : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (sumMemRange_3 (k := n) (h := 1) f hIcoInclusion hLe_68 one_pos hη (r := rangeInclusion n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD hPowIdentity_261 2 ⌈x⌉₊ hknImpl).2 _

theorem finProdFinEquivEqSum_2 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem powLeIco_3 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ icoInProof_2 β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := powLeK_2 (k := n) f hIcoInclusion hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold icoInProof_2 at h
  simp only [finProdFinEquivEqSum_2] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem cardSumEquiv {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (cardInProof_47 N n M g), ((cardInProof_44 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (cardInProof_47 N n M g), ((cardInProof_44 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem powLeIco {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ icoInProof_2 β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ icoInProof_2 β₀ η (cardInProof_44 (n := n) (M := M) f g) := by
  have h := powLeIco_3 f hIcoInclusion hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) := by exact_mod_cast oneLeCard_8 hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((cardInProof_47 N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) := by
    rw [cardIdentity_191]; push_cast; ring
  unfold icoInProof_2
  simp only [cardSumEquiv, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (RangeInclusionUnivFilterCarrier_2 n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (RangeInclusionUnivFilterCarrier_2 n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end ArtinLSeries.GaloisConjugateShifts.FlatCondition
