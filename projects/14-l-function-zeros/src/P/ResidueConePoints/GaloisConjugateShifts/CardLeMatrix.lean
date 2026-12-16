module

public import P.ResidueConePoints.GaloisConjugateShifts.ValueEqZero
public import P.ResidueConePoints.GaloisConjugateShifts.SumIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.RangeInclusionCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FlatCondition

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts ArtinLSeries.GaloisConjugateShifts.FlatCondition.SubalgebraEndIdemSupportIdentityData_3 ArtinLSeries.GaloisConjugateShifts.FlatCondition.MeasurableCeilMeasurableFromTopTheory

theorem valueNonneg_26 (P : MatrixInProof) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ MatrixInProof.wt P η m k₀ k₁ := by
  unfold MatrixInProof.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem matrixLeM_2 (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (hLe_68 : β₀ ≤ 1 / 100) (hη : 0 < η)
    (existsCongr : η ≤ 1 / 100) (m : ℕ) : MatrixInProof.wt (MatrixInProof.matrixInProof_42 g) η m 0 (artinLSeries_8 β₀ η) ≤ m := by
  set T := artinLSeries_8 β₀ η with hTdef
  have hT0Impl : 0 ≤ T := by
    rw [hTdef, artinLSeries_8]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have hTendstoRpowAtTopIdentity : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [hTdef, artinLSeries_8]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (hTendstoRpowAtTopIdentity.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold MatrixInProof.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (MatrixInProof.matrixInProof_42 g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (MatrixInProof.matrixInProof_42 g j k : ℝ) ≤ 1 := by
          unfold MatrixInProof.matrixInProof_42; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (MatrixInProof.matrixInProof_42 g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, icoEqExp_2 η T hT0Impl]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem icoLeMatrix {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₀ η), (g k : ℝ) ≤ MatrixInProof.wt (MatrixInProof.matrixInProof_42 g) η m 0 (artinLSeries_8 β₀ η) := by
  unfold MatrixInProof.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk0Impl : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have hcountImpl : ∑ j ∈ Finset.range m, (MatrixInProof.matrixInProof_42 g j k : ℝ) = g k := by
    unfold MatrixInProof.matrixInProof_42
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, hcountImpl, mul_comm]
  exact mul_le_mul_of_nonneg_left (expBound_122 hη.le hk0Impl) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cardLeMatrix_13 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hLe_68 : β₀ ≤ 1 / 100) (hη : 0 < η) (derivationAlgebraicClosure : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) η n 0 (artinLSeries_8 β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (rangeInclusion n + 1) * (4 * n) ≤
      ∑ ν : Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        MatrixInProof.wt (MatrixInProof.matrixInProof_42 (ArtinLSeries.inlInr_24 L (cardInProof_44 (n := n) (M := M) f g) (cardInProof_46 (n := n) (M := M) f g η x) τ ν τ')) η n 0 (artinLSeries_8 β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have hPowIdentity_261 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact derivationAlgebraicClosure
  have hr : rangeInclusion n = 50 * n := rfl
  have hd1Impl : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((hIcoInclusion β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) η n 0 (artinLSeries_8 β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (rangeInclusion n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (artinLSeries_8 β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (rangeInclusion n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have hLeadDistinct : ∀ t : Fin (cardInProof_47 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, MatrixInProof.wt (MatrixInProof.matrixInProof_42
      (ArtinLSeries.inlInr_24 L (cardInProof_44 (n := n) (M := M) f g) (cardInProof_46 (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (artinLSeries_8 β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g)).symm t).1 := by
    intro t
    classical
    simp only [ArtinLSeries.inlInr_24]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', matrixEqZero_73]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (cardInProof_42 N n M g)) (b : Bool),
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 (cardInProof_46 (n := n) (M := M) f g η x t b)) η n 0 (artinLSeries_8 β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (cardInProof_42 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, MatrixInProof.wt (MatrixInProof.matrixInProof_42
      (ArtinLSeries.inlInr_24 L (cardInProof_44 (n := n) (M := M) f g) (cardInProof_46 (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (artinLSeries_8 β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1 := by
    intro t
    classical
    simp only [ArtinLSeries.inlInr_24, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have hNeInProof : τ' ≠ τ := by simpa using hτ'
      simp [hNeInProof]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have hByIdentity_619 : ∀ y : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := sliceInProof_6 f hIcoInclusion hLe_68 one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have hMulNonneg := sliceInProof_8 f hIcoInclusion hLe_68 one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have hQ1Impl : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact matrixBound_170 (fun k => rangeFilterBound_3 _ hη _ k) hη.le _ _ _
    have hQ2Impl : Q β (Fin.rev i) α = 0 := by
      rw [hQ, hMulNonneg, show rangeFilter_8 (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (valueEqZero_509 hη _),
        matrixEqZero_73]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [hQ2Impl, mul_zero, add_zero]
    exact hQ1Impl
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        MatrixInProof.wt (MatrixInProof.matrixInProof_42 (ArtinLSeries.inlInr_24 L (cardInProof_44 (n := n) (M := M) f g) (cardInProof_46 (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (artinLSeries_8 β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => hLeadDistinct t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (cardInProof_47 N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (cardInProof_42 N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g, G y.1 y.2.1 := by
      have e3Impl : ∀ β, ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), G β p =
          ∑ p : RangeInclusionUnivFilterCarrier_2 n g, G β p.1 + ∑ p : RangeInclusionUnivFilterCarrier n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => e3Impl β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : RangeInclusionUnivFilterCarrier_2 n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : RangeInclusionUnivFilterCarrier n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => hByIdentity_619 y) le_rfl
  have hB : ∀ β, ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have hAevalIdentity_8 : ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (rangeInclusion n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hAevalIdentity_8, hsplit, Nat.cast_sub hd1Impl]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      rangeIoc (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hslImpl := sumMemRange_9 f hIcoInclusion hLe_68 one_pos hη hr hn β i hD hPowIdentity_261 ⌈x⌉₊ hm
    have hplImpl : ∀ α ∈ Finset.range (2 ^ g), MatrixInProof.wt (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice (2 ^ g) (64 * n)
        (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (artinLSeries_8 β₀ η) = Q β i α := by
      intro α _
      have hw := (sumMemRange_3 f hIcoInclusion hLe_68 one_pos hη hr hn β i hD hPowIdentity_261 2 ⌈x⌉₊ hm).2 α
      rw [hQ, matrixEqIco_2 _ _ (fun k => (hw.1 k).trans hm), matrixEqIco_2 _ _ hw.1]
    rw [Finset.sum_congr rfl hplImpl] at hslImpl
    linarith
  have hMatrixDistinct_11 : ∀ β : Fin N × Fin n × Fin M, ∀ j k', MatrixInProof.matrixInProof_42 (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold MatrixInProof.matrixInProof_42 at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (hIcoInclusion β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (matrixOfApply f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, matrixEqIco_2 _ _ (hfb β), ← matrixEqIco_2 _ _ (fun k => (hfb β k).trans hm)]
    exact rangeIocEqMatrix _ one_pos hη hβ₀ ⌈x⌉₊ (hMatrixDistinct_11 β)
  have hRangeInclusionIdentity : ∀ β, ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range (2 ^ g), rangeIoc (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) * W β +
        (rangeInclusion n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold rangeIoc
    rw [sumIdentity_334, Finset.sum_congr rfl fun j _ => rangeInclusionMemRange f hIcoInclusion hn hLe_68 hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range (2 ^ g), rangeIoc (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) + (rangeInclusion n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => hRangeInclusionIdentity β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have hPolynomialIdentity_7 : (∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) = ((rangeInclusion n * (rangeInclusion n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => rangeInclusion n - i) (rangeInclusion n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (rangeInclusion n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range (2 ^ g), rangeIoc (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((rangeInclusion n + 1) * (4 * n)) ≤ ∑ p : Fin (rangeInclusion n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (rangeInclusion n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hd0Impl : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hd0Impl
    push_cast at h3 ⊢
    linarith
  have hRootsEqSum : (∑ β : Fin N × Fin n × Fin M, MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) η n 0 (artinLSeries_8 β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [hRootsEqSum]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, hPolynomialIdentity_7, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold rangeInclusion_3
  push_cast
  ring

end ArtinLSeries.GaloisConjugateShifts.FlatCondition
