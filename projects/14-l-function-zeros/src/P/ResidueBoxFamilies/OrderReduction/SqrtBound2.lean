module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueBoxFamilies.OrderReduction.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open IoiSubsetIoiIocSubsetIoiSelfTheory

theorem sqrtBound_44 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : UltrafilterTendstoAtTopRepData}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) ≤
        Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) ∧
      Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) ≤
        Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) ∧
      BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f)) ≤ m * Fintype.card σ ∧
      lam * (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f)) - BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.valuePos_5) hH.wLeV
  have hValueNonneg_21 : 0 < η := hH.hValuePos_2
  have hlam : 0 < lam := by linarith [hH.powBoundInProof_15]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.rBound_4
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.powBoundInProof_5
  have hk0Impl : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.hValueNonneg_14
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have memComplSingletonIff_6 : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [memComplSingletonIff_6] at h1
    exact h1
  have hk1Impl : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with hSdef
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [hSdef, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg hk0Impl hValueNonneg_21.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have hE1 : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [hSdef] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 hValueNonneg_21.le)).trans hr
  have hCompDerIdentity : ∀ k : ℤ, (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) hlam.le)
  have hConstantCoeffEqZero : ∀ k : ℤ, (0 : ℝ) ≤ InjectiveElimCondition.existsMatrixTrace h η lam k := fun k => (InjectiveElimCondition.existsMatrixTrace h η lam k).2
  have hLe_133 : ∀ k ∈ S, (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [hCompDerIdentity, div_le_iff₀ hlam]
    linarith [mul_le_mul_of_nonneg_left (hE1 k hk) hh.le, hH.powBoundInProof_15]
  have hlφ : ∀ k : ℤ, lam * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [hCompDerIdentity]; field_simp
  have hAevalIdentity_31 : ∀ α j k, (matrixInProof_118 A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [matrixInProof_118, matrixInProof_119, MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  have hDS : ∀ α j k, k ∉ S → matrixInProof_118 A f α j k = 0 := by
    intro α j k hk
    by_contra hNeInProof
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k hNeInProof))
  have hByIdentity_528 : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := hDS (e.up π) (f (e.lo π) k) k hk
    have h1 : (matrixInProof_118 A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [hAevalIdentity_31, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have hESImpl : ∀ α j k, k ∉ S → matrixInProof_148 e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (hByIdentity_528 π k hc.2)
      fin_cases i
      · show matrixInProof_148 e h η lam A f (e.up π) j k = 0
        rw [matrixIdentity_628 e h η lam A f π j k, if_neg hc]
        exact hDS _ j k hk
      · show matrixInProof_148 e h η lam A f (e.lo π) j k = 0
        rw [matrixIdentity_563 e h η lam A f π j k, if_neg hc]
        exact hDS _ j k hk
    · push_neg at hα
      rw [matrixIdentity_756 e h η lam A f α hα]
      exact hDS α j k hk
  have hP : BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f α j k : ℝ) ^ 2 := by
    unfold BoxTileEstimates.rangeIoi_4 ofApply
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => rangeIoiEqRange hh hValueNonneg_21 sc.n (matrixInProof_118 A f α) S (hDS α)
  have hP' : BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_148 e h η lam A f α j k : ℝ) ^ 2 := by
    unfold BoxTileEstimates.rangeIoi_4 ofApply
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      rangeIoiEqRange hh hValueNonneg_21 sc.n (matrixInProof_148 e h η lam A f α) S (hESImpl α)
  have htermImpl : ∀ π k j,
      ((matrixInProof_118 A f (e.up π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((matrixInProof_118 A f (e.lo π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [matrixIdentity_628 e h η lam A f π j k, matrixIdentity_563 e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, hc2Impl⟩ := hc
      have hu : (matrixInProof_118 A f (e.up π) j k : ℝ) = A := by
        rw [hAevalIdentity_31, if_pos (by omega), mul_one]
      have hl : (matrixInProof_118 A f (e.lo π) j k : ℝ) = 0 := by
        rw [hAevalIdentity_31, if_neg (by omega), mul_zero]
      have hφA : InjectiveElimCondition.existsMatrixTrace h η lam k ≤ matrixInProof_118 A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [hLe_133 k (hByIdentity_528 π k hc2Impl)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have hSumMemRange_4 : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.valuationLeOne_2 (e.up π) k
      have := hH.natAbsLeSubgroup
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_148 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_148 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((matrixInProof_118 A f (e.up π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((matrixInProof_118 A f (e.lo π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((matrixInProof_118 A f (e.up π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((matrixInProof_118 A f (e.lo π) j k : ℝ) ^ 2 - (matrixInProof_148 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => htermImpl π k j, hSumMemRange_4 π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z hZImpl
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply hZImpl
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have hSumEqBy_18 : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z hZImpl
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg hZImpl
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_148 e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [matrixIdentity_756 e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f α j k : ℝ) ^ 2 with hQEqAdd
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_148 e h η lam A f α j k : ℝ) ^ 2 with euclideanDomainInProof
  set subgroupInProof_8 := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0) with lamInProof_134
  have hAevalGtElim : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hSubgroupEqSumNonneg : 0 ≤ subgroupInProof_8 := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact logNonneg_7 (hConstantCoeffEqZero k) (by linarith [hLe_133 k hk])
    · exact le_refl 0
  have hCoeffIdentity : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (hSumEqBy_18 (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.valuationLeOne_2 (e.up π) k
        have := hH.natAbsLeSubgroup
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (matrixInProof_118 A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [hAevalIdentity_31, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSubgroupEqBy_2 : subgroupInProof_8 ≤ 7 / 16 * Q := by
    calc subgroupInProof_8 ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact clogLeExp hA2 (hConstantCoeffEqZero k) (hLe_133 k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left hCoeffIdentity (by norm_num)
  have hXLeMax : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (matrixInProof_118 A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (matrixInProof_118 A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (matrixInProof_118 A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [hAevalIdentity_31]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := rangeLeM (hH.valuationLeOne_2 α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have hExpEqCeilLtAddOne_2 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => hXLeMax α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [matrixEqIco _ (hH.valuationLeOne_2 (e.up π)), matrixEqIco _ (hH.valuationLeOne_2 (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.finsuppEqAdd π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) - 2 * (InjectiveElimCondition.existsMatrixTrace h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have hExpIdentity_21 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have hsp2 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact lamLeAdd_2 hValueNonneg_21 hh (NNReal.coe_nonneg A) hA1 (hConstantCoeffEqZero k) (hlφ k) (hE1 k hk) (Real.exp_pos _) hExpIdentity_21 hsp2
    · have hpos := mul_pos (mul_pos hh hValueNonneg_21) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) hValueNonneg_21)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * subgroupInProof_8 / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [lamInProof_134, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have hRHSImpl : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hCardEqCardLeOfInjective_2 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have hMulNonneg_6 : 0 ≤ h * η := (mul_pos hh hValueNonneg_21).le
  have hc2Impl := mulBoundInProof_247 hMulNonneg_6 hcard (Nat.cast_nonneg (Fintype.card Pl)) hCardEqCardLeOfInjective_2
  have hAddBound_19 : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrtBound_47 hValueNonneg_21.le hAddBound_19
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hValueNonneg_21.le)
  · exact mulBoundInProof_146 hValueNonneg_21.le hExpEqCeilLtAddOne_2 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * subgroupInProof_8 / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, hRHSImpl, hc2Impl]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
