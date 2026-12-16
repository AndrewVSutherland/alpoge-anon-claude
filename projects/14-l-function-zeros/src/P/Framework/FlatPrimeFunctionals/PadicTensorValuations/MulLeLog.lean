module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PowLeLog

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

theorem factorsThroughCMFieldPropertiesLe {Y Y' : SamplePartition BinaryIndex} (h : Y ≤ Y') : logUniv_2 Y' I j ≤ logUniv_2 Y I j := by
  cases isEmpty_or_nonempty (UniformDyadicSample I j)
  · simp [logUniv_2]
  unfold logUniv_2
  have hf : (UniformDyadicSample.lab Y' : UniformDyadicSample I j → OnePointZModCondition I j).FactorsThrough (UniformDyadicSample.lab Y) :=
    fun _ _ => UniformDyadicSample.labIdentity_7 h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (UniformDyadicSample.lab Y) (UniformDyadicSample.lab Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrableOnGtIoi_9 {x : PartitionPath BinaryIndex} (hx : x.IsFiltrationOn I) (j : ℕ) :
    IntegrableOn (fun t => logUniv_2 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logUniv_2 (x t) I j := fun _ _ h => factorsThroughCMFieldPropertiesLe (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    logUnivEqZero]

theorem logIdentity_46 (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    ioiLogUniv x I j = (∫ t in Set.Ioi (0 : ℝ), logUniv_2 (x (t * (derivMemW j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => logUniv_2 (x t) I j) 0 (inv_pos.2 (valuePos_10 j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, ioiLogUniv]
  ring

theorem mulLeLog_4 (hx : ∀ c, (s.x c).IsFiltrationOn I) {M : ℝ} (hM0Impl : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) ≤
      ∑ c, inlInr_17 τ c * ioiLogUniv (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := valuePos_10 j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * derivMemW j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => inlInr_17 τ c * logUniv_2 (s.x c (t * (derivMemW j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => logUniv_2 (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrableOnGtIoi_9 (hx c) j)).const_mul _
  have coeffInProof_62 : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * derivMemW j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [ioiLog, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (coeffInProof_62.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [logNonneg_9 _ _, le_rfl]
    · split_ifs with hte
      · have hMulEqBy_147 : t * (derivMemW j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * derivMemW j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (logBound_136 hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (factorsThroughCMFieldPropertiesLe ((hx c).mono hMulEqBy_147)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * derivMemW j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg hM0Impl hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (inlInr_17 τ c * ioiLogUniv (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, logIdentity_46]
    ring
  rw [integral_add coeffInProof_62 hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [expBound_2 j, mul_nonneg hM0Impl hL]

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
