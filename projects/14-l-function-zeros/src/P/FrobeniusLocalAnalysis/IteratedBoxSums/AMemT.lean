module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Spec
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem measureRealMonoLe_5 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

theorem univBound_20 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), eventProbability (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem addBound_662 {q : ℕ} [NeZero q] {Y : MixedSampleSpace → ZMod q} (hY : IsUniformLocal Y) (M : ℕ) :
    eventProbability (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem hkREqGt (F : E.LocalLogConditionRLeTopLeData) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    IsUniformLocal (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.matrixZModZModGt k hk'
  have h2 := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule h)
  have h3 := ((iffCardSubmoduleIndep (E := fun (i : Fin (F.S.r + 1 - k)) (o : MixedSampleSpace) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : IsUniformLocal (F.X.X k) := h3
  exact ((iffCardSubmoduleIndep (E := fun (j : E.w.D) (o : MixedSampleSpace) => F.X.X k o j)).1 h5).1 c

theorem aMemT (F : E.LocalLogConditionRLeTopLeData) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X' k) o ≠ E.w.submoduleInProof_5 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.submoduleInProof_5 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with hMdefImpl
  have hsub : ∀ o, E.w.submoduleInProof_5 1 (F.X.X' k) o ≠
      E.w.submoduleInProof_5 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.submoduleInProof_5 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have hvalImpl : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [LocalImpl.ZeroEmodSubEmodTheory.RedData.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, hvalImpl, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc eventProbability _ ≤ eventProbability (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        measureRealMonoLe_5 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), eventProbability (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        univBound_20 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => addBound_662 (hkREqGt F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [hMdefImpl]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.algebraMapInProof := hd.trans E.w.cardLeAlgebraMap
          have hc3 : 1 ≤ E.w.algebraMapInProof ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
