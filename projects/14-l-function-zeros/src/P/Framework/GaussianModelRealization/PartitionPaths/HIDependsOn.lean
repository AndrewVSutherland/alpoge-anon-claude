module

public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory

theorem sizeCarrierIdentity_2 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (P : Γ → Prop) : eventProbability (fun ω => P (Z ω)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x : SizeCarrier_2 I => P (Z (extendByZero I x)) :=
  submoduleSizeUnivEq fun _ _ hxy ↦ by simp only [h hxy]

theorem sizeCarrierIdentity {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    H Z = ContinuousDifferentiableCondition.H fun x : SizeCarrier_2 I => Z (extendByZero I x) := by
  classical
  unfold H ContinuousDifferentiableCondition.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (sizeCarrierIdentity_2 h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [ContinuousDifferentiableCondition.degreeOfEqMinpoly])

theorem dependsOnInProof_9 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {S : Set MixedAlphabetIndex} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (pairVariables Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end ExportDependsOnTheory

open ExportDependsOnTheory

theorem setoidIdentity_13 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [sizeCarrierIdentity h, sizeGtQuotient]
  exact ContinuousDifferentiableCondition.leAntisymmUnfoldEq fun _ _ ↦ Quotient.eq

theorem valueNonneg_20 (Z : MixedSampleSpace → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (valueNonneg_6 _) (oneBound_8 _)

theorem IsUniformLocal.H [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [sizeCarrierIdentity hI]
  exact ContinuousDifferentiableCondition.logIdentity_4 fun a ↦ (sizeCarrierIdentity_2 hI (· = a)).symm.trans (hu a)

theorem logIdentityCardBoundLe {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [sizeCarrierIdentity hI, sizeCarrierIdentity fun x y hxy ↦ h' x y (hI hxy)]
  exact ContinuousDifferentiableCondition.leAntisymmLe fun _ _ hxy ↦ h' _ _ hxy

private theorem existsDependsOn_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset MixedAlphabetIndex, DependsOn Z (K : Set MixedAlphabetIndex) ∧ DependsOn Z' (K : Set MixedAlphabetIndex) :=
  let ⟨I, hI⟩ := hZImpl; let ⟨J, hJImpl⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), hJImpl.mono (by simp)⟩

theorem addBound_24 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    H (pairVariables Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := existsDependsOn_2 h h'
  rw [sizeCarrierIdentity (dependsOnInProof_9 hK hK'), sizeCarrierIdentity hK, sizeCarrierIdentity hK']
  exact ContinuousDifferentiableCondition.addBound_24 _ _

theorem Indep.H {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : H (pairVariables Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := existsDependsOn_2 h.1 h.2.1
  have hP := dependsOnInProof_9 hK hK'
  rw [sizeCarrierIdentity hP, sizeCarrierIdentity hK, sizeCarrierIdentity hK']
  refine ContinuousDifferentiableCondition.addIdentity_173 fun a b => ?_
  rw [← sizeCarrierIdentity_2 hK (· = a), ← sizeCarrierIdentity_2 hK' (· = b), ← h.2.2 a b]
  exact (sizeCarrierIdentity_2 hP fun p => p.1 = a ∧ p.2 = b).symm

theorem subLeBinEntropy {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (pairVariables Z Z') - H Z' ≤
      Real.binEntropy (eventProbability fun ω => Z ω ≠ Z' ω) + (eventProbability fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := existsDependsOn_2 h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (extendByZero K x)
  have hR : Set.range (fun x => Z (extendByZero K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨submoduleSize K ω, submoduleSizeIdentity hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have differentiableOnEqExp : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := ContinuousDifferentiableCondition.binEntropyBound_4 (fun x => Z (extendByZero K x)) (fun x => Z' (extendByZero K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := dependsOnInProof_9 hK hK'
  simp only [ContinuousDifferentiableCondition.negMulLogInProof_2, id] at hF
  rw [sizeCarrierIdentity hP, sizeCarrierIdentity hK', sizeCarrierIdentity_2 hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left differentiableOnEqExp
    (ContinuousDifferentiableCondition.valueNonneg_6 fun x => Z (extendByZero K x) ≠ Z' (extendByZero K x))]

theorem binEntropyBound_2 [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (eventProbability fun ω => Z ω ≠ c₀) +
      (eventProbability fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := ContinuousDifferentiableCondition.binEntropyBound (fun x => Z (extendByZero K x)) (fun _ => ()) fun _ => c₀
  have h0 := ContinuousDifferentiableCondition.logBound_3 fun _ : SizeCarrier_2 K => ()
  simp [ContinuousDifferentiableCondition.negMulLogInProof_2] at hF h0
  rw [sizeCarrierIdentity hK, sizeCarrierIdentity_2 hK fun c => c ≠ c₀]
  linarith [ContinuousDifferentiableCondition.leAntisymmLe (Y := fun x => Z (extendByZero K x)) (Z := fun x => (Z (extendByZero K x), ()))
    fun _ _ => congrArg Prod.fst]

end ArithmeticProofFramework.ResidueGeometry
