module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Target

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I') (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I')}

abbrev DualNumberFilterCondition_2 (F F' : Flat) (I I' : Finset BinaryIndex) (r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I') (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I')) :
    Prop :=
  TagMatrixCondition_3 F (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (fun c z => (cMFieldProperties_4 F' I c.1 z).mul (cMFieldProperties_4 F' I' c.2 z))
    (fun k z => (evalEqZero_3 F I k.1 z).mul (evalEqZero_3 F I' k.2 z)) r

theorem maxIdentityMaxSelfGt {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {u' : C' → ∀ σ, mvPolynomialMatrix (ℬ σ)} (h : TendstoIdealMembershipCondition 𝒰 u) (h' : TendstoIdealMembershipCondition 𝒰 u') :
    TendstoIdealMembershipCondition 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [mvPolynomialMatrix.maxIdentity_4, max_self] using (h c.1).max (h' c.2)

theorem existsDualNumberOnePos_2 (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (I I' : Finset BinaryIndex) :
    ∃ r, DualNumberFilterCondition_2 F F' I I' r ∧ r.LocSubmoduleCondition_2 :=
  existsDataAtToNNReal F dualNumber_2 one_pos _ _ (maxIdentityMaxSelfGt dualNumberFilter_4 dualNumberFilter_4)
    (maxIdentityMaxSelfGt dualNumberFilter dualNumberFilter) fun c k => by
      obtain ⟨B, hB⟩ := dualNumberLeB hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := dualNumberLeB hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [mulIdentity_69]
      exact mul_le_mul hz.1 hz.2 (kroneckerMapTraceEnd.valueNonneg_16 ..) ((kroneckerMapTraceEnd.valueNonneg_16 ..).trans hz.1)

theorem DualNumberFilterCondition_2.matrixGeneralLinearGroup (hm : ExpMulCondition F F') (h : DualNumberFilterCondition_2 F F' I I' r) :
    DualNumberFilterCondition_2 F' F I I' r.matrixGeneralLinearGroup := by
  intro ι κ _ _ b a m
  have h' := TagMatrixCondition_3.matrixGeneralLinearGroup hm @h b a m
  simp only [eqvEq_2, eIdentityEq] at h'
  exact h'

theorem DualNumberFilterCondition_2.extendCondAevalIff_2 (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition_2 F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x)
    (hσ : 0 < valuationBound_22 I x) (b : ℝ) (k : SubmoduleFinrankBoundCondition_2 I') :
    r.TagMatrixCondition_2 (inrExtendCond_2 I x b, k) (extendCond I PartitionPath.zero, k) :=
  TagMatrixCondition_3.extendCondAevalIff_2 F one_pos @h dualNumberFilter (.of_forall fun z => (extendCondAevalIff z).2)
    (by rw [inrIdentity_7 hx hσ]; exact inrNonpos hF _) k

theorem DualNumberFilterCondition_2.extendCondAevalIff_3 (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition_2 F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I' x)
    (hσ : 0 < valuationBound_22 I' x) (b : ℝ) (k : SubmoduleFinrankBoundCondition_2 I) :
    r.TagMatrixCondition_2 (k, inrExtendCond_2 I' x b) (k, extendCond I' PartitionPath.zero) :=
  TagMatrixCondition_3.extendCondAevalIff_3 F one_pos @h dualNumberFilter (.of_forall fun z => (extendCondAevalIff z).2)
    (by rw [inrIdentity_7 hx hσ]; exact inrNonpos hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}
  {a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}

def adjoinIdentity_11 (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldProperties_2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (cMFieldProperties_2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def adjoinIdentity_13 (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => ((cMFieldProperties_2 I j (b k).c.1).mul (cMFieldProperties_2 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((cMFieldProperties_2 I j (a i).c.1).mul (cMFieldProperties_2 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2)
  (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2)
include hb ha

theorem tendstoGtTag_2 {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h₀ : TagMatrixCondition_4 F r₀) :
    Tendsto (adjoinIdentity_11 F I I' b a m) elimDistinct
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem DualNumberFilterCondition_2.tendstoGtAdjoinIdentity_2 (h : DualNumberFilterCondition_2 F F' I I' r) :
    Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => adjoinIdentity_13 F I I' b a m z.2.2.2) dualNumber_2
      (𝓝 (r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b)
        (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => leAntisymmEq one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, extendCondIdentity (hb k).1, extendCondIdentity (hb k).2]
    exact eqvInProof_2 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqvInProof_11 (eqvInProof_19 (extendCondEqv (ha i).1 z) (extendCondEqv (ha i).2 z)) _

theorem adjoinIdentityBound_12 (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    adjoinIdentity_11 F I I' b a m j ≤ η * adjoinIdentity_13 F I I' b a m j ∧
      adjoinIdentity_13 F I I' b a m j ≤ η * adjoinIdentity_11 F I I' b a m j :=
  atTopInProof_2 F hd b a m hb ha hη

theorem DualNumberFilterCondition_2.tagIdentity_2 {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : DualNumberFilterCondition_2 F F' I I' r)
    (h₀ : TagMatrixCondition_4 F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b) (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.tendstoGtAdjoinIdentity_2 m hb ha
  have hY := (tendstoGtTag_2 m hb ha h₀).comp tendstoGtDualNumber
  have logHeightLeFinrank := fun {η : ℝ} (hη : 1 < η) =>
    tendstoGtDualNumber_2.eventually (adjoinIdentityBound_12 (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((logHeightLeFinrank hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((logHeightLeFinrank hη).mono fun _ h => h.1)

end cover

theorem IndepCondition.hFExistsFlat {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : IndepCondition F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (MatrixTagMatrixData r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := existsDualNumberOnePos S.mirror S.evalDistinct_2 S.mirrorInProof_2 I
  obtain ⟨r₂, h₂, s₂⟩ := existsDualNumberOnePos S.mirror S.evalDistinct_2 S.mirrorInProof_2 I'
  obtain ⟨r, h, s⟩ := existsDualNumberOnePos_2 S.mirror S.evalDistinct_2 S.mirrorInProof_2 I I'
  have hNeInProof : ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)),
      Nonempty (UniformDyadicSample I z.2.2.2) ∧ Nonempty (UniformDyadicSample I' z.2.2.2) :=
    ((dualNumberFilter_2 I).and (dualNumberFilter_2 I')).mono fun _ h =>
      ⟨UniformDyadicSample.nonempty_of_isPushforward h.1, UniformDyadicSample.nonempty_of_isPushforward h.2⟩
  exact ⟨{
    A := S.valuationEqAlgebraMap h₁ s₁
    B := S.valuationEqAlgebraMap h₂ s₂
    r := r
    matrixInProof_95 := s
    mul := TagMatrixCondition_3.mul F one_pos @h₁ @h₂ @h dualNumberFilter_4 dualNumberFilter dualNumberFilter_4
      dualNumberFilter hNeInProof
    agree := fun b a m hb ha => DualNumberFilterCondition_2.tagIdentity_2 m hb ha @h S.mirrorInProof hd
    aevalIff_25 := fun x b u' hx hσ => PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose
      (DualNumberFilterCondition_2.extendCondAevalIff_2 S.mirrorInProof_2 (DualNumberFilterCondition_2.matrixGeneralLinearGroup S.mirror @h) hx hσ (-b) u')
    aevalIff_28 := fun x b u hx hσ => PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose
      (DualNumberFilterCondition_2.extendCondAevalIff_3 S.mirrorInProof_2 (DualNumberFilterCondition_2.matrixGeneralLinearGroup S.mirror @h) hx hσ (-b) u)
    extendCondAevalIff_2 := fun x b τ' hx hσ => DualNumberFilterCondition_2.extendCondAevalIff_2 S.evalDistinct_2 @h hx hσ b τ'
    extendCondAevalIff_3 := fun x b τ hx hσ => DualNumberFilterCondition_2.extendCondAevalIff_3 S.evalDistinct_2 @h hx hσ b τ }⟩

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
