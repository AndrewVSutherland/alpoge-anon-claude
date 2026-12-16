import P.MumfordTateHeights.SymplecticBlockEmbeddings.IdealEqFinrank
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction (intermediateFieldInProof_2 L SSImpl subalgebraInProof_6 onePoint_2 MatrixDetCondition MvPolynomialIdealCondition OfFunCondition_2 M3Impl zeroLocusGt fderivEqZero matrixInProof_8 idealMvPolynomial addSubgroupInProof_5 subalgebraIffIdeal idealIff_2 subgroupGtArithmeticAction iffPosOfDvdOfPosCastNeZero subringInProof_5 Bd matrixInProof_154 matrixInProof_157 jTransposeJSquared)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u : ℕ → matrixSymplecticGroup (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def rankIdentity (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem termIdentity_5 (T : Pt (g + r)) (y : idealMvPowerSeries_2 (g + r) → ℚ) : linearIndependentEqInl T y = ∑' n, ThetaGaloisAction.term T (fun i => (y i : ℂ)) (rankIdentity r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      zeroLocusGt (rankIdentity r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [rankIdentity, ThetaGaloisAction.matrixMatrixEq, sub_eq_add_neg]
  simp only [this, ThetaGaloisAction.term]
  congr 1
  generalize zeroLocusGt (rankIdentity r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem summableGtTerm_3 (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℂ) : Summable fun n => ‖ThetaGaloisAction.term T y (rankIdentity r n)‖ := by
  have : ∀ z n, ThetaGaloisAction.inrIdentityIntermediateField T z (rankIdentity r n) = ThetaGaloisAction.inrIdentityIntermediateField (rankLeMinpoly T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [ThetaGaloisAction.inrIdentityIntermediateField, dotProduct, mulVec, Fin.sum_univ_add, rankIdentity, rankLeMinpoly, ThetaGaloisAction.matrixMatrixEq]
  simp only [ThetaGaloisAction.inlEqMonomial hT.1, norm_mul, this]; exact (ThetaGaloisAction.summableGtNorm_4 hT.2 _).mul_left _
def EEImpl (g₁ r₁ g r : ℕ) : idealMvPowerSeries_2 (g₁ + r₁) ⊕ idealMvPowerSeries_2 (g + r) ≃ idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g₁ r₁ g r).sumCongr (elimBoxEq g₁ r₁ g r))
theorem fromBlocksIdentity_8 {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) (p q) :
    rootMultiplicityEqD A B (EEImpl g₁ r₁ g r p) (EEImpl g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((EEImpl g₁ r₁ g r).symm _) ((EEImpl g₁ r₁ g r).symm _) = _
  simp
theorem inlIdentity_85 (i) : EEImpl g₁ r₁ g r (.inl (.inl i)) = .inl (elimBoxEq g₁ r₁ g r (.inl i)) := rfl
theorem inlEqInr_9 (i) : EEImpl g₁ r₁ g r (.inl (.inr i)) = .inr (elimBoxEq g₁ r₁ g r (.inl i)) := rfl
theorem inrEqInl_7 (i) : EEImpl g₁ r₁ g r (.inr (.inl i)) = .inl (elimBoxEq g₁ r₁ g r (.inr i)) := rfl
theorem inrIdentity_57 (i) : EEImpl g₁ r₁ g r (.inr (.inr i)) = .inr (elimBoxEq g₁ r₁ g r (.inr i)) := rfl
theorem inlIdentity_71 {s : Pt (g₁ + r₁)} (hs : s ∈ detEqUniv g₁ r₁) (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r)) → ℚ) :
    linearIndependentEqInl (boundedDegreeMembership s T) y = linearIndependentEqInl s (fun i => y (EEImpl g₁ r₁ g r (.inl i))) * linearIndependentEqInl T fun i => y (EEImpl g₁ r₁ g r (.inr i)) := by
  rw [termIdentity_5, termIdentity_5, termIdentity_5, tsum_mul_tsum_of_summable_norm (summableGtTerm_3 hs _) (summableGtTerm_3 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, rankIdentity (r₁ + r) (Fin.appendEquiv g₁ g n) (elimBoxEq g₁ r₁ g r (.inl i)) = rankIdentity r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [rankIdentity, elimBoxEq]
  have e2 : ∀ i, rankIdentity (r₁ + r) (Fin.appendEquiv g₁ g n) (elimBoxEq g₁ r₁ g r (.inr i)) = rankIdentity r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [rankIdentity, elimBoxEq]
  simp only [ThetaGaloisAction.term, ← ThetaGaloisAction.addEqMul, dotProduct, mulVec, ← (elimBoxEq g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, boundedDegreeMembership,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, ThetaGaloisAction.matrixMatrixEq,
    Function.comp, e1, e2, inlIdentity_85, inlEqInr_9, inrEqInl_7, inrIdentity_57]
  congr 1; ring
theorem coreCondition_52 {N : ℕ} {A A' : matrixSymplecticGroup (g₁ + r₁) ℤ} {B B' : matrixSymplecticGroup (g + r) ℤ} (h : CoreCondition N A A') (h' : CoreCondition N B B') :
    CoreCondition N (rootMultiplicityEqD A B) (rootMultiplicityEqD A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (EEImpl g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (EEImpl g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, fromBlocksIdentity_8, fromBlocksIdentity_8]
  exacts [h p q, by simp, by simp, h' p q]
theorem fromBlocksIdentity_32 (A : matrixSymplecticGroup (g₁ + r₁) ℤ) (B : matrixSymplecticGroup (g + r) ℤ) :
    rootMultiplicityEqD A B = (fromBlocks A 0 0 B).submatrix (EEImpl g₁ r₁ g r).symm (EEImpl g₁ r₁ g r).symm := rfl
theorem mulIdentity_378 (A A' : matrixSymplecticGroup (g₁ + r₁) ℤ) (B B' : matrixSymplecticGroup (g + r) ℤ) : rootMultiplicityEqD A B * rootMultiplicityEqD A' B' = rootMultiplicityEqD (A * A') (B * B') := by
  rw [fromBlocksIdentity_32, fromBlocksIdentity_32, fromBlocksIdentity_32, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem fromBlocksTransposeSurjectiveEq (A : matrixSymplecticGroup (g₁ + r₁) ℤ) (B : matrixSymplecticGroup (g + r) ℤ) : (rootMultiplicityEqD A B)ᵀ = rootMultiplicityEqD Aᵀ Bᵀ := by simp [rootMultiplicityEqD, fromBlocks_transpose]
theorem addIdentity_706 (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = rootMultiplicityEqD (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (EEImpl g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (EEImpl g₁ r₁ g r).surjective q
  rw [fromBlocksIdentity_8]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, inlIdentity_85, inlEqInr_9, inrEqInl_7, inrIdentity_57, one_apply, -zsmul_eq_mul]
theorem srcTgtGt (l1 : coefficientNormImpl) (hCardBound_3 : LieCondition) (b1Impl : B1Impl) (m : SrcTgtPureClsData σ T T' u) {s s' : Pt (g₁ + r₁)} {u₁ : ℕ → matrixSymplecticGroup (g₁ + r₁) ℤ}
    (m₁ : SrcTgtPureClsData σ s s' u₁) : SrcTgtPureClsData σ (boundedDegreeMembership s T) (boundedDegreeMembership s' T') fun N => rootMultiplicityEqD (u₁ N) (u N) := by
  have a := ((hCardBound_3 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((hCardBound_3 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine hTInrIff l1 b1Impl a b (ofAddIdentity b1Impl a b (fun N N' p q => coreCondition_52 (m₁.zModIdentity N N' p q) (m.zModIdentity N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = EEImpl g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [inlEqInr_9, elimBoxEq]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = EEImpl g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [inrIdentity_57, elimBoxEq]
    ext x
    obtain ⟨x, rfl⟩ := (EEImpl g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, fromBlocksIdentity_8]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, fromBlocksIdentity_8]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [addIdentity_706 k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), addIdentity_706, one_smul, one_smul, fromBlocksTransposeSurjectiveEq, mulIdentity_378, mulIdentity_378]
    exact coreCondition_52 (subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 h4).trans (by
      rw [ThetaGaloisAction.matrixZModEqZMod, ThetaGaloisAction.matrixZModEqZMod, ThetaGaloisAction.zModEqB hN (h3.symm.trans h1)]))) h2
  · rw [inlIdentity_71 m₁.src m.src, inlIdentity_71 m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (EEImpl g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (EEImpl g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (EEImpl g₁ r₁ g r).sum_comp, fromBlocksIdentity_8, Fintype.sum_sum_type (α₁ := idealMvPowerSeries_2 (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem tSrc (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hCardBound_3 : LieCondition) (b1Impl : B1Impl) : CoreConditionTCondition := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => hTInrIff l1 b1Impl m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => srcTgtGt l1 hCardBound_3 b1Impl m m₁, fun _ D => pullEqCoeffMembership l1 maxLeMaxRightMap b1Impl m D⟩,
    fun γ a b _ hT => ringEquivGt_3 l1 l2Impl prodEqMul maxLeMaxRightMap b1Impl γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (valuationBound b1Impl m).fderivIdentity (subgroupGtArithmeticAction l1 m.pure.tgt)
    refine ⟨_, reindexGt l1 b1Impl m.tgt m.src a, fun N hN => expSymIffCoreCondition.1 (subalgebraIffIdeal.2 ?_)⟩
    rw [mulIdentity_492, reindexEqA, map_mul, (b N hN).1, s3Impl, submatrix_one_equiv, map_one]
  · simp only [mulIdentity_492]
    exact ⟨(valuationBound b1Impl m).am.trans (valuationBound b1Impl m').am, fun N j => (((valuationBound b1Impl m').row N).mul _ j).trans ((valuationBound b1Impl m).row N j)⟩

end OptimalSubvarieties.G
