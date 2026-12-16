module
public import P.GaloisResidueFamilies.GaloisStepSchedules.AlgebraMapValuationSubringLabSize
public import P.GaloisResidueFamilies.GaloisStepSchedules.CardSubmoduleCondition
public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
public import P.GaloisResidueFamilies.GaloisStepSchedules.AlgebraMap
public import P.GaloisResidueFamilies.GaloisStepSchedules.LocStrictBound
public import P.GaloisResidueFamilies.GaloisStepSchedules.ExpIdentityEqUnpairPair
public import P.GaloisResidueFamilies.GaloisStepSchedules.LamBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisPrimeEstimates.PrimeDigitElements.DNotMemAdjoin

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem depthLeLam (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p₀ : valuationSubringInProof L)
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : ℕ → (L ≃ₐ[ℚ] L)) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (m : ℕ)
    (C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixInProof_11 : ℕ) (B : ℝ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B),
    1 ≤ m → m ≤ sc.n → CardSubmoduleCondition_5 c₀ w S → AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab →
    (∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) →
    (∀ k < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition w sc m (G.M k)) →
      dist (S.isUnitIffEval (g.β.toNNReal • spanRange_19 ℛ G C.coneAckMembershipNe)) (S.isUnitIffEval (g.β.toNNReal • spanRange_14 ℛ G C.coneAckMembershipNe)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := CardLeToExtTheory.existsToExtValuationSubring_3 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (CardLeToExtTheory.lamBound_54 c w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hR hF hT hA k hk).1

theorem existsToExtValuationSubring_2 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p₀ : valuationSubringInProof L)
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : ℕ → (L ≃ₐ[ℚ] L)) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (m : ℕ)
    (C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixInProof_11 : ℕ) (B : ℝ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B),
    1 ≤ m → m ≤ sc.n → CardSubmoduleCondition_5 c₀ w S → AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab →
    (∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) →
    (∀ k < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition w sc m (G.M k)) →
    ∀ ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ConstAlgebraMapMemCondition = G.R ∨ ∃ j < G.N, ConstAlgebraMapMemCondition = G.unpairPair j) →
    ∀ γ : mixedRenamingGroup, (∀ k < G.n, moveVar γ (G.X k) = w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 ConstAlgebraMapMemCondition o) →
      dist (S.isUnitIffEval (g.β.toNNReal • (γ • spanRange_14 ℛ G C.coneAckMembershipNe))) (S.isUnitIffEval (g.β.toNNReal • spanRange_14 ℛ G C.coneAckMembershipNe)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := CardLeToExtTheory.existsToExtValuationSubring_3 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hR hF hT hA ConstAlgebraMapMemCondition hValueEqZero_16 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hn0Impl | hnpos
  · have h0 : spanRange_14 ℛ G C.coneAckMembershipNe = 0 := by simp [spanRange_14, hn0Impl, boxSum]
    rw [h0, valueEqZero_4]
    simp [hn0Impl]
  have toAffinePoint : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → boxSum s u = boxSum s u' := by
    intro s u u' h
    unfold boxSum
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, hLocIdentity_76, hLocIdentity_77⟩ := CardLeToExtTheory.locStrictBound w G ConstAlgebraMapMemCondition hValueEqZero_16
  let ν : w.W.M.F → S.X := fun y => S.isUnitIffEval (g.β.toNNReal • y)
  have hHnpos : ∀ (h : mixedRenamingGroup) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.isUnitIffEval (g.β.toNNReal • h • y) = h • S.isUnitIffEval (g.β.toNNReal • y)
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.subgroupEquivNatAbsEq]
    exact ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq S h (g.β.toNNReal • y)
  let x₀ := spanRange_14 ℛ G C.coneAckMembershipNe
  let S₀ := CardLeToExtTheory.spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (CardLeToExtTheory.zMod_18 w 0 ConstAlgebraMapMemCondition)) 0
  let S₁ := CardLeToExtTheory.spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (CardLeToExtTheory.zMod_18 w 1 ConstAlgebraMapMemCondition)) 0
  let P₁ := boxSum (Finset.range G.n) fun j => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j)))
  have hTopEqPosOfNeZero : G.small (CardLeToExtTheory.zMod_18 w 0 ConstAlgebraMapMemCondition) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [CardLeToExtTheory.zMod_18]
  have initInProof_2 : ∀ j < G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have hCardIdentity_4 : γ₀ • x₀ = S₀ := by
    show γ₀ • boxSum _ _ = CardLeToExtTheory.spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (CardLeToExtTheory.zMod_18 w 0 ConstAlgebraMapMemCondition)) 0
    rw [spanIdentity_2, CardLeToExtTheory.spanRangeEqSpan_2]
    refine toAffinePoint fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (initInProof_2 j hj') (hA j hj').1 γ₀ (G.X j) (G.unpairPairValuationIdentity hj'), hLocIdentity_76 j hj', hTopEqPosOfNeZero]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • boxSum _ _ = _
    rw [spanIdentity_2, spanIdentity_2]
    refine toAffinePoint fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.unpairPairValuationIdentity hj'
    rw [ℛ.eqv (initInProof_2 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (initInProof_2 j hj') (hA j hj').1 γ₀ _ (hu.locInProof γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hCardIdentity_4, hHnpos γ₀ (γ • x₀), hHnpos γ₀ x₀]
    exact ((S.aevalEqValuationSubring.isometryInProof_3 γ₀).dist_eq _ _).symm
  have finsuppSingle_53 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (CardLeToExtTheory.spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (CardLeToExtTheory.zMod_18 w c' ConstAlgebraMapMemCondition)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (CardLeToExtTheory.lamBound_54 c w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hF hT hA).2 ConstAlgebraMapMemCondition hValueEqZero_16 c' hc'
      fun k hk => (hc w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hR hF hT hA k hk).2 ConstAlgebraMapMemCondition hValueEqZero_16 c' hc'
  have hnuImpl : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    CardLeToExtTheory.expIdentityEqUnpairPair c w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hF hT hA hnpos ConstAlgebraMapMemCondition hValueEqZero_16 γ γ₀ hγ hLocIdentity_77
  have h1 := finsuppSingle_53 1 (Or.inr rfl)
  have h0 := finsuppSingle_53 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.valuePos.le
  have hBEqMul : 0 ≤ g.β := g.hValuePos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add hnuImpl h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he hBEqMul]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ArtinLSeries.ResidueInvariance
