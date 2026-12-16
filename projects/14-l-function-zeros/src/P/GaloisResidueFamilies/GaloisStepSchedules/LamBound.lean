module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
public import P.GaloisResidueFamilies.GaloisStepSchedules.AIdentity
public import P.GaloisResidueFamilies.GaloisStepSchedules.ArtinLSeries
public import P.GaloisResidueFamilies.GaloisStepSchedules.ExistsMatrixTrace

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.CardLeToExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valueEqZero_1341 {g : TendstoFinsetSumCondition} {n R : ℕ} {lab : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : LabLogPosExpSizeLeData g n R lab ϑ) :
    C.coneAckMembershipNe 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).of_applyInProof k μ = 0
  unfold DepTauCardDepData.of_applyInProof
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.yEqZero τ i, if_neg (by omega)]

theorem expIdentityIdentity_31 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {matrixInProof_11 : ℕ} {B : ℝ} (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (a : MeasurableBddAboveCarrier L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : MixedSampleSpace → 𝓞 L) :
    ℛ.fractionRingAlgebraMap a q (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) q (y o)) = ℛ.fractionRingAlgebraMap a q' (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) q' (y o)) := by
  subst hq
  rfl

theorem expIdentityIdentity_23 {w : PairMemDomUpperData L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) q t) = lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) q' t) := by
  subst hq
  rfl

theorem expIdentityGt_17 {w : PairMemDomUpperData L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : MixedSampleSpace → 𝓞 L)
    (hu : IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) q' (y o)) : IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) q (y o) := by
  subst hq
  exact hu

theorem submoduleEqSmall_3 {w : PairMemDomUpperData L} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (top : MixedSampleSpace → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [BasisPrimesNeZeroData.small, hd, BasisPrimesNeZeroData.submoduleInProof_124]
  rw [expIdentityIdentity_23 (w := w) (show G.submoduleInProof_18 k = G.submoduleInProof_18 (G.n - (d + 1)) by rw [hk']), zModIdentity_2]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {matrixInProof_11 : ℕ} {B : ℝ}

theorem unfoldSpanEq (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ)
    [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] {v v' : ℕ → MixedSampleSpace → 𝓞 L} (hvImpl : ∀ j < G.n, v j = v' j) (h : ℕ) :
    spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v h = spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v' h := by
  unfold spanRange_21 boxSum
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [hvImpl j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem depthInProof_17 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {c : ℕ} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L}
    {lab : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : LabLogPosExpSizeLeData g m G.n lab ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab) (hT : ∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r))
    (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] (v : ℕ → MixedSampleSpace → 𝓞 L)
    (hA : ∀ j < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 j) ∧ IntegralIdentityLogCondition w sc m (submoduleMatrixProjectiveVarieties j))
    (hU : ∀ j < G.n, IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 v k (G.submoduleInProof_216 v h k))
      (spanRange_21 ℛ G C.coneAckMembershipNe submoduleMatrixProjectiveVarieties v h) := by
  obtain ⟨σ, hσ⟩ := InjOnOfNodupMapIdxOfGetElemTheory.univEqToList (Finset.range G.n)
  have hOrderOfIdentity : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (InjOnOfNodupMapIdxOfGetElemTheory.sMembership_33 hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.submoduleInProof_18 (σ i) else submoduleMatrixProjectiveVarieties (σ i)
  haveI hq0Impl : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, MixedSampleSpace → expIdentity w.D (q i) := fun i o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (q i) (G.submoduleInProof_216 v h (σ i) o)
  have hvar : ∀ i, (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (X i o)) = G.submoduleInProof_216 v h (σ i) := by
    intro i
    funext o
    show lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (q i) (G.submoduleInProof_216 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [expIdentityIdentity_23 (show q i = G.submoduleInProof_18 (σ i) from if_pos hi)]
      simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_pos hi, zModIdentity_2]
    · rw [expIdentityIdentity_23 (show q i = submoduleMatrixProjectiveVarieties (σ i) from if_neg hi)]
      simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_neg hi]
      exact congrFun (hiv _ (hOrderOfIdentity i)) o
  have hunif : ∀ i, IsUniformLocal (X i) := by
    intro i
    show IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (q i) (G.submoduleInProof_216 v h (σ i) o)
    by_cases hi : σ i < h
    · refine expIdentityGt_17 (show q i = G.submoduleInProof_18 (σ i) from if_pos hi) _ ?_
      have e : (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 (σ i)) (G.submoduleInProof_216 v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_pos hi, zModIdentity_2]
      rw [e]
      exact G.unpairPairValuationIdentity (hOrderOfIdentity i)
    · refine expIdentityGt_17 (show q i = submoduleMatrixProjectiveVarieties (σ i) from if_neg hi) _ ?_
      simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_neg hi]
      exact hU _ (hOrderOfIdentity i)
  have hadm : ∀ i, IntegralIdentityLogCondition w sc m (q i) := fun i => by
    show IntegralIdentityLogCondition w sc m (ite _ _ _)
    split
    · exact (hA _ (hOrderOfIdentity i)).1
    · exact (hA _ (hOrderOfIdentity i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.linearIndependentMemSubmodule 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have hn0Impl : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.submoduleZMod_16 m (fun i => C.coneAckMembershipNe (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have hptImpl : (boxSum Finset.univ fun i => (1 : ℝ≥0) • ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - σ i)) (q i) (X i)) =
      spanRange_21 ℛ G C.coneAckMembershipNe submoduleMatrixProjectiveVarieties v h := by
    show _ = boxSum (Finset.range G.n) fun j => if j < h then ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (G.X j)
      else ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (submoduleMatrixProjectiveVarieties j) fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o)
    rw [InjOnOfNodupMapIdxOfGetElemTheory.spanIdentity_124 hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - σ i)) (q i) (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (q i) (G.submoduleInProof_216 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, expIdentityIdentity_31 ℛ _ (show q i = G.submoduleInProof_18 (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_pos hi, zModIdentity_2]
    · rw [if_neg hi, expIdentityIdentity_31 ℛ _ (show q i = submoduleMatrixProjectiveVarieties (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_neg hi]
  rw [← hptImpl]
  refine ProdMapInjectiveIdTheory.artinLSeries_50 (fun i => G.dNotMemAdjoin k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact InjOnOfNodupMapIdxOfGetElemTheory.injectiveInProof_116 hσ (G.iffBoth hk (hOrderOfIdentity i).le (hOrderOfIdentity j).le hij)
  · intro i τ
    show C.coneAckMembershipNe (G.n - G.inlInr_16 k (G.dNotMemAdjoin k hk (σ i))) τ = (1 : ℝ≥0) • C.coneAckMembershipNe (G.n - σ i) τ
    rw [G.inlInrEqJ hk (hOrderOfIdentity i).le, one_smul]
  · intro α hα τ
    show C.coneAckMembershipNe (G.n - G.inlInr_16 k α) τ = 0
    by_cases hlt : G.inlInr_16 k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := InjOnOfNodupMapIdxOfGetElemTheory.aIdentity_107 hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.inlInrIdentity hk α hlt])
    · rw [show G.n - G.inlInr_16 k α = 0 by omega, valueEqZero_1341]
      rfl
  · intro p
    rw [UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn]
    exact (C.S _ _).measurableConditionOfApply fun i => C.valuationLeOne_2 _ _ i
  · intro i
    rw [G.submoduleIdentity_48 v hk h1 h2 (hOrderOfIdentity i).le]
    exact (hvar i).symm

theorem distLeMul_88 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {c : ℕ} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L}
    {cp : ExtSpecSubgroupEquivToExtData w.toExt} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) {lab : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : LabLogPosExpSizeLeData g m G.n lab ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab)
    (hT : ∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] (v : ℕ → MixedSampleSpace → 𝓞 L)
    (hA : ∀ j < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 j) ∧ IntegralIdentityLogCondition w sc m (submoduleMatrixProjectiveVarieties j))
    (hU : ∀ j < G.n, IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o))) = v j)
    (hLtInProof_13 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 v k (w.submoduleInProof_5 1 (G.X k))) x →
      w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 v k (v k)) x' →
      dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.isUnitIffEval (g.β.toNNReal • spanRange_21 ℛ G C.coneAckMembershipNe submoduleMatrixProjectiveVarieties v 0)) (S.isUnitIffEval (g.β.toNNReal • spanRange_21 ℛ G C.coneAckMembershipNe submoduleMatrixProjectiveVarieties v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine distLeMul_59 S g.β.toNNReal ℛ G C.coneAckMembershipNe submoduleMatrixProjectiveVarieties v (g.β / sc.T) fun k hk => ?_
  have hx := depthInProof_17 ℛ G C hm1 hmn hF hT submoduleMatrixProjectiveVarieties v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := depthInProof_17 ℛ G C hm1 hmn hF hT submoduleMatrixProjectiveVarieties v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.submoduleInProof_216 v (k + 1) k = w.submoduleInProof_5 1 (G.X k) := by
    simp only [BasisPrimesNeZeroData.submoduleInProof_216, if_pos (Nat.lt_succ_self k)]
  have e2 : G.submoduleInProof_216 v k k = v k := by simp only [BasisPrimesNeZeroData.submoduleInProof_216, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact hLtInProof_13 k hk _ _ hx hx'

end ArtinLSeries.ResidueInvariance.CardLeToExtTheory

namespace ArtinLSeries.ResidueInvariance.CardLeToExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lamBound_54 (c : ℕ) (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p₀ : valuationSubringInProof L)
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : ℕ → (L ≃ₐ[ℚ] L)) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (m : ℕ)
    (C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixInProof_11 : ℕ) (B : ℝ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) :
    1 ≤ m → m ≤ sc.n → AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab → (∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) →
    (∀ k < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (G.factorialBound k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.isUnitIffEval (g.β.toNNReal • spanRange_19 ℛ G C.coneAckMembershipNe)) (S.isUnitIffEval (g.β.toNNReal • spanRange_14 ℛ G C.coneAckMembershipNe)) ≤
        G.n * g.β / sc.T) ∧
    ∀ ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ConstAlgebraMapMemCondition = G.R ∨ ∃ j < G.N, ConstAlgebraMapMemCondition = G.unpairPair j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k ((submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.isUnitIffEval (g.β.toNNReal • spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (zMod_18 w c' ConstAlgebraMapMemCondition)) 0))
          (S.isUnitIffEval (g.β.toNNReal • spanRange_14 ℛ G C.coneAckMembershipNe)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun hLtInProof_13 => ?_, fun ConstAlgebraMapMemCondition hValueEqZero_16 c' hc' hLtInProof_13 => ?_⟩
  · rw [← spanRangeIdentity_25 ℛ G C.coneAckMembershipNe, ← spanRangeIdentity_31 ℛ G C.coneAckMembershipNe G.M G.factorialBound]
    exact distLeMul_88 ℛ G S C hm1 hmn hF hT G.M G.factorialBound hA (fun j hj => G.factorialBoundGt hj.le)
      (fun j hj => G.factorialBoundIdentity_2 hj.le) hLtInProof_13
  · have e : ∀ j < G.n, submoduleInProof_292 w G c' ConstAlgebraMapMemCondition j = G.small (zMod_18 w c' ConstAlgebraMapMemCondition) j := fun j hj => by
      unfold submoduleInProof_292
      rw [if_neg hj.ne]
    rw [unfoldSpanEq ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (fun j hj => (e j hj).symm) 0, ← spanRangeIdentity_31 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition)]
    refine distLeMul_88 ℛ G S C hm1 hmn hF hT G.submoduleInProof_18 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) hLtInProof_13
    · rw [e j hj]
      exact (iffCardSubmoduleIndep.1 (FstSurjectiveBijectiveOfFiniteTheory.expIdentityGt_10 w G ConstAlgebraMapMemCondition hValueEqZero_16 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact submoduleEqSmall_3 G (zMod_18 w c' ConstAlgebraMapMemCondition) hj

end ArtinLSeries.ResidueInvariance.CardLeToExtTheory
