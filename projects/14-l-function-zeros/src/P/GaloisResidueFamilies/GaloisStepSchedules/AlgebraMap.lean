module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
public import P.GaloisResidueFamilies.GaloisStepSchedules.CardSubmoduleCondition
public import P.GaloisResidueFamilies.GaloisStepSchedules.LogBound
public import P.GaloisResidueFamilies.GaloisStepSchedules.ComapDistinctElimInl
public import P.GaloisPrimeEstimates.PrimeDigitElements.Submodule

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.CardLeToExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def algebraMapInProof_139 {w : PairMemDomUpperData L} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (j : ℕ) (hj : j < G.N) : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof :=
  { G with
    R := G.unpairPair j
    unpairPair := fun i => if i = j then G.R else G.unpairPair i
    valuationIdentity_2 := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, subringInProof_8⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, subringInProof_8⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have hIMemRange : i = J := Fin.ext hi
        simp [hi, hIMemRange]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have hIMemRange : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, hIMemRange] }

theorem algebraMapLab {w : PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof} {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L}
    {lab : ℕ → (L ≃ₐ[ℚ] L)} (hF : AlgebraMapValuationSubringLabSize w G c sc g p₀ lab) (j : ℕ) (hj : j < G.N) :
    AlgebraMapValuationSubringLabSize w (algebraMapInProof_139 G j hj) c sc g p₀ lab :=
  ⟨hF.logBound, hF.naturalInProof_6, hF.hLabEqZero, hF.hSubalgebraBound, hF.card_le, hF.hCardBound_2, hF.hCardBound_4, hF.expIdentityBound, hF.hPowBound_12, hF.size_le⟩

theorem factorialBoundSubmodule {c₀ : ℕ} {w : PairMemDomUpperData L} {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p₀ : valuationSubringInProof L} {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀}
    (hR : CardSubmoduleCondition_5 c₀ w S) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : ℕ → (L ≃ₐ[ℚ] L)} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof} {m : ℕ}
    {C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : AlgebraMapValuationSubringLabSize w G c₀ sc g p₀ lab) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.SubmoduleZModCondition sc (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition sc (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (G.factorialBound k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.SubmoduleZModCondition sc (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' G.R) k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition sc (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' G.R) k ((submoduleInProof_292 w G c' G.R) k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨j0Impl, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have matrixInProof_52 : G.n - G.inlInr_16 k none = G.n - 1 - k + 1 := by simp only [BasisPrimesNeZeroData.inlInr_16]; omega
  have finiteIndexInProof_19 : G.n - G.inlInr_16 k (some (.inr j0Impl)) = G.n - 1 - k := by simp only [BasisPrimesNeZeroData.inlInr_16, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.naturalInProof_6]
  have hPdimT : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.hSubalgebraBound
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.inlInr_16 k none) (lab (G.n - 1 - k))).f i =
        (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) (lab (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [matrixInProof_52, finiteIndexInProof_19, C.lab_3 _ hr i, if_pos ⟨h1, h2⟩]
  have hw2Impl : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.inlInr_16 k none) (lab (G.n - 1 - k))).f i =
        (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) (lab (G.n - 1 - k))).f i := by
    intro i h
    rw [matrixInProof_52, finiteIndexInProof_19, C.lab_3 _ hr i, if_neg (by omega), add_zero]
  have hIcoInclusion : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.logPos _ hr
  have hConstantZeroIdentity : ∀ τ', τ' ≠ lab (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.inlInr_16 k none) τ').f i = (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) τ').f i := by
    intro τ' hτ' i
    rw [matrixInProof_52, finiteIndexInProof_19, C.hAddIdentity_2 _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.inlInr_16 k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.valuationLeOne_2 _ _ _).trans hm
  have hAlgebraMapNeRoot : p₀.1.ι (lab (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hClosedBallMembership : ∀ Y : MixedSampleSpace → 𝓞 L, eventProbability (fun o => w.submoduleInProof_5 1 (G.X k) o ≠ w.submoduleInProof_5 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [ExportDependsOnTheory.valueEqZero_26 fun o h => h (by simp)]
    linarith [sc.valuePos_2]
  have hLocIdentity_7 : Loc (w.submoduleInProof_5 1 (G.X k)) :=
    (ZeroHomSizeLeTheory.posGt_2 G hk).1.comp (fun t => lieLeNorm (w.linearIndependentMemSubmodule 1) t.1)
  have hTypeInProof_8 := ZeroHomSizeLeTheory.posGt_2 G hk
  have hIsUnitEqMapNeZeroIff : p₀.1.ι (lab (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : lab (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (lab (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (AlgebraicClosureZMod p₀.1.P) (p₀.1.P : ℕ), hF.naturalInProof_6]
    exact dvd_pow_self _ (by have := G.oneBound_16; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have hSubmoduleEqElim : ∀ v : MixedSampleSpace → 𝓞 L,
        G.submoduleInProof_195 G.factorialBound k v = fun α => α.elim v fun γ => w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_28 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_17 G hk (.inl a)).symm
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_17 G hk (.inr j)).symm
    have hLocEqBy_9 : Loc (G.factorialBound k) := by
      rw [← G.factorialBoundIdentity_2 hk.le]
      exact (G.factorialBoundGt hk.le).1.comp (lieLeNorm (w.linearIndependentMemSubmodule 1))
    have hFactorialBoundNeSubmodule : eventProbability (fun o => G.factorialBound k o ≠ w.submoduleInProof_5 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_28 G k (.inr j0Impl)) o) ≤ sc.τ / 4 := by
      have e : w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_28 G k (.inr j0Impl)) = G.factorialBound (k + 1) := by
        show (fun ω => lieLeNorm (w.linearIndependentMemSubmodule 1) (ZeroHomSizeLeTheory.submoduleZMod_28 G k (.inr j0Impl) ω)) = _
        rw [ZeroHomSizeLeTheory.submoduleIdentity_17 G hk]
        simp only [ZeroHomSizeLeTheory.comapDistinct, Sum.elim_inr, hj0, add_zero, BasisPrimesNeZeroData.submoduleInProof_84]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.factorialBoundLeCard hk).trans (OneLeLawTheory.cardBound_39 hF)
    rw [hSubmoduleEqElim] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.logBound hPdimT (Fin k) (Fin (G.n - k)) j0Impl hcard (lab (G.n - 1 - k))
      (fun i => C.S (G.n - G.inlInr_16 k i.1) i.2) (fun _ _ => C.commRingCatIdentity _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hw2Impl hIcoInclusion hConstantZeroIdentity
      (G.submoduleInProof_18 k) (ZeroHomSizeLeTheory.ZModCarrier_2 G k) (ZeroHomSizeLeTheory.ZModCarrier_3 G k) (G.X k) (ZeroHomSizeLeTheory.low G k) (ZeroHomSizeLeTheory.high G k)
      (OneLeLawTheory.cardLeExp hF k) (OneLeLawTheory.cardLeExp_2 hF k) hTypeInProof_8
      (ZeroHomSizeLeTheory.elimSubmodule_3 G k) (ZeroHomSizeLeTheory.submoduleZMod_28 G k) (ZeroHomSizeLeTheory.inlIdentitySubmodule G hk) (ZeroHomSizeLeTheory.inlLow G hk)
      (ZeroHomSizeLeTheory.inrInProof_9 G hk) (fun γ => ⟨OneLeLawTheory.powLeElimSubmodule hF hk γ, OneLeLawTheory.cardBound_54 hF hk γ⟩)
      (fun P hP => OneLeLawTheory.zModGt_18 hF hk hP) (OneLeLawTheory.elimSubmoduleLeSubmodule_2 hF hk j0Impl hj0) (OneLeLawTheory.cardBound_50 hF k)
      0 ((G.s : ℕ) : 𝓞 L) hAlgebraMapNeRoot hIsUnitEqMapNeZeroIff (OneLeLawTheory.logBound_86 hF) (OneLeLawTheory.logBound_90 hF hk)
      (w.submoduleInProof_5 1 (G.X k)) (G.factorialBound k) hLocIdentity_7 hLocEqBy_9 (hClosedBallMembership _) hFactorialBoundNeSubmodule x x' hx hx'
  · have vS : ∀ v : MixedSampleSpace → 𝓞 L, G.submoduleInProof_195 (submoduleInProof_292 w G c' G.R) k v =
        fun α => α.elim v fun γ => w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 G hc' hk (.inl a)).symm
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 G hc' hk (.inr j)).symm
    have eSImpl : submoduleInProof_292 w G c' G.R k = G.small (G.submoduleInProof_73 c') k := by
      simp only [submoduleInProof_292, if_neg (show k ≠ G.n by omega)]
      rfl
    have hLocEqBy_5 : Loc (G.small (G.submoduleInProof_73 c') k) := by
      rw [← G.submoduleEqSmall hc' hk]
      exact (G.submoduleGt_9 hc' hk).1.comp (lieLeNorm (w.linearIndependentMemSubmodule 1))
    have hQuantitative : p₀.1.ι (lab (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.hLabEqZero k hk
      · rw [smul_mul', map_mul, hF.hLabEqZero k hk, zero_mul]
    have hSmallNeSubmodule : eventProbability (fun o => G.small (G.submoduleInProof_73 c') k o ≠ w.submoduleInProof_5 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k (.inr j0Impl)) o) ≤
        sc.τ / 4 := by
      have e : w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k (.inr j0Impl)) = G.submoduleInProof_97 c' k (k + 1) := by
        show (fun ω => lieLeNorm (w.linearIndependentMemSubmodule 1) (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k (.inr j0Impl) ω)) = _
        rw [ZeroHomSizeLeTheory.submoduleIdentity_16 G hc' hk]
        simp only [ZeroHomSizeLeTheory.comapDistinct, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ?_) ((G.smallBound_2 hc' hk).trans (OneLeLawTheory.cardDivLeDivOfNonnegRightLe hF))
      by_cases h1 : k + 1 < G.n
      · simp only [BasisPrimesNeZeroData.submoduleInProof_97, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [BasisPrimesNeZeroData.submoduleInProof_97,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.submoduleInProof_73 c') (k + 1) o = (c' : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (G.R o) := by
          simp only [BasisPrimesNeZeroData.small, show G.n - (k + 1) = 0 by omega, BasisPrimesNeZeroData.submoduleInProof_124, BasisPrimesNeZeroData.submoduleInProof_73]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [eSImpl] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.logBound hPdimT (Fin k) (Fin (G.n - k)) j0Impl hcard (lab (G.n - 1 - k))
      (fun i => C.S (G.n - G.inlInr_16 k i.1) i.2) (fun _ _ => C.commRingCatIdentity _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hw2Impl hIcoInclusion hConstantZeroIdentity
      (G.submoduleInProof_18 k) (ZeroHomSizeLeTheory.ZModCarrier_2 G k) (ZeroHomSizeLeTheory.ZModCarrier_3 G k) (G.X k) (ZeroHomSizeLeTheory.low G k) (ZeroHomSizeLeTheory.high G k)
      (OneLeLawTheory.cardLeExp hF k) (OneLeLawTheory.cardLeExp_2 hF k) hTypeInProof_8
      (ZeroHomSizeLeTheory.elimSubmodule_2 G k) (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k) (ZeroHomSizeLeTheory.inlIdentityUnfold G hc' hk)
      (ZeroHomSizeLeTheory.inlLow_2 G c' hk) (ZeroHomSizeLeTheory.inrInProof_7 G c' hk)
      (fun γ => ⟨OneLeLawTheory.powLeElimSubmodule_2 hF hk γ, OneLeLawTheory.cardBound_44 hF hk γ⟩)
      (fun P hP => OneLeLawTheory.zModGt_16 hF hc' hk hP) (OneLeLawTheory.elimSubmoduleLeSubmodule hF hk j0Impl hj0) (OneLeLawTheory.cardBound_50 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) hAlgebraMapNeRoot hQuantitative (OneLeLawTheory.logBound_86 hF)
      (OneLeLawTheory.logBound_94 hF hk hc')
      (w.submoduleInProof_5 1 (G.X k)) (G.small (G.submoduleInProof_73 c') k) hLocIdentity_7 hLocEqBy_5 (hClosedBallMembership _) hSmallNeSubmodule x x' hx hx'

theorem existsToExtValuationSubring_3 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p₀ : valuationSubringInProof L)
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : ℕ → (L ≃ₐ[ℚ] L)) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (m : ℕ)
    (C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixInProof_11 : ℕ) (B : ℝ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B),
    1 ≤ m → m ≤ sc.n → CardSubmoduleCondition_5 c₀ w S → AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab →
    (∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) →
    (∀ k < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 G.factorialBound k (G.factorialBound k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ConstAlgebraMapMemCondition = G.R ∨ ∃ j < G.N, ConstAlgebraMapMemCondition = G.unpairPair j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k (w.submoduleInProof_5 1 (G.X k))) x →
        w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (inlInr_63 G C k) (G.submoduleInProof_195 (submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k ((submoduleInProof_292 w G c' ConstAlgebraMapMemCondition) k)) x' →
        dist (S.isUnitIffEval (g.β.toNNReal • x')) (S.isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g lab G m C matrixInProof_11 B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (UltrafilterTendstoAtTopRepData.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(factorialBoundSubmodule hR (sc := UltrafilterTendstoAtTopRepData.depth sc m) (C := C) hF hdn hk).1, fun ConstAlgebraMapMemCondition hValueEqZero_16 c' hc' x x' hx hx' => ?_⟩
  rcases hValueEqZero_16 with rfl | ⟨j, hj, rfl⟩
  · exact (factorialBoundSubmodule hR (sc := UltrafilterTendstoAtTopRepData.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have equivRefl : ∀ α, (algebraMapInProof_139 G j hj).inlInr_16 k α = G.inlInr_16 k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : inlInr_63 (algebraMapInProof_139 G j hj) C k = inlInr_63 G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.coneAckMembershipNe ((algebraMapInProof_139 G j hj).n - (algebraMapInProof_139 G j hj).inlInr_16 k α) τ = C.coneAckMembershipNe (G.n - G.inlInr_16 k α) τ
           rw [equivRefl]; rfl)
    have eSImpl : ∀ t i, (algebraMapInProof_139 G j hj).submoduleInProof_124 t i = G.submoduleInProof_124 t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [BasisPrimesNeZeroData.submoduleInProof_124, BasisPrimesNeZeroData.submoduleInProof_124, ih]; rfl
    have e2 : submoduleInProof_292 w (algebraMapInProof_139 G j hj) c' (algebraMapInProof_139 G j hj).R = submoduleInProof_292 w G c' (G.unpairPair j) := by
      funext i
      show (if i = G.n then w.submoduleInProof_5 1 (G.unpairPair j) else (algebraMapInProof_139 G j hj).submoduleInProof_124 (zMod_18 w c' (G.unpairPair j)) (G.n - i)) =
        (if i = G.n then w.submoduleInProof_5 1 (G.unpairPair j) else G.submoduleInProof_124 (zMod_18 w c' (G.unpairPair j)) (G.n - i))
      rw [eSImpl]
    have e3Impl : (algebraMapInProof_139 G j hj).X k = G.X k := rfl
    have e4 : ∀ v x, (algebraMapInProof_139 G j hj).submoduleInProof_195 v k x = G.submoduleInProof_195 v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (factorialBoundSubmodule hR (sc := UltrafilterTendstoAtTopRepData.depth sc m) (G := algebraMapInProof_139 G j hj) (C := C) (algebraMapLab hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← e3Impl, ← e4, ← e1] at hx
    rw [← e2, ← e4, ← e1] at hx'
    exact h x x' hx hx'

end ArtinLSeries.ResidueInvariance.CardLeToExtTheory
