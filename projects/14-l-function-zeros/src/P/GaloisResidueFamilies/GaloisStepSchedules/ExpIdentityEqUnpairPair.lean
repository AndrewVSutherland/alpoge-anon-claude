module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
public import P.GaloisResidueFamilies.GaloisStepSchedules.ExistsMatrixTrace
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.FstSurjectiveBijectiveOfFiniteTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance ArtinLSeries.ResidueInvariance.CardLeToExtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanIdentity_161 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  unfold boxSum
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem spanEqZero_12 {w : PairMemDomUpperData L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).firstMoment = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).firstMoment = 0
      rw [← RadialMetricAction.valueEqZero_3 (0 : w.W.M.F), L2Filtration.mulIdentity_2]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [L2Filtration.addIdentity, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_137 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X} (hK : SmulBoxMatrixInfixlData K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (boxSum Finset.univ fun i : Fin n => u i) = boxSum (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have hvImpl : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (boxSum Finset.univ fun i : Fin n => u i) = boxSum Finset.univ fun i : Fin n => v (Fin.val i) :=
    spanIdentity_161 fun i _ => by simp only [v, if_pos i.2]
  have h2 := ZeroFreeHalfPlane.spanIdentity_42 hK v hvImpl (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact spanIdentity_161 fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end ArtinLSeries.ResidueInvariance.FstSurjectiveBijectiveOfFiniteTheory

namespace ArtinLSeries.ResidueInvariance.CardLeToExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance ArtinLSeries.ResidueInvariance.FstSurjectiveBijectiveOfFiniteTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityEqUnpairPair (c : ℕ) (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p₀ : valuationSubringInProof L)
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : ℕ → (L ≃ₐ[ℚ] L)) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (m : ℕ)
    (C : LabLogPosExpSizeLeData g m G.n lab (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixInProof_11 : ℕ) (B : ℝ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) :
    1 ≤ m → m ≤ sc.n → AlgebraMapValuationSubringLabSize w G c (UltrafilterTendstoAtTopRepData.depth sc m) g p₀ lab → (∀ r ≤ G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe r)) →
    (∀ k < G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition w sc m (G.M k)) → 0 < G.n →
    ∀ ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ConstAlgebraMapMemCondition = G.R ∨ ∃ j < G.N, ConstAlgebraMapMemCondition = G.unpairPair j) →
    ∀ γ γ₀ : mixedRenamingGroup, (∀ k < G.n, moveVar γ (G.X k) = w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 ConstAlgebraMapMemCondition o) →
    (∀ k < G.n, eventProbability (fun o => w.submoduleInProof_5 1 (moveVar γ₀ (w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 ConstAlgebraMapMemCondition o)) o ≠
      G.small (w.submoduleInProof_5 1 ConstAlgebraMapMemCondition) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.isUnitIffEval (g.β.toNNReal • boxSum (Finset.range G.n) fun j =>
          ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j)))))
        (S.isUnitIffEval (g.β.toNNReal • spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos ConstAlgebraMapMemCondition hValueEqZero_16 γ γ₀ hγ linkInProof_2
  have hEqInProof_37 : ∀ k : Fin G.n, lamInProof w sc matrixInProof_11 B m (C.coneAckMembershipNe (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have gam_3 : ∀ k : Fin G.n, IntegralIdentityLogCondition w sc m (G.submoduleInProof_18 k) := fun k => (hA k k.2).1
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (UltrafilterTendstoAtTopRepData.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have hn0Impl : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have hEvalAddMonoidHomIdentity : IsUniformLocal fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have extInProof : IsUniformLocal fun o (k : Fin G.n) => moveVar γ₀ (moveVar γ (G.X k)) o := (hEvalAddMonoidHomIdentity.locInProof γ).locInProof γ₀
  have hU2Impl : IsUniformLocal fun o (k : Fin G.n) => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) k o) :=
    expIdentityGt_10 w G ConstAlgebraMapMemCondition hValueEqZero_16 1
  obtain ⟨hu1, hI1⟩ := (iffCardSubmoduleIndep (E := fun k : Fin G.n => moveVar γ₀ (moveVar γ (G.X k)))).1 extInProof
  obtain ⟨hu2, hI2⟩ := (iffCardSubmoduleIndep
    (E := fun (k : Fin G.n) o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) k o))).1 hU2Impl
  have trdegEqAdd := ℛ.submoduleZMod_16 m (fun k : Fin G.n => C.coneAckMembershipNe (G.n - k)) (fun k => G.submoduleInProof_18 k)
    (fun k => moveVar γ₀ (moveVar γ (G.X k))) (fun _ => 1) hcard hEqInProof_37 gam_3 hu1 (fun _ => le_rfl)
  have trdegEqM := ℛ.submoduleZMod_16 m (fun k : Fin G.n => C.coneAckMembershipNe (G.n - k)) (fun k => G.submoduleInProof_18 k)
    (fun (k : Fin G.n) o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) k o)) (fun _ => 1) hcard hEqInProof_37 gam_3 hu2
    (fun _ => le_rfl)
  have hω : w.subalgebraInProof sc.ω := hF.logBound.2.2.1.2.1
  have hAlgebraMapLeT : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hc : w.algebraMapInProof ≤ sc.T := by
    have h10Impl : w.algebraMapInProof ^ 10 ≤ sc.T := hF.logBound.2.2.2
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ hAlgebraMapLeT (by norm_num)
    linarith
  have htop : zMod_18 w 1 ConstAlgebraMapMemCondition = w.submoduleInProof_5 1 ConstAlgebraMapMemCondition := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have hVV : ∀ α : Fin G.n, eventProbability (fun o => w.submoduleInProof_5 1 (moveVar γ₀ (moveVar γ (G.X α))) o ≠
      w.submoduleInProof_5 1 (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 α) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) α o)) o) ≤ (UltrafilterTendstoAtTopRepData.depth sc m).τ / 2 := by
    intro α
    have hiv : w.submoduleInProof_5 1 (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 α) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) α o)) =
        G.small (w.submoduleInProof_5 1 ConstAlgebraMapMemCondition) α := by
      funext o
      show lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 α) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) α o)) = _
      rw [htop, BasisPrimesNeZeroData.EquivFunApplyValIntCastTheory.smallIdentity G _ α.2 o, zModIdentity_2 (w.linearIndependentMemSubmodule 1)]
    show eventProbability (fun o => w.submoduleInProof_5 1 (moveVar γ₀ (moveVar γ (G.X α))) o ≠
      w.submoduleInProof_5 1 (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 α) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (linkInProof_2 α α.2).trans ?_
    have hCardEqDivLeIff : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.hCardBound_4
    rw [div_le_iff₀ hu]
    have hn0Impl : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn0Impl (le_trans zero_le_one hd1Impl)]
  have expIdentityBound : ∀ P ∈ (UltrafilterTendstoAtTopRepData.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n ((UltrafilterTendstoAtTopRepData.depth sc m).τ / 4) E fun α => w.submoduleInProof_5 1 (moveVar γ₀ (moveVar γ (G.X α))) := by
    intro P hP
    have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
    have hQR : (0 : ℝ) < (G.MatrixTraceCondition : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.MatrixTraceCondition)
    have hByIdentity_40 : (G.MatrixTraceCondition : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.hRealBound_3
      have h4 : (1 : ℝ) ≤ w.algebraMapInProof ^ 4 * G.realInProof_12 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hAlgebraMapLeT) G.hOneLeReal
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.MatrixTraceCondition : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.expIdentityBound P hP
    have hSumMemRange : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.MatrixTraceCondition : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.MatrixTraceCondition : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.MatrixTraceCondition : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.MatrixTraceCondition : ℝ) := by positivity
      have hn0Impl : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (UltrafilterTendstoAtTopRepData.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have logHeightInProof_8 : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ (G.MatrixTraceCondition : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ sc.τ / 32 * G.MatrixTraceCondition :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
          have hEBound : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.addLeLog
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.tEqLeSelfPowLe]
            linarith [sc.tEqLeSelfPowLe]
          exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT.le) hEBound)
        nlinarith
      exact_mod_cast this.trans hByIdentity_40
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.submoduleInProof_18 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.zModGt_4 errInProof_14 (UltrafilterTendstoAtTopRepData.depth sc m).n (q := fun α : Fin G.n => G.submoduleInProof_18 α) G.B₀ logHeightInProof_8 hBN
      (fun α => moveVar γ₀ (moveVar γ (G.X α))) extInProof
    have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (UltrafilterTendstoAtTopRepData.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le hByIdentity_40
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n / (G.MatrixTraceCondition : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR hByIdentity_40
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.valuePos_2]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hErrBound⟩
  have hdist := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.filterLeDist w trdegEqAdd trdegEqM hω hc hVV expIdentityBound
  ·
    haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.toExt.isDense
    obtain ⟨K1, hK1, hmem1Impl, -⟩ := matrixConditionMembership (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - k)) (G.submoduleInProof_18 k) (moveVar γ₀ (moveVar γ (G.X k))))
      fun k => ⟨ℛ.topInProof_2 _ (hEqInProof_37 k) (gam_3 k) (hu1 k), ℛ.fix _ (hEqInProof_37 k) (gam_3 k) (hu1 k)⟩
    obtain ⟨K2, hK2, hmem2Impl, -⟩ := matrixConditionMembership (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - k)) (G.submoduleInProof_18 k)
        fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) k o))
      fun k => ⟨ℛ.topInProof_2 _ (hEqInProof_37 k) (gam_3 k) (hu2 k), ℛ.fix _ (hEqInProof_37 k) (gam_3 k) (hu2 k)⟩
    have hb1 : (boxSum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - k)) (G.submoduleInProof_18 k) (moveVar γ₀ (moveVar γ (G.X k)))) =
        boxSum (Finset.range G.n) fun j => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j))) := by
      rw [spanIdentity_161 fun k _ => one_smul ℝ≥0 _]
      exact spanIdentity_137 hK1 G.n
        (fun j => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j)))) fun j hj => hmem1Impl ⟨j, hj⟩
    have hb2 : (boxSum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - k)) (G.submoduleInProof_18 k)
          fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) k o)) =
        spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition)) 0 := by
      rw [spanIdentity_161 fun k _ => one_smul ℝ≥0 _, spanRangeEqSpan_2]
      exact spanIdentity_137 hK2 G.n
        (fun j => ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 j) (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition) j o))
        fun j hj => hmem2Impl ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have hSpanGt_2 : (boxSum (Finset.range G.n) fun j =>
        ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j)))).firstMoment = 0 :=
      spanEqZero_12 _ _ fun j hj => (ℛ.topInProof_2 _ (hEqInProof_37 ⟨j, Finset.mem_range.1 hj⟩) (gam_3 ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).eNNRealLeBall
    have hSubmoduleIdentity_83 : (spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition)) 0).firstMoment = 0 := by
      rw [spanRangeEqSpan_2]
      exact spanEqZero_12 _ _ fun j hj => (ℛ.topInProof_2 _ (hEqInProof_37 ⟨j, Finset.mem_range.1 hj⟩)
        (gam_3 ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).eNNRealLeBall
    have hctr : ∀ y : w.W.M.F, y.firstMoment = 0 → y.shiftByNegFirstMoment = y := fun y hy => by
      unfold L2Filtration.shiftByNegFirstMoment
      rw [hy, neg_zero, L2Filtration.natAbsEqX]
    have hsmImpl : ∀ y : w.W.M.F, y.firstMoment = 0 → (g.β.toNNReal • y).firstMoment = 0 := fun y hy => by
      rw [L2Filtration.mulIdentity_2, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.hValuePos.le
    have h1 := (S.surjectiveIffValuation.integralIdentityIdentity (g.β.toNNReal • boxSum (Finset.range G.n) fun j =>
        ℛ.fractionRingAlgebraMap (C.coneAckMembershipNe (G.n - j)) (G.submoduleInProof_18 j) (moveVar γ₀ (moveVar γ (G.X j))))
      (g.β.toNNReal • spanRange_21 ℛ G C.coneAckMembershipNe G.submoduleInProof_18 (G.small (zMod_18 w 1 ConstAlgebraMapMemCondition)) 0)).1
    rw [hctr _ (hsmImpl _ hSpanGt_2), hctr _ (hsmImpl _ hSubmoduleIdentity_83), RadialMetricAction.distIdentity, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.hValuePos.le)

end ArtinLSeries.ResidueInvariance.CardLeToExtTheory
