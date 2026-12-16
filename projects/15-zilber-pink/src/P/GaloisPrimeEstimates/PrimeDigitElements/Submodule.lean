module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.PrimeDigitElements.ProjCardSubtypeLe
public import P.GaloisPrimeEstimates.PrimeDigitElements.LogBound
public import P.GaloisPrimeEstimates.PrimeDigitElements.ComapDistinctElimInl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def inlInr_16 (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def truncInlInr {g : TendstoFinsetSumCondition} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : MvPolynomialReflMoveIntegerCases g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.inlInr_16 k i.1) i.2).of_applyInProof

def submoduleInProof_266 (k : ℕ) (v : MixedSampleSpace → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → MixedSampleSpace → 𝓞 L :=
  fun α => α.elim v fun β => G.submoduleInProof_84 k (G.inlInr_16 k (some β))

def submoduleInProof_253 (c₀ : ℤ) (k : ℕ) (v : MixedSampleSpace → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → MixedSampleSpace → 𝓞 L :=
  fun α => α.elim v fun β => G.submoduleInProof_97 c₀ k (G.inlInr_16 k (some β))

theorem submoduleIdentity_26 (hR : ZeroFreeHalfPlane.Field.QuantitativeImpl.PrimesCardCondition L) : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (p₀ : valuationSubringInProof L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_266 k (w.submoduleInProof_5 1 (G.X k))) x →
      w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_266 k (G.factorialBound k)) x' →
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x')) ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_253 c' k (w.submoduleInProof_5 1 (G.X k))) x →
      w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_253 c' k (G.small (G.submoduleInProof_73 c') k)) x' →
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x')) ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨j0Impl, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have matrixInProof_52 : G.n - G.inlInr_16 k none = G.n - 1 - k + 1 := by simp only [inlInr_16]; omega
  have finiteIndexInProof_19 : G.n - G.inlInr_16 k (some (.inr j0Impl)) = G.n - 1 - k := by simp only [inlInr_16, hj0]; omega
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
      (C.S (G.n - G.inlInr_16 k none) (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [matrixInProof_52, finiteIndexInProof_19, C.lab_3 _ hr i, if_pos ⟨h1, h2⟩]
  have hw2Impl : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.inlInr_16 k none) (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [matrixInProof_52, finiteIndexInProof_19, C.lab_3 _ hr i, if_neg (by omega), add_zero]
  have hIcoInclusion : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.logPos _ hr
  have hConstantZeroIdentity : ∀ τ', τ' ≠ quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.inlInr_16 k none) τ').f i = (C.S (G.n - G.inlInr_16 k (some (.inr j0Impl))) τ').f i := by
    intro τ' hτ' i
    rw [matrixInProof_52, finiteIndexInProof_19, C.hAddIdentity_2 _ hr τ' hτ']
  have hAlgebraMapNeRoot : p₀.1.ι (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hClosedBallMembership : ∀ Y : MixedSampleSpace → 𝓞 L, eventProbability (fun o => w.submoduleInProof_5 1 (G.X k) o ≠ w.submoduleInProof_5 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [ExportDependsOnTheory.valueEqZero_26 fun o h => h (by simp)]
    linarith [sc.valuePos_2]
  have hLocIdentity_7 : Loc (w.submoduleInProof_5 1 (G.X k)) :=
    (ZeroHomSizeLeTheory.posGt_2 G hk).1.comp (fun t => lieLeNorm (w.linearIndependentMemSubmodule 1) t.1)
  have hTypeInProof_8 := ZeroHomSizeLeTheory.posGt_2 G hk
  have hIsUnitEqMapNeZeroIff : p₀.1.ι (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (AlgebraicClosureZMod p₀.1.P) (p₀.1.P : ℕ), hF.naturalInProof_6]
    exact dvd_pow_self _ (by have := G.oneBound_16; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have hSubmoduleEqElim : ∀ v : MixedSampleSpace → 𝓞 L, G.submoduleInProof_266 k v = fun α => α.elim v fun γ => w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_28 G k γ) := by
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
      exact (G.factorialBoundLeCard hk).trans (ZeroHomSizeLeTheory.cardBound_39 hF)
    rw [hSubmoduleEqElim] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.logBound p₀ hPdimT (Fin k) (Fin (G.n - k)) j0Impl hcard (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.inlInr_16 k i.1) i.2) (fun _ _ => C.commRingCatIdentity _ _ _) (fun _ _ => C.valuationLeOne_2 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hw2Impl hIcoInclusion hConstantZeroIdentity
      (G.submoduleInProof_18 k) (ZeroHomSizeLeTheory.ZModCarrier_2 G k) (ZeroHomSizeLeTheory.ZModCarrier_3 G k) (G.X k) (ZeroHomSizeLeTheory.low G k) (ZeroHomSizeLeTheory.high G k)
      (ZeroHomSizeLeTheory.cardLeExp hF k) (ZeroHomSizeLeTheory.cardLeExp_2 hF k) hTypeInProof_8
      (ZeroHomSizeLeTheory.elimSubmodule_3 G k) (ZeroHomSizeLeTheory.submoduleZMod_28 G k) (ZeroHomSizeLeTheory.inlIdentitySubmodule G hk) (ZeroHomSizeLeTheory.inlLow G hk)
      (ZeroHomSizeLeTheory.inrInProof_9 G hk) (fun γ => ⟨ZeroHomSizeLeTheory.powLeElimSubmodule hF hk γ, ZeroHomSizeLeTheory.cardBound_54 hF hk γ⟩)
      (fun P hP => ZeroHomSizeLeTheory.zModGt_18 hF hk hP) (ZeroHomSizeLeTheory.elimSubmoduleLeSubmodule_2 hF hk j0Impl hj0) (ZeroHomSizeLeTheory.cardBound_50 hF k)
      0 ((G.s : ℕ) : 𝓞 L) hAlgebraMapNeRoot hIsUnitEqMapNeZeroIff (ZeroHomSizeLeTheory.logBound_86 hF) (ZeroHomSizeLeTheory.logBound_90 hF hk)
      (w.submoduleInProof_5 1 (G.X k)) (G.factorialBound k) hLocIdentity_7 hLocEqBy_9 (hClosedBallMembership _) hFactorialBoundNeSubmodule x x' hx hx'
  · have vS : ∀ v : MixedSampleSpace → 𝓞 L, G.submoduleInProof_253 c' k v =
        fun α => α.elim v fun γ => w.submoduleInProof_5 1 (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 G hc' hk (.inl a)).symm
      · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 G hc' hk (.inr j)).symm
    have hLocEqBy_5 : Loc (G.small (G.submoduleInProof_73 c') k) := by
      rw [← G.submoduleEqSmall hc' hk]
      exact (G.submoduleGt_9 hc' hk).1.comp (lieLeNorm (w.linearIndependentMemSubmodule 1))
    have hQuantitative : p₀.1.ι (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) •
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
      refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ?_) ((G.smallBound_2 hc' hk).trans (ZeroHomSizeLeTheory.cardDivLeDivOfNonnegRightLe hF))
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
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.logBound p₀ hPdimT (Fin k) (Fin (G.n - k)) j0Impl hcard (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.inlInr_16 k i.1) i.2) (fun _ _ => C.commRingCatIdentity _ _ _) (fun _ _ => C.valuationLeOne_2 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 hw2Impl hIcoInclusion hConstantZeroIdentity
      (G.submoduleInProof_18 k) (ZeroHomSizeLeTheory.ZModCarrier_2 G k) (ZeroHomSizeLeTheory.ZModCarrier_3 G k) (G.X k) (ZeroHomSizeLeTheory.low G k) (ZeroHomSizeLeTheory.high G k)
      (ZeroHomSizeLeTheory.cardLeExp hF k) (ZeroHomSizeLeTheory.cardLeExp_2 hF k) hTypeInProof_8
      (ZeroHomSizeLeTheory.elimSubmodule_2 G k) (ZeroHomSizeLeTheory.submoduleZMod_32 G c' k) (ZeroHomSizeLeTheory.inlIdentityUnfold G hc' hk) (ZeroHomSizeLeTheory.inlLow_2 G c' hk)
      (ZeroHomSizeLeTheory.inrInProof_7 G c' hk)
      (fun γ => ⟨ZeroHomSizeLeTheory.powLeElimSubmodule_2 hF hk γ, ZeroHomSizeLeTheory.cardBound_44 hF hk γ⟩)
      (fun P hP => ZeroHomSizeLeTheory.zModGt_16 hF hc' hk hP) (ZeroHomSizeLeTheory.elimSubmoduleLeSubmodule hF hk j0Impl hj0) (ZeroHomSizeLeTheory.cardBound_50 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) hAlgebraMapNeRoot hQuantitative (ZeroHomSizeLeTheory.logBound_86 hF)
      (ZeroHomSizeLeTheory.logBound_94 hF hk hc')
      (w.submoduleInProof_5 1 (G.X k)) (G.small (G.submoduleInProof_73 c') k) hLocIdentity_7 hLocEqBy_5 (hClosedBallMembership _) hSmallNeSubmodule x x' hx hx'

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
