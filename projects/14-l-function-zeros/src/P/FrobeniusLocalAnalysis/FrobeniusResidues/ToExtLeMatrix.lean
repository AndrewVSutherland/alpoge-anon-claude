module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataIdealInclusion2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZModElim
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.SubmoduleExpIdentityGt
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.SMemEval

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem toExtLeMatrix (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o)))) ≤
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := APropTheory.sMemEval (L := L) κ k
  obtain ⟨c₂, injectiveAlgebraMap_27⟩ := localResolutionDataIdealInclusion (L := L) hH k'
  obtain ⟨c₄, hA⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 realInProof_34 hmn hr hch hch' _ hxy htx intermediateFieldAdjoin_54 hle hQ
    hS hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hadm hJImpl _ _ _ subfieldInProof_128 _
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (le_max_right _ _)
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.mBound
    show 1 < (E.p.1.P : ℕ)
    omega
  have hreImpl : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have hElimEqBy_3 : ∀ l, l ≤ r₁ → E.MvPolynomialReflMoveIntegerCases m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have hUpdate_5 : ∀ l, l ≤ r₂ → E.MvPolynomialReflMoveIntegerCases m l (F' l) := fun l hl =>
    ⟨F', ⟨hch'.1, fun i' hi' => hch'.2.1 i' (by omega), fun i' hi' => hch'.2.2 i' (by omega)⟩, rfl⟩
  have hIdealInclusionIdentity_20 : ∀ l, l ≤ r₁ → E.NeZeroSubmoduleCondition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.idealInclusion (F l)) := fun l hl =>
    NeZeroSubmoduleCondition.mono le_rfl (by omega) le_rfl (injectiveAlgebraMap_27 E monicInProof_35 m l (F l) hm1 realInProof_34 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hElimEqBy_3 l hl))
  have hIdealInclusionIdentity_19 : ∀ l, l ≤ r₂ → E.NeZeroSubmoduleCondition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.idealInclusion (F' l)) := fun l hl =>
    NeZeroSubmoduleCondition.mono le_rfl (by omega) le_rfl (injectiveAlgebraMap_27 E monicInProof_35 m l (F' l) hm1 realInProof_34 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hUpdate_5 l hl))
  have hIdealInclusionIdentity_9 : ∀ l, l ≤ r₁ → ∀ n, IntegralIdentityLogCondition E.w E.sc m n → E.MatrixPosCardBitsData m (E.idealInclusion (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, realInProof_34, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (hElimEqBy_3 l hl), hn⟩
  have hIdealInclusionIdentity_7 : ∀ l, l ≤ r₂ → ∀ n, IntegralIdentityLogCondition E.w E.sc m n → E.MatrixPosCardBitsData m (E.idealInclusion (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, realInProof_34, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (hUpdate_5 l hl), hn⟩
  have hAx : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← evalDerivative_2]
    exact hadm x
  have hAy : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have mvPolynomialCastRingHom_6 : ∀ z : ArtinLSeriesLocalResolutionData x y, IntegralIdentityLogCondition E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have frameInProof_4 : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E hMonoIdentity_4 m (r₁ + r₂) _ hm1 realInProof_34 hmn hr mvPolynomialInProof_11
  have hIdealInclusionIdentity_13 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F (t z).1)) (q z) := fun z => hIdealInclusionIdentity_9 _ (hle z).1 _ (hadm z)
  have hIdealInclusionIdentity_10 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t z).2)) (q z) := fun z => hIdealInclusionIdentity_7 _ (hle z).2 _ (hadm z)
  have hIdealInclusionEqBy_3 : ∀ z, E.MatrixPosCardBitsData m (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [artinLSeriesLocalResolutionData_5]
    split_ifs
    · exact hIdealInclusionIdentity_7 _ (hle y).2 _ (hadm z)
    · exact hIdealInclusionIdentity_7 _ (hle x).2 _ (hadm z)
    · exact hIdealInclusionIdentity_7 _ (hle z).2 _ (hadm z)
  have key1Impl := MapUnivEquivToEmbeddingTheory.submoduleExpIdentityGt E hxy (fun z => E.idealInclusion (F (t z).1)) m q X evalDerivative_2 hqz hJImpl hIdealInclusionIdentity_13
  have key2Impl := RightInvLeftInvTheory.lamMatrixGt E hxy (fun z => E.idealInclusion (F' (t z).2)) m q X
    (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o)) evalDerivative_2 hqz hJImpl hIdealInclusionIdentity_10
    (by
      rw [Function.update_self]
      exact RightInvLeftInvTheory.submoduleEqCoeffIdentity E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have hDistGtToNNReal_2 := MapUnivEquivToEmbeddingTheory.submoduleExpIdentityGt E hxy (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) m q X evalDerivative_2 hqz hJImpl
    hIdealInclusionEqBy_3
  have hsx : artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y x = E.idealInclusion (F' (t y).2) := by simp [artinLSeriesLocalResolutionData_5]
  have hsy : artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y y = E.idealInclusion (F' (t x).2) := by simp [artinLSeriesLocalResolutionData_5, hyx]
  have heightLeFinrank : (fun z : ArtinLSeriesLocalResolutionData x y => artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y z.1) =
      fun z => E.idealInclusion (F' (t z.1).2) := by
    funext z
    simp [artinLSeriesLocalResolutionData_5, z.2.1, z.2.2]
  rw [hsx, hsy, heightLeFinrank] at hDistGtToNNReal_2
  rw [key1Impl, key2Impl, hDistGtToNNReal_2]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [intermediateFieldAdjoin_54]
  have hs : ∀ τ₀ k₀ μ, E.idealInclusion (F' (t y).2) τ₀ k₀ μ ≤ E.idealInclusion (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => RightInvLeftInvTheory.monotoneIdealInclusion E (fun τ₁ j₃ => by
      rw [subfieldInProof_128]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E hCoeffMemExpBound m (r₁ + r₂) e (E.idealInclusion (F (t x).1)) (E.idealInclusion (F (t y).1)) (E.idealInclusion (F' (t x).2))
    (E.idealInclusion (F' (t y).2)) (fun z => E.idealInclusion (F (t z.1).1)) (fun z => E.idealInclusion (F' (t z.1).2)) (RightInvLeftInvTheory.submoduleExpIdentity_21 evalDerivative_2 (X x))
    (RightInvLeftInvTheory.submoduleExpIdentity_21 (hqz y hxy.symm) (X y)) (fun z => RightInvLeftInvTheory.submoduleExpIdentity_21 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hreImpl hs
    (hIdealInclusionIdentity_9 _ (hle x).1 _ hAx) (hIdealInclusionIdentity_9 _ (hle y).1 _ hAy) (hIdealInclusionIdentity_9 _ (hle y).1 _ frameInProof_4)
    (hIdealInclusionIdentity_7 _ (hle y).2 _ hAy) (hIdealInclusionIdentity_7 _ (hle y).2 _ hAx) (hIdealInclusionIdentity_7 _ (hle x).2 _ hAy)
    (hIdealInclusionIdentity_7 _ (hle x).2 _ hAx) (hIdealInclusionIdentity_7 _ (hle x).2 _ frameInProof_4)
    (fun z => hIdealInclusionIdentity_9 _ (hle z.1).1 _ (mvPolynomialCastRingHom_6 z)) (fun z => hIdealInclusionIdentity_7 _ (hle z.1).2 _ (mvPolynomialCastRingHom_6 z))
    (hIdealInclusionIdentity_20 _ (hle x).1) (hIdealInclusionIdentity_20 _ (hle y).1) (hIdealInclusionIdentity_19 _ (hle y).2) (hIdealInclusionIdentity_19 _ (hle x).2)
    (fun z => hIdealInclusionIdentity_20 _ (hle z.1).1) (fun z => hIdealInclusionIdentity_19 _ (hle z.1).2) hS hS2 mvPolynomialInProof_11
    (RightInvLeftInvTheory.zModGt_3 E hxy q X evalDerivative_2 hqz hJImpl)
  exact hfin

end ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory

end
