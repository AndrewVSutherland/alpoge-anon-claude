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
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.HMHF
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZModElim
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataSubmodule

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem localResolutionDataNeZero_12 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o)))) (E.S.repEqZero (X x)) ≤ rangeIoi_6 m (E.idealInclusion (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := RightInvLeftInvTheory.localResolutionDataSubmodule_7 (L := L) κ k
  obtain ⟨c₂, injectiveAlgebraMap_27⟩ := localResolutionDataIdealInclusion (L := L) hH k'
  obtain ⟨c₃, hN⟩ := dualInProof_3 (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 realInProof_34 hmn hr hch hch' addBoundCls hxy htx intermediateFieldAdjoin_54 hle hQ
    hS hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hadm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have isIntegralInProof_183 := (hN E hMonoIdentity m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 realInProof_34 hmn hr hch hch' addBoundCls hxy htx intermediateFieldAdjoin_54 hle hQ
    hS hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hadm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl).2.2.2.2.1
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
  have hchain : ∀ l, l ≤ r₂ → E.MvPolynomialReflMoveIntegerCases m l (F' l) := fun l hl =>
    ⟨F', ⟨hch'.1, fun i' hi' => hch'.2.1 i' (by omega), fun i' hi' => hch'.2.2 i' (by omega)⟩, rfl⟩
  have flagInProof : ∀ l, l ≤ r₂ → E.NeZeroSubmoduleCondition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.idealInclusion (F' l)) := fun l hl =>
    NeZeroSubmoduleCondition.mono le_rfl (by omega) le_rfl (injectiveAlgebraMap_27 E monicInProof_35 m l (F' l) hm1 realInProof_34 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have elimSym_2 : ∀ l, l ≤ r₂ → ∀ n, IntegralIdentityLogCondition E.w E.sc m n → E.MatrixPosCardBitsData m (E.idealInclusion (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, realInProof_34, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← evalDerivative_2]
    exact hadm x
  have hAy : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have frameInProof_4 : IntegralIdentityLogCondition E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E hMonoIdentity_4 m (r₁ + r₂) _ hm1 realInProof_34 hmn hr mvPolynomialInProof_11
  have hScEqBy : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t z).2)) (q z) := fun z => elimSym_2 _ (hle z).2 _ (hadm z)
  have key := RightInvLeftInvTheory.lamMatrixGt E hxy (fun z => E.idealInclusion (F' (t z).2)) m q X
    (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o)) evalDerivative_2 hqz hJImpl hScEqBy
    (by
      rw [Function.update_self]
      exact RightInvLeftInvTheory.submoduleEqCoeffIdentity E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, RightInvLeftInvTheory.artinLSeriesLocalResolutionDataEq_3 E evalDerivative_2 (X x)]
  rw [RightInvLeftInvTheory.artinLSeriesLocalResolutionDataEq_3 E evalDerivative_2 (X x)] at isIntegralInProof_183
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [intermediateFieldAdjoin_54]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.idealInclusion (F' j) τ₀ k₀ μ ≤ E.idealInclusion (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    RightInvLeftInvTheory.monotoneIdealInclusion E (fun τ₁ j₃ => by
      rw [subfieldInProof_128]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E hCoeffMemExpBound m (r₁ + r₂) e (E.idealInclusion (F' j)) (E.idealInclusion (F' (j + 1))) (fun z => E.idealInclusion (F' (t z.1).2))
    (RightInvLeftInvTheory.submoduleExpIdentity_21 evalDerivative_2 (X x)) (RightInvLeftInvTheory.submoduleExpIdentity_21 (hqz y hxy.symm) (X y))
    (fun z => RightInvLeftInvTheory.submoduleExpIdentity_21 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hreImpl hs
    (elimSym_2 j (by omega) _ hAy) (elimSym_2 j (by omega) _ hAx) (elimSym_2 (j + 1) hj1 _ hAx) (elimSym_2 (j + 1) hj1 _ frameInProof_4)
    (fun z => elimSym_2 _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (flagInProof j (by omega)) (flagInProof (j + 1) hj1) (fun z => flagInProof _ (hle z.1).2) hS mvPolynomialInProof_11
    (RightInvLeftInvTheory.zModGt_3 E hxy q X evalDerivative_2 hqz hJImpl) isIntegralInProof_183
  convert hfin using 5

end ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory

end
