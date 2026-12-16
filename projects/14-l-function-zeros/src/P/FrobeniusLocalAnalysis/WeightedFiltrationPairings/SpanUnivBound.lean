module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ExistsLocalResolutionDataTop
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.HIIndep
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroSubmoduleExpIdentityMLeNData
variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

theorem oneLeDivIffMulPosLt : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hi := F.fderivIdentityLtPow
  have hq : 1 ≤ (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem cartanMatrixPosDef : (0 : ℝ) < E.A := by
  have hβ := E.g.hValuePos
  have hZImpl : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ hZImpl).le]
  exact mul_pos hβ hZImpl

theorem mLeNUnfold : E.MatrixPosCardBitsData F.m F.y F.q :=
  ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => by
    unfold artinLSeriesLocalResolutionData; split_ifs <;> [exact F.valuationLeOne_2.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem mLeNAddApply : E.MatrixPosCardBitsData F.m F.s F.q :=
  ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => by
    have h := F.oneLeDivIffMulPosLt
    simp only [artinLSeriesLocalResolutionData, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.valuationLeOne_2.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem mLeNAdm : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := by
  refine ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold toNNRealInProof_13
    split_ifs
    · have hA : (0 : ℝ) < E.A := cartanMatrixPosDef
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.hMulBound k)
    · exact zero_le_one
  · intro τ j k
    unfold toNNRealInProof_13
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k)) cartanMatrixPosDef.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold toNNRealInProof_13
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem oneBound_226 : 1 ≤ E.Υ := by
  have h5 := E.mBound
  have hP : 0 < E.P := by unfold LocalResolutionData.P; omega
  exact Nat.one_le_pow _ _ hP

theorem topBound_18 : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (oneBound_226 (E := E))) h
  · exact h.le

theorem oneBoundSide : E.NumberFieldCloseLogHeightSetupData F.m 0 F.q₁ := by
  have hU := oneBound_226 (E := E)
  have h4 := F.side.1
  have modularGroup := F.side.2.1
  have hValueNonneg_42 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.mBound; unfold LocalResolutionData.P; omega))
      _ ≤ F.q := modularGroup
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hAddIdentity_122 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have hPowIdentity_796 : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast hValueNonneg_42
    have hUInclusion : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one hUInclusion 3]
    · rcases Nat.eq_or_lt_of_le hU with extInProof | hU2Impl
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← extInProof, Nat.div_one]
        have : U = 1 := by simp [U, ← extInProof]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have hLogIdentity_95 : 2 ≤ E.Υ := hU2Impl
        have hMLeN : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast hLogIdentity_95
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hMLeN hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hValueNonneg_42
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.topBound_18

theorem topBound_9 : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.topBound_18

end NeZeroSubmoduleExpIdentityMLeNData

section
open NeZeroSubmoduleExpIdentityMLeNData

theorem spanUnivBound_4 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.mLeN_2 F.p) - E.S.b F.spanUniv_3 (E.mLeN_2 F.p) ≤
        E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := valuationPrimesBound (L := L) κ
  obtain ⟨c2, h2⟩ := IsGaloisNeZeroTheory_3.existsLocalResolutionDataTop (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have hE1 : E.SubringLamCondition c1 := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c2 := hE.mono (by omega)
  have hy₁ : E.MatrixPosCardBitsData F.m F.y F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.y F.mLeNUnfold F.oneBoundSide F.topBound_9
  have hs₁ : E.MatrixPosCardBitsData F.m F.s F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.s F.mLeNAddApply F.oneBoundSide F.topBound_9
  obtain ⟨hX, hXs, -⟩ := (indepIff (E := F.X) (E' := fun ω k => F.elimInProof_4 k ω)).1 F.valuationIdentity_2
  obtain ⟨hBoundedDegreeIdentity, -⟩ := (iffCardSubmoduleIndep (E := F.elimInProof_4)).1 hXs
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData F.m a q → lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have finsuppSingle_53 : ∀ a : MeasurableBddAboveCarrier L, E.MatrixPosCardBitsData F.m a F.q₁ →
      MatrixDerivationCondition E.w.toExt E.sc.T (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 j)) := by
    intro a ha
    have hZ0 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.hZBound]) _
    have := (h1 E hE1 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.elimInProof_4 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using hZ0) (fun _ => ha) hBoundedDegreeIdentity
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory.LeDivSelfNonemptyOfSumNeZeroTheory.spanEqZero_13, one_smul] using this
  have hfix : ∀ a : MeasurableBddAboveCarrier L, E.MatrixPosCardBitsData F.m a F.q₁ →
      IsFixedByStabilizer (fun ω j => F.elimInProof_4 j ω) (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 j)) := fun a ha =>
    QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hXs _ (fun j => E.ℛ.topInProof_2 (F.elimInProof_4 j) (powDvdIdeal ha) ha.2.2.2.2 (hBoundedDegreeIdentity j))
      (fun j => E.ℛ.fix (F.elimInProof_4 j) (powDvdIdeal ha) ha.2.2.2.2 (hBoundedDegreeIdentity j))
  have hmem : (F.mLeN, E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) ∈ neZeroSubmodule E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.polynomialMvPolynomial, F.X, F.hOneLeM, F.m_le_n, F.mLeNUnfold.2.2.2.1, F.mLeNAdm.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : OrderDualCondition E.w.toSubmoduleMaskElimMaskData.toExt {F.mLeN, E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X}
      {F.spanUniv_3, boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)} := by
    refine LamDenseIsDenseLamData.hIIndep F.valuationIdentity_2 ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (powDvdIdeal F.mLeNUnfold) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (powDvdIdeal F.mLeNAdm) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.mLeN_2 F.p) ≤ E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X)) +
      E.S.b F.spanUniv_3 (E.mLeN_2 F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (finsuppSingle_53 F.y hy₁) (finsuppSingle_53 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, hTendstoIdentity_7⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have hZImpl : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
    have hZp : 0 < E.Z := by linarith
    have hβ := E.g.hValuePos
    have hPowEqPowAdd : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ hZImpl
    have coefficientNormInProof : 1 ≤ E.sc.T := hPowEqPowAdd.trans hZT
    have hTT : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ coefficientNormInProof (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := hTendstoIdentity_7.trans (inv_anti₀ (pow_pos hZp _) hTT)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZp).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ hZp).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end ArtinLSeries.LocalResolutionData

end
