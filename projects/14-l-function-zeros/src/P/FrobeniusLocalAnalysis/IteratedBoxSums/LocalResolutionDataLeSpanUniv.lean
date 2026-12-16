module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulLePow
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SumPiEquivProdPiHm
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Small
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Matrix
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.PolynomialMvPolynomial
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeSpanUniv_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ F.spanUniv_14)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (F.spanUniv_14)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := ToExtBigOperatorsTheory.flat hH
  obtain ⟨c₂, h₂⟩ := ToExtBigOperatorsTheory.small hH
  obtain ⟨c₃, h₃⟩ := ToExtBigOperatorsTheory.matrixInProof_15 hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.SubringLamCondition (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.SubringLamCondition c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.SubringLamCondition c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, spanInProof_19, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have hA0Impl : E.A ≠ 0 := by
    have hβ := E.g.hValuePos
    have hZImpl : (0 : ℝ) < E.Z := by linarith [E.hZBound]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ hZImpl)).ne'
  have hR' : ∀ i, ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7 F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7, dif_neg hi]
      exact spanInProof_19.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, boxSum (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using spanInProof_19.zero
    | succ n ih =>
      rw [IndepIsDenseTheory.spanIdentity_22 spanInProof_19 (fun i _ => hu i)]
      exact spanInProof_19.box _ ih _ (hu n)
  have htlImpl : ∀ j, ToExtBigOperatorsTheory.tendstoGtCoeff F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.spanUniv_14 ∈ 𝒦 := spanInProof_19.smul _ _ hτ
  have hassoc : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := IndepIsDenseTheory.shiftElimEq spanInProof_19 hx hy spanInProof_19.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, ToExtBigOperatorsTheory.tendstoGtCoeff F j = ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7 F j ⊞₂ ToExtBigOperatorsTheory.tendstoGtCoeff F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold ToExtBigOperatorsTheory.tendstoGtCoeff
    rw [hn, hn', IndepIsDenseTheory.spanIdentity_25 spanInProof_19 (fun i _ => hR' _), zero_add]
    congr 1
    apply IndepIsDenseTheory.spanIdentity
    intro i _
    congr 1
    omega
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.realInProof_11
  have key : E.S.b F.B (E.S.isUnitIffEval (E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F 0 ⊞₂ (E.A)⁻¹ • F.spanUniv_14))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.isUnitIffEval (E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F F.S.r ⊞₂ (E.A)⁻¹ • F.spanUniv_14))) :=
    ToExtBigOperatorsTheory.mulBoundInProof_155 E.indep F.B hB F.S.r (ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7 F) (ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7 F) (ToExtBigOperatorsTheory.wt F)
      (fun j => E.S.isUnitIffEval (E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F j ⊞₂ (E.A)⁻¹ • F.spanUniv_14)))
      (fun j hj => ToExtBigOperatorsTheory.polynomialMvPolynomial_10 E F j hj) hw hap
      (fun j hj => by
        show E.S.isUnitIffEval (E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F j ⊞₂ (E.A)⁻¹ • F.spanUniv_14)) =
          E.S.isUnitIffEval (E.A • (ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7 F j ⊞₂ (ToExtBigOperatorsTheory.tendstoGtCoeff F (j + 1) ⊞₂ (E.A)⁻¹ • F.spanUniv_14)))
        rw [hsplit j hj, hassoc _ _ _ (hR' j) (htlImpl _) ht])
      (fun j _ => rfl)
  have err := ToExtBigOperatorsTheory.mulLePow_73 k E hk F.S.r realInProof_42
  have hlast : E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F F.S.r ⊞₂ (E.A)⁻¹ • F.spanUniv_14) = F.spanUniv_14 := by
    simp [ToExtBigOperatorsTheory.tendstoGtCoeff, smul_smul, mul_inv_cancel₀ hA0Impl]
  have hOneBound_24 : E.A • (ToExtBigOperatorsTheory.tendstoGtCoeff F 0 ⊞₂ (E.A)⁻¹ • F.spanUniv_14) = REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ F.spanUniv_14 := by
    rw [boxIdentity, smul_smul, mul_inv_cancel₀ hA0Impl, one_smul]
    congr 1
    unfold REqIsGaloisTheory_2.spanUniv_9 LocalResolutionData.spanUniv ToExtBigOperatorsTheory.tendstoGtCoeff
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [IndepIsDenseTheory.spanIdentity_31 spanInProof_19 (fun i _ => hR' i)]
    apply IndepIsDenseTheory.spanIdentity
    intro i _
    rw [ToExtBigOperatorsTheory.artinLSeriesLocalResolutionData_7, dif_pos i.isLt]
  rw [hlast, hOneBound_24] at key
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
