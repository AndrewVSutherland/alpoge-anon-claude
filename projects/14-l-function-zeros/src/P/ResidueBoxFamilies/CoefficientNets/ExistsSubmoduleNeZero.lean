module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.RationalPointApproximation.FamilyOperations.DDist
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
public import P.ResidueBoxFamilies.CoefficientNets.ZModGtMatrixSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

set_option maxHeartbeats 800000 in
theorem existsSubmoduleNeZero : ∃ C : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {κ m k N submoduleInProof_18 N₁ : ℕ} [NeZero N]
    [NeZero submoduleInProof_18] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl hMap : ℕ}
    {δ δ' o e S τ : ℝ}, ResidueFamilyEstimates.TendstoNhdsCondition sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (matrixInProof_47 𝓔 N) → Function.Injective (matrixInProof_47 matrixInProof_962 submoduleInProof_18) → matrixInProof_962.Nonempty →
    (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (R / ϖ) o) →
    (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)))) (R / ϖ) o) →
    (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))
      (FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) δ') →
    FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * submoduleInProof_18 →
    FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition matrixInProof_962 submoduleInProof_18) 1) (R₀ / ϖ) o →
    FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R) (FamilyOperations.distDistBound (5 * k : ℝ≥0) id (mulNotMemNonunits matrixInProof_962 submoduleInProof_18 ϖ R)) o →
    ∀ ζ : ∀ α : matrixInProof_2 κ k, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    Le (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁)) (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)
      (FamImpl.smul (5 * k : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) δ →
    Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * toFunToLex τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N submoduleInProof_18 N₁ _ _ _ 𝓔 matrixInProof_962 ϖ R R₀ i₀ kl hMap δ δ' o e S τ hT injRingHom hϖ hAevalMembershipEqMulNonneg hS hinj injectiveMatrix_36 hNeInProof submoduleInProof_709 submoduleInProof_702
    hchainInProof_5 hLe_2 hδ he hle hM inlInProof_57 hτ1 hτ hF argumentInProof_6 ζ hζ hsup
  have valuationAlgebraMap_7 : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) hAevalMembershipEqMulNonneg
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18)
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N)))
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamilyOperations.distDistBound (artinLSeries_26 m k (artinLSeriesFilter_2 i)) id
        (famInProof (w := w) k (artinLSeriesFilter_2 i) (matrixInProof_47 matrixInProof_962 submoduleInProof_18)))) (4 * δ') := by
    intro i
    refine FamilyOperations.actInProof (FamilyOperations.actSmul (hle _) _) ?_
    have hc : ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [padicIntDistinct, artinLSeriesFilter_2] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc hLe_2
  have h1 : Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R)
      (famInProof_3 ϖ R fun v => FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    FamilyOperations.actSmul (FamilyOperations.actInProof_7 injectiveInProof_2 hptImpl (by norm_num) hϖ hL (fun i => submoduleInProof_709 _) (fun i => submoduleInProof_702 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → FamImpl w (CoeffEvalCondition matrixInProof_962 submoduleInProof_18) := fun i =>
    FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) k (artinLSeriesFilter_2 i) (matrixInProof_47 matrixInProof_962 submoduleInProof_18)) with hz
  have hMap_293 : ∀ i, FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamilyOperations.distDistBound (artinLSeries_26 m k (artinLSeriesFilter_2 i)) id
      (famInProof (w := w) k (artinLSeriesFilter_2 i) (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) = FamilyOperations.distDistBound (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [YTsubAddCancelOfLeTheory.famIdentity_8]
    congr 1
    fin_cases i <;> simp [hρ, padicIntDistinct, artinLSeries_26, artinLSeriesFilter_2]
  have hN1 := ArtinLSeries.ShiftedCoefficientFamilies.subInProof_123 injectiveInProof_2 hptImpl (by norm_num) hϖ ρ z (fun i => hchainInProof_5 _)
    (fun i => by rw [← hMap_293 i]; exact submoduleInProof_702 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSumUnivSixIdentity : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have hInjBound : (famInProof_3 ϖ R fun v => FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) =
      FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamilyOperations.distDistBound (ρ i : ℝ≥0) id (z i)) := by
    show FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (FamilyOperations.distDistBound (artinLSeries_26 m k (artinLSeriesFilter_2 i)) id (famInProof (w := w) k (artinLSeriesFilter_2 i) (matrixInProof_47 matrixInProof_962 submoduleInProof_18)))) = _
    simp only [hMap_293]
  have hLinearMapEqInfEqRight : MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R = FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R z) := rfl
  have hcoefImpl : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : FamilyOperations.CondSuccCondition (famInProof_3 ϖ R fun v => FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)))
      (FamilyOperations.distDistBound ((6 * (m - k) : ℕ) : ℝ≥0) id (MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := FamilyOperations.CondSuccCondition.smul 3 hN1
    rw [YTsubAddCancelOfLeTheory.famIdentity_8, hcoefImpl, ← hInjBound, ← hLinearMapEqInfEqRight] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, hmdImpl⟩ := hd
  have hmkImpl : m - k = d := by omega
  have h3 : FamilyOperations.CondSuccCondition (FamilyOperations.distDistBound ((6 * (m - k) : ℕ) : ℝ≥0) id (MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R))
      (FamilyOperations.distDistBound ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)) o := by
    have := FamilyOperations.CondSuccCondition.distDistBound ((6 * (m - k) : ℕ) : ℝ≥0) id argumentInProof_6
    rw [YTsubAddCancelOfLeTheory.addIdentity_335] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [hmkImpl, hmdImpl]
      push_cast
      ring
    rw [hc] at this
    exact this
  have hMulEqBy_83 : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) injRingHom
    positivity
  have hCutEqMin := YTsubAddCancelOfLeTheory.univCard_2 (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) hMulEqBy_83 le_self_add
    (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)
  rw [add_tsub_cancel_left] at hCutEqMin
  have valuationAlgebraMap_5 := YTsubAddCancelOfLeTheory.valuationStrictBound_3
    (FamilyOperations.CondSuccCondition.univCard (5 * m : ℝ≥0) (YTsubAddCancelOfLeTheory.valuationStrictBound_3 h2 h3)) hCutEqMin
  have h4 : Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.distDistBound ((m - k : ℕ) : ℝ≥0) id (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    FamilyOperations.actInProof_2 (FamilyOperations.actUnivCard h1 (5 * m : ℝ≥0)) valuationAlgebraMap_5
  have hp : Le (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁)) (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0) : FamImpl w (CoeffEvalCondition matrixInProof_962 submoduleInProof_18))
      (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0) : FamImpl w (matrixInProof_2 κ k → ZMod N₁)) 0 := by
    have := FamilyOperations.actAevalIff hsup.1 ((m - k : ℕ) : ℝ≥0) (id : CoeffEvalCondition matrixInProof_962 submoduleInProof_18 → CoeffEvalCondition matrixInProof_962 submoduleInProof_18)
      (id : (matrixInProof_2 κ k → ZMod N₁) → (matrixInProof_2 κ k → ZMod N₁)) (fun d a => zMod_15 a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← YTsubAddCancelOfLeTheory.famEqAevalIff, ← YTsubAddCancelOfLeTheory.famEqAevalIff] at this
    exact this
  have h5 : Le (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁)) (FamilyOperations.distDistBound ((m - k : ℕ) : ℝ≥0) id (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R))
      (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0))
        (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))) (0 + δ) := by
    have := FamilyOperations.actInProof_6 (FamilyOperations.eNNRealBound hp hsup)
      (FamImpl.smul ((4 * (m - k) : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
    rw [YTsubAddCancelOfLeTheory.famIdentity_12,
      ← YTsubAddCancelOfLeTheory.famIdentity_9 ((m - k : ℕ) : ℝ≥0) (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [hmkImpl, hmdImpl]
      push_cast
      ring
    rw [hc] at this
    exact this
  have hBijectiveGt : ∀ D : matrixInProof_2 κ k → ZMod N₁, Function.Bijective fun a : CoeffEvalCondition 𝓔 N => matrixZMod_8 (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (matrixInProof_206 k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have h1Impl := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [matrixZMod_8] at h1Impl h2'
      exact Prod.ext h1Impl (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [matrixZMod_8]
  haveI : Nonempty (CoeffEvalCondition matrixInProof_962 submoduleInProof_18) := ⟨(⟨hNeInProof.choose, hNeInProof.choose_spec⟩, 0)⟩
  have hw := ProdCongrApplyCardNbijTheory.zModGtMatrixSubmodule (N := N) (N₁ := N₁) 𝓔 matrixInProof_962 hτ
  have hchain := FamilyOperations.actMemRange h4 h5 hBijectiveGt inlInProof_57 hτ1 (by convert hw) hM
  refine FamilyOperations.actInProof hchain ?_
  have valuationEqOne_5 : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have b1Impl : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left hAevalMembershipEqMulNonneg (by linarith)
  have b2Impl : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right hSumUnivSixIdentity ho.le
  rw [valuationEqOne_5]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [b1Impl, b2Impl, hAevalMembershipEqMulNonneg, ho, hs0, hδ, hLe_2, he]

end ArtinLSeries.CoefficientNets
