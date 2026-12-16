module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.MPosBaseTheory

open ArtinLSeries.Base ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

theorem bijectiveGt {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => zMod_2 (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [zMod_2] using this
  · funext α
    simp [zMod_2]

theorem submoduleGt_16 {κ m : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {N N₁ : ℕ} (d : matrixInProof_2 κ m → ZMod N₁) :
    Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [zMod_15, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((bijectiveGt (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (bijectiveGt (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem actInProof_33 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (distDistBound ρ φ ξ) y δ := by
  have h1 := eNNRealBound h (actAevalIff (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : CondSuccCondition (add ξ (distDistBound ρ φ (aevalIff : FamImpl w Γ))) (distDistBound ρ φ ξ) 0 := by
    intro X _
    simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, xIdentity]
  have hn' : CondSuccCondition (add y (distDistBound ρ (fun _ : Δ => ()) (aevalIff : FamImpl w Δ))) y 0 := by
    intro X _
    simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, valueEqZero_20]
  simpa using actInProof_2 (actInProof_3 h1 hn) hn'

theorem existsNeZeroMatrix_11 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (matrixInProof_2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m α.2).of_applyInProof h η),
          Le (matrixZMod_14 𝓔 N Q) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
            (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
          Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) e₁) →
      distLeAdd (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) S Λ e → RationalPointInProof (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le zMod_2 (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (e₁ + ResidueFamilyEstimates.oneInProof sc 9)) := by
  refine ⟨0, fun ce _ CsImpl cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 actInProof_41 U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ hupImpl _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, actInProof_41.1.choose_spec⟩⟩
  have hU := hupImpl N₁ hN hN₁ ζ hζ
  have h2 := actInProof_33 hU (fun d => submoduleGt_16 (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := actGt_3 h2 (Equiv.prodComm (matrixInProof_2 κ m → ZMod N) ↥𝓔)
  have h4 := pushInProof (Φ := ↥𝓔) (hMap_290 := zMod_2 (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => bijectiveGt d) (fun _ _ => rfl) h3
  have h5 := actSmul h4 (5 * m : ℝ≥0)⁻¹
  have hn : CondSuccCondition (FamImpl.smul (5 * m : ℝ≥0)⁻¹ (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
      (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X)
      ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have h6Impl := actInProof_2 h5 hn
  refine actInProof h6Impl ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.subfieldIdentity_2.1
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end ArtinLSeries.Base.MPosBaseTheory
