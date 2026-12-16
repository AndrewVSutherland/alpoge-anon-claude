module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixLeCard
public import P.EntropyEstimates.ScaleWindowEstimates.CardLePow
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.BoxMatrixEq
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.BExistsPrimeLtAndLeTwoMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroLeLog_12 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)) (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q),
      IsUniformLocal (fun o => (X₀ o, D o, B' o)) →
      conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)))
               (entropyFiltration w.A.toGaussianGeometry (fun o => zMod_19 1 (B' o) (X₀ o))) ≤ ResidueFamilyEstimates.oneInProof sc 1 ∧
      conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)))
               (entropyFiltration w.A.toGaussianGeometry X₀) = 0 ∧
      conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)))
               (entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) X₀)) =
        conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
                 (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)))
          (entropyFiltration w.A.toGaussianGeometry (fun o => zMod_19 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, hHsnIdentity⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_12 J N₁ _ hNatAbs hN₁ X₀ D B' hU
  have hε := hS.ε_pos
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hLe_120, realInProof_141⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.cardDepLe]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have hArtinLSeriesIdentity_4 : ∀ α : matrixInProof_2 κ m, ArtinLSeries.InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero cF sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N :=
    fun α => ArtinLSeries.HgoalCoprimeOneLeftTheory.artinLSeries_37 hE hS (by norm_num) (by omega) hExistsPrimeLtAndLeTwoMulExp hLe_120 realInProof_141 α
  have hEqInProof_35 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.cardDepLe]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ coefficientNormInProof (by omega)
    have h4 := hS.posCardLe
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
    have h6Impl : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hByIdentity_126 : (N : ℝ) / 2 ≤ qInProof := by
    obtain ⟨dimInProof_29⟩ : Nonempty MixedSampleSpace := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hPowIdentity]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : matrixInProof_2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ dimInProof_29).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hvalImpl : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := matrixInProof_955 (e, fun _ => 0) α₁
    have h2 := matrixInProof_955 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [matrixInProof_47, ZMod.val_zero, hvalImpl] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : matrixInProof_2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have polynomialCondition_12 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans hNatAbs (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) hEqInProof_35) (le_self_pow₀ coefficientNormInProof (by omega))
    have inlInr : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ qInProof * sc.T ^ (cF + 100) := mul_le_mul hByIdentity_126 h2 (by norm_num) (by linarith)
  have hLogEqMulLeMulOfNonnegLeft : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hLogLePow_12 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hPowEqBy_410 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have h10Impl : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.cardDepLe]
    have hBInProof_5 : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact realInProof_141
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hBInProof_5 m) (pow_le_pow_right₀ h10Impl hS.hMLeR)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hLogLePow_14 : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.leTransLe
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.hPowBound_7
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6Impl : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_19 1 (B' o) (X₀ o)
  have hU' : IsUniformLocal (pairVariables B' (pairVariables X₀ D)) := by
    let e : CoeffEvalCondition 𝓔 N × ((matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q) ≃ AffineHeightSubfieldCondition (κ := κ) Q × (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact FamilyOperations.comapGt (cardOfBijectiveCardCongrGt e.bijective) _ hU
  have hV : IsUniformLocal (pairVariables B'' (pairVariables X₀ D)) := by
    have h := IsUniformLocal.addGt hU' (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * matrixInProof_47 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : AffineHeightSubfieldCondition (κ := κ) Q))
    exact h
  obtain ⟨hIndepIff_27, hXD, hIndepIff_21⟩ := (indepIff).1 hV
  obtain ⟨hIndepIff_11, hValuationEqOne, hEvalAddMonoidHom⟩ := (indepIff).1 hXD
  have hIndepEqMono_16 : Indep B'' D := hIndepIff_21.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.2)
  have hIndepIdentity_46 : Indep B'' X₀ := hIndepIff_21.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.1)
  have hIndepIdentity_113 : Indep X₀ (pairVariables B'' D) := (Indep.elimInProof hIndepIff_21 hEvalAddMonoidHom).2
  have hBEqIndepIff : IsUniformLocal (pairVariables B'' D) := (indepIff).2 ⟨hIndepIff_27, hValuationEqOne, hIndepEqMono_16⟩
  let F : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q α.2)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl
  let Vf : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have hByIdentity_307 : IsUniformLocal Vf := by
    have h := IsUniformLocal.addGt hBEqIndepIff (fun d : matrixInProof_2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : AffineHeightSubfieldCondition (κ := κ) Q))
    exact ((indepIff).1 h).1
  set f := (FamImpl.productSubmodules F).Y Vf with eNNReal_17
  have hfN : IsPolarToInvariants f := matrixCondition_2 ((FamImpl.productSubmodules F).mean Vf hByIdentity_307)
  have hSubmoduleMatrixIdentity_118 : IsFixedByStabilizer (pairVariables B'' D) f := IsFixedByStabilizer.mono ((FamImpl.productSubmodules F).fix Vf hByIdentity_307) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [Vf, h.1, h.2])
  have logInProof_160 : Loc X₀ := hIndepIff_11.1
  have hlowerEq : Loc B'' := hIndepIff_27.1
  have hMatrixEqBy_9 : conePairing f (entropyFiltration w.A.toGaussianGeometry X₀) = 0 :=
    ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory.matrixEqZero_43 hIndepIdentity_113.symm hfN hSubmoduleMatrixIdentity_118 (submoduleMatrix_3 (W := w.A.toGaussianGeometry) logInProof_160)
  have distCone : IsFixedByStabilizer (pairVariables B'' D) (entropyFiltration w.A.toGaussianGeometry B'') := IsFixedByStabilizer.mono (submoduleMatrix_3 (W := w.A.toGaussianGeometry) hlowerEq)
    (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h; exact h.1)
  have hMatrixIdentity_58 : conePairing f (entropyFiltration w.A.toGaussianGeometry (pairVariables B'' X₀)) = conePairing f (entropyFiltration w.A.toGaussianGeometry B'') := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hIndepIdentity_46).1, boxMidIdentityEq, matrixIdentity,
      IndepIsDenseTheory.matrixIdentity_51 hIndepIdentity_113 (matrixCondition (W := w.A.toGaussianGeometry) logInProof_160) (submoduleMatrix_3 (W := w.A.toGaussianGeometry) logInProof_160)
        distCone hSubmoduleMatrixIdentity_118, matrixIdentity]
  have submoduleZMod_126 : ∀ α (B₀ : MixedSampleSpace → ZMod (Q α.2)) (Y₀ : MixedSampleSpace → ZMod N₁), IsUniformLocal (pairVariables B₀ Y₀) →
      conePairing ((F α).Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm Y₀))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, hCoeffMemSubring, hp, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hexpImpl, hmn, hst, hle1, hon, hsupp, -, -⟩ := hArtinLSeriesIdentity_4 α
    exact hHsnIdentity w sc g hR hCoeffMemSubring q₀ hp hMulLeMulOfNonnegLeftIdentity_3 (i₀ - kl) (kl + hMap) hAlgebraMapEqLL hexpImpl (icoIndicator_2 g i₀ kl hMap α) m hmn hst hle1 hon
      hsupp N₁ hPowEqBy_410 (Q α.2) (polynomialCondition_12 α.2) (hLogEqMulLeMulOfNonnegLeft α.2) (J α) B₀ Y₀ hu
  have hMatrixIdentity_6 := ArtinLSeries.HgoalCoprimeOneLeftTheory.matrixLeCard_5 w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) submoduleZMod_126
  have hVfImpl : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = Vf := by
    funext ω α
    simp [Vf, zMod_2]
  rw [hVfImpl] at hMatrixIdentity_6
  have hMatrixEqBy : conePairing f (entropyFiltration w.A.toGaussianGeometry B'') ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
    refine hMatrixIdentity_6.trans ?_
    have h1 : (Fintype.card (matrixInProof_2 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ hT0Impl.ne', one_mul]
      exact hLogLePow_14.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
    refine h1.trans ?_
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  exact ⟨hMatrixEqBy, hMatrixEqBy_9, hMatrixIdentity_58⟩

end ArtinLSeries.Filter.BExistsPrimeLtAndLeTwoMulTheory
