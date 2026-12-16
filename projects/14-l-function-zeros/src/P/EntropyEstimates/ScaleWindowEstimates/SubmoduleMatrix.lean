module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.HgoalCoprimeOneLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter

private theorem toFunInvFunGt {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : MixedSampleSpace → ∀ α, Γ α} {X : MixedSampleSpace → ∀ α, Δ α} (h : IsUniformLocal (pairVariables A X)) :
    (∀ α, IsUniformLocal fun o => (A o α, X o α)) ∧ MutuallyIndependent fun α o => (A o α, X o α) := by
  have hu : IsUniformLocal (fun o (α : σ) => (A o α, X o α)) :=
    IsUniformLocal.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniqueApplySymmApply
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact iffCardSubmoduleIndep.1 hu

theorem submoduleMatrix_148 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : matrixInProof_2 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (a α)) {Q₂ : matrixInProof_2 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q₂ α) (a α)) (matrixInProof_965 : ∀ α : matrixInProof_2 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : matrixInProof_2 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {qInProof t : ℝ}
    (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (ht : ∀ i, qInProof / Q i ≤ t) (idealMembershipAddBound : t ≤ 1 / 4)
    (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → ∀ α : matrixInProof_2 κ m, ZMod (Q₂ α))
    (hU : IsUniformLocal (pairVariables D (pairVariables B' X))) :
    dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry D)
      ((FamImpl.productSubmodules fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((matrixInProof_47 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤
      √(Fintype.card (matrixInProof_2 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (matrixInProof_2 κ m) * (20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (matrixInProof_2 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, hDi⟩ := (indepIff (E := D) (E' := pairVariables B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (indepIff (E := B') (E' := X)).1 hBX
  set V : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_19 1 (B' o) (X o) with hV
  have hOneIdentity_15 : IsUniformLocal V := FamilyOperations.comapGt zModToFun _ hBX
  have hFV : IsDeterminedBy V (pairVariables B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show zMod_19 1 (B' o) (X o) = zMod_19 1 (B' o') (X o')
    rw [h1, h2]
  have hVD : Indep V D := hDi.symm.mono hFV (ExportDependsOnTheory.submoduleInjectiveSubmodule D)
  have hDV : IsUniformLocal (pairVariables D V) := indepIff.2 ⟨hD, hOneIdentity_15, hVD.symm⟩
  obtain ⟨hcu, hci⟩ := toFunInvFunGt hDV
  have hDs := (iffCardSubmoduleIndep (E := fun α o => D o α)).1 hD
  have hVs := (iffCardSubmoduleIndep (E := fun α o => V o α)).1 hOneIdentity_15
  have hHBIdentity_5 := (iffCardSubmoduleIndep (E := fun α o => B' o α)).1 hB'
  have hF : entropyFiltration w.A.toGaussianGeometry D = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => D o α :=
    (spanIdentity_11 w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : matrixInProof_2 κ m, MixedSampleSpace → ZMod (Q₂ α) := fun α => mvPolynomialPolynomial_2 (fun o => D o α) (lieLeNorm fun o => V o α) with hW
  have hDiv : ∀ α : matrixInProof_2 κ m, Indep (fun o => D o α) (lieLeNorm fun o => V o α) := fun α =>
    ((indepIff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [lieLeNorm, h])
  have hIsUnitEqBy : ∀ α, IsUniformLocal (W α) := fun α => ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : matrixInProof_2 κ m, MixedSampleSpace → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((matrixInProof_47 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have hHB'X : ∀ α, IsUniformLocal (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + matrixInProof_47 𝓔 N (X o) α) :=
      hDi.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, mvPolynomialPolynomial_2]
    push_cast
    ring
  set x : matrixInProof_2 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : matrixInProof_2 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : matrixInProof_2 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set submoduleZMod_2 : matrixInProof_2 κ m → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry fun o => D o α with hFMemIntermediateField
  have hgoal : dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (X o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry D)
      ((FamImpl.productSubmodules fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((matrixInProof_47 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ entropyFiltration w.A.toGaussianGeometry D) =
      dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ submoduleZMod_2) := by
    rw [hF]; rfl
  rw [hgoal]
  set submoduleExpIdentity_31 : ∀ α : matrixInProof_2 κ m, MixedSampleSpace → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with hBoundedDegreeIdentity
  have hmem : ∀ α, x α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧ y α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧
      submoduleZMod_2 α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (hIsUnitEqBy α)).mono fun o o' h => ?_, (J₂ α).mean _ (hIsUnitEqBy α)⟩,
      ⟨(submoduleMatrix_3 (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
    · simpa using FamImpl.valueEqZero_61 (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ submoduleZMod_2 α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ submoduleZMod_2 α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (distIdentity_18 w.A hci hxf hyf).1
  rw [← (distIdentity_18 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (distIdentity_18 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ submoduleZMod_2 α) (x α ⊞₂ submoduleZMod_2 α) ≤ 50 * sc.e := fun α => by
    have hIndepIdentity_77 : Indep (fun o => V o α) (fun o => D o α) :=
      ((indepIff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have hCastPosIdentity_3 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hCardEqBy_71 : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine ArtinLSeries.MatrixDimDimData.distLeMul_10 w (J₂ α) (J α) (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 hCardEqBy_71 (hVs.1 α) hIndepIdentity_77 (fun d => ((d.val : ℕ) : ℤ)) (hIsUnitEqBy α) ?_
    have hInrGt_2 := submoduleZModLePow (X := fun o => D o α) (V := lieLeNorm fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [lieLeNorm]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ hCastPosIdentity_3 (by norm_num)]
      linarith [matrixInProof_965 α]
    refine le_trans (le_of_eq ?_) (hInrGt_2.trans hle)
    simp [lieLeNorm, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J₂ α) (J₂ α) (hIsUnitEqBy α) (hHB'X α) idealMembershipAddBound ?_
    have hbasisInProof : Indep (fun o => B' o α) (fun o => matrixInProof_47 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hInrGt_2 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow (X := fun o => B' o α) (V := fun o => matrixInProof_47 𝓔 N (X o) α) (hHBIdentity_5.1 α) hbasisInProof
      (b := qInProof) (fun o => matrixInProof_955 (X o) α)
    refine le_trans ?_ (hInrGt_2.trans (ht α.2))
    unfold eventProbability
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro hNeInProof
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + matrixInProof_47 𝓔 N (X o) α := by
      have : V o α = B' o α + ((matrixInProof_47 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, zMod_19]
      rw [this]; exact hNeInProof
    have hMulIdentity_14 : W α o = W₂ α o := by
      simp only [hW, hW₂, mvPolynomialPolynomial_2, lieLeNorm]
      rw [hV']
      push_cast
      ring
    simp only [lieLeNorm, hMulIdentity_14]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.valuePos; positivity
  have hd1Impl : dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ submoduleZMod_2) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ submoduleZMod_2) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ submoduleZMod_2 α) (y α ⊞₂ submoduleZMod_2 α) ^ 2 ≤ ∑ _α : matrixInProof_2 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hd2Impl : dist (boxSum Finset.univ y ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ submoduleZMod_2) ≤
      M * (20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T) := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : matrixInProof_2 κ m, (20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ submoduleZMod_2)
      ≤ dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ submoduleZMod_2) +
        dist (boxSum Finset.univ y ⊞₂ boxSum Finset.univ submoduleZMod_2) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ submoduleZMod_2) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * binEntropyBound (2 * t + 2 * sc.τ) sc.T) := add_le_add hd1Impl hd2Impl

end ArtinLSeries.HgoalCoprimeOneLeftTheory
