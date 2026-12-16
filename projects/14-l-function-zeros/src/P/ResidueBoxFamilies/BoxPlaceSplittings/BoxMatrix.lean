module
public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.StCoprimeOneLeftTheory.ProdEqMulProdSubtypeNeStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

namespace ProdEqMulProdSubtypeNeStTheory_2

theorem oneBound_125 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
  linarith [(sc.existsComputableEffectiveCase P hP).2]

def boxMatrix_2 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.matrixInProof_10 a Q) ≃ Box (e.matrixInProof_10 a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.matrixInProof_10 a Q (e.up π))))

theorem boxMatrixEqZMod {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.matrixInProof_10 a Q)) :
    boxMatrix_2 e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.matrixInProof_10 a Q (e.up π))) := by
  simp [boxMatrix_2]

theorem shiftGt {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (π : Pl)
    {X : MixedSampleSpace → Box (e.matrixInProof_10 a Q)} (hX : IsUniformLocal X) {W : MixedSampleSpace → ZMod a} (indepInProof_42 : Indep W X) :
    IsUniformLocal (fun o => boxMatrix_2 e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => boxMatrix_2 e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.mvPolynomialDvdAeval hX indepInProof_42.symm (boxMatrix_2 e a π)
  exact ⟨(iffCardSubmoduleIndep.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem indepGtBoxMatrix {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.matrixInProof_10 a Q α)]
    (π : Pl) {X : MixedSampleSpace → Box (e.matrixInProof_10 a Q)} (hX : IsUniformLocal X) {W : MixedSampleSpace → ZMod a} (hW : IsUniformLocal W) (indepInProof_42 : Indep W X) :
    Indep (fun o => boxMatrix_2 e a π (W o) (X o) (e.up π)) (fun o => zMod_48 e a π (X o)) := by
  classical
  have hqa : e.matrixInProof_10 a Q (e.up π) = a * Q (e.up π) := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]
  have hdvd : a ∣ e.matrixInProof_10 a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have hNeInProof : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.matrixInProof_10 a Q) × ZMod a →
      ZMod (e.matrixInProof_10 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.matrixInProof_10 a Q β))) :=
    fun p => (boxMatrix_2 e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, boxMatrixEqZMod, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.matrixInProof_10 a Q) × ZMod a) = Fintype.card
      (ZMod (e.matrixInProof_10 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.matrixInProof_10 a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have pairInProof_27 : IsUniformLocal (pairVariables X W) := indepIff.2 ⟨hX, hW, indepInProof_42.symm⟩
  have hΨ : IsUniformLocal (pairVariables (fun o => boxMatrix_2 e a π (W o) (X o) (e.up π))
      (pairVariables (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    ExportDependsOnTheory.submoduleIndep pairInProof_27 Ψ
  refine (indepIff.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, hNeInProof⟩
  have hmodImpl : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [zMod_48, InjectiveElimCondition.boxInProof_2]
  rw [hlo, hmodImpl]

end ProdEqMulProdSubtypeNeStTheory_2

theorem zModLeMatrix_8 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hlo : 3 ≤ sc.lo)
    (boxInProof_31 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α))
    (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) (X : MixedSampleSpace → Box (e.matrixInProof_10 a Q)) (hX : IsUniformLocal X) (π : Pl) :
    -(50 * sc.e * radius ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o)))) ≤
      conePairing ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π)))
        ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := fixInProof_2.1; omega⟩
  have hXc : ∀ α, IsUniformLocal fun o => X o α := (iffCardSubmoduleIndep.1 hX).1
  have hqa : e.matrixInProof_10 a Q (e.up π) = a * Q (e.up π) := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]
  obtain ⟨W, hIsUnitEqBy, indepInProof_42⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ZMod a) hX.1
  have hLocIdentity : Loc W := hIsUnitEqBy.1
  obtain ⟨hShiftGt_2, hShiftGt⟩ := ProdEqMulProdSubtypeNeStTheory_2.shiftGt π hX indepInProof_42
  have hBox_8 := ProdEqMulProdSubtypeNeStTheory_2.indepGtBoxMatrix π hX hIsUnitEqBy indepInProof_42
  have hlowImpl : IsUniformLocal fun o => zMod_48 e a π (X o) := comapGt (zMod_44 e fixInProof_2 π) X hX
  have logInProof_160 : IsDeterminedBy (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have hZModIdentity_72 : IsDeterminedBy (fun o => zMod_48 e a π (X o)) X := fun ω ω' h => congrArg (fun x => zMod_48 e a π x) h
  have hSubmoduleMatrixEqFix_2 : IsFixedByStabilizer X ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hXc _)).mono logInProof_160
  have hSubmoduleMatrixEqFam_2 : IsFixedByStabilizer (fun o => zMod_48 e a π (X o)) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) :=
    (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ hlowImpl
  have hSubmoduleMatrixGtBoxMatrix : IsFixedByStabilizer (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ hShiftGt_2
  have hMatrixConditionIdentity_25 : IsPolarToInvariants ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) :=
    matrixCondition_4 w.A.prod ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ hShiftGt_2)
  have linkInProof_3 : IsPolarToInvariants (entropyFiltration w.A.toGaussianGeometry W) := matrixCondition hLocIdentity
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer W (entropyFiltration w.A.toGaussianGeometry W) := submoduleMatrix_3 hLocIdentity
  have hMatrixEqBy := IndepIsDenseTheory.matrixIdentity_51 indepInProof_42 linkInProof_3 hSubmoduleMatrixIdentity hSubmoduleMatrixEqFix_2 (hSubmoduleMatrixEqFam_2.mono hZModIdentity_72)
  have hMatrixEqBy_9 : conePairing ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π)))
      ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) = 0 := by
    have := IndepIsDenseTheory.matrixIdentity_51 hBox_8 hMatrixConditionIdentity_25 hSubmoduleMatrixGtBoxMatrix (ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) hSubmoduleMatrixEqFam_2
    simpa only [boxEqTop, matrixEqZero_2] using this
  have hMatrixIdentity_58 : conePairing (entropyFiltration w.A.toGaussianGeometry W) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) = 0 := by
    have := IndepIsDenseTheory.matrixIdentity_51 (indepInProof_42.mono (fun _ _ h => h) hZModIdentity_72) linkInProof_3 hSubmoduleMatrixIdentity (ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) hSubmoduleMatrixEqFam_2
    simpa only [boxEqTop, matrixEqZero_2] using this
  have hMatrixBoundIdentity_8 := matrixBound ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o)))
    ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π)))
    (entropyFiltration w.A.toGaussianGeometry W)
  rw [matrixIdentity _ ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y _), matrixIdentity _ (entropyFiltration w.A.toGaussianGeometry W), hMatrixEqBy_9, hMatrixIdentity_58,
    matrixIdentity] at hMatrixBoundIdentity_8
  have hpr : eventProbability (fun o => lieLeNorm (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * lieLeNorm (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, lieLeNorm (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * lieLeNorm (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.matrixInProof_10 a Q (e.up π) - 1 : ℕ)) : ZMod (e.matrixInProof_10 a Q (e.up π))) := by
      intro o ho
      by_contra hNeInProof
      apply ho
      have hvImpl := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.matrixInProof_10 a Q (e.up π) - 1 := fun h => hNeInProof (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have hMulIdentity_57 : a ≤ e.matrixInProof_10 a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.matrixInProof_10 a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.matrixInProof_10 a Q (e.up π) := by omega
      have hBoxMatrixEqAdd : (ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [ProdEqMulProdSubtypeNeStTheory_2.boxMatrixEqZMod, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [lieLeNorm, hBoxMatrixEqAdd]
      push_cast
      ring
    calc _ ≤ eventProbability (fun o => X o (e.up π) = (((e.matrixInProof_10 a Q (e.up π) - 1 : ℕ)) : ZMod (e.matrixInProof_10 a Q (e.up π)))) :=
          AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
      _ = 1 / Fintype.card (ZMod (e.matrixInProof_10 a Q (e.up π))) := (hXc _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have hq0Impl : (0 : ℝ) < e.matrixInProof_10 a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have submoduleZMod_124 := (J' (e.up π)).hat
        have hHahnSeriesIdentity : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (ProdEqMulProdSubtypeNeStTheory_2.oneBound_125 sc)
        rw [div_le_div_iff₀ hq0Impl (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := MatrixDimDimData.distLeMul_10 w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) hLocIdentity hcard hShiftGt_2 hShiftGt (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (hXc _) hpr
  have hA : 0 ≤ conePairing (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := by linarith [hMatrixBoundIdentity_8]
  have hB : conePairing (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) - conePairing ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) ≤
      dist (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) * radius ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := by
    have h5 : conePairing (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) = conePairing ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := by
      rw [boxMidIdentityEq]; exact hMatrixEqBy
    have hq := matrixLeDist_3 (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) 0
    rw [matrixEqZero, matrixEqZero, h5] at hq
    have sqrtLog_7 : dist ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) 0 = radius ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := rfl
    rw [sqrtLog_7] at hq
    linarith
  have hC : dist (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => ProdEqMulProdSubtypeNeStTheory_2.boxMatrix_2 e a π (W o) (X o) (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) ⊞₂ (entropyFiltration w.A.toGaussianGeometry W)) * radius ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) ≤ 50 * sc.e * radius ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (valueNonneg _)
  linarith

end ArtinLSeries.BoxShearEstimates.BoxStTheory.StCoprimeOneLeftTheory.ProdEqMulProdSubtypeNeStTheory
