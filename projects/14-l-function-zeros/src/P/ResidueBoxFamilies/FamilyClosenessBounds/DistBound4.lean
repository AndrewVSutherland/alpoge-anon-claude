module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem distBound_165 (hOneLeExp : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hMinGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hMinGt_11 : w.AtTopMeasureCondition sc Q₂ (fun m μ => min (a m μ) θ)) {hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)} (hPowEqOne : NeZeroSubmoduleZModData hMinGt)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry 1 (hMinGt.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X'))
      (hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') ≤ oneInProof sc 2 := by
  classical
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hqqImpl : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)
    linarith
  have hqQ : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)
    linarith
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => IsUniformLocal.computableGt (IsUniformLocal.addGt (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => IsUniformLocal.computableGt (E' := fun o => (V o).2) hV
  let derivationGtGt_2 : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (hMinGt.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let y0Impl : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (hMinGt.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1) hf2)
  have valuationAlgebraMap_5 : CondSuccCondition derivationGtGt_2 y0Impl (oneInProof sc 2) := by
    intro V hV
    have extInProof : IsUniformLocal fun o => (V o).1 := hf2 V hV
    have hU2Impl : IsUniformLocal fun o => (V o).2 := IsUniformLocal.snd (E := fun o => (V o).1) hV
    have hH2 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [hU2Impl.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log hPosOfNeZeroIdentity_2 (hqqImpl.trans hqQ)
        _ ≤ _ := hLogLePow_11
    have key := distBound_91 (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) hOneLeExp hQ hLogLePow_11 hT hMinGt_4
      hQ₂ hLogLePow_18 hMinGt_11 hPowEqOne (β := fun o => (V o).2) hU2Impl.1 hU2Impl hH2 extInProof (IsUniformLocal.pEqZero (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have hvImpl : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right hvImpl (by positivity)
          _ ≤ (q : ℝ) := hq)
    have hsh : mvPolynomialPolynomial_2 (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [mvPolynomialPolynomial_2]
    rw [hsh] at key
    exact key
  have h1 := CondSuccCondition.toExtLeMatrix 1 Prod.fst Prod.snd valuationAlgebraMap_5 (pairVariables Z X') setoidInProof_19
  have hx : IsFixedByStabilizer Z (hMinGt.Y Z) := hMinGt.fix Z hZImpl
  have hx' : IsFixedByStabilizer X' (θ • entropyFiltration w.A.toGaussianGeometry X') := FamImpl.submoduleMatrix_53 (w := w) θ X' hX'
  have h2 := hZSubmoduleMatrixEq (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) y0Impl (pairVariables Z X') setoidInProof_19 hI
    hx hx' (hMinGt.mean Z hZImpl) (FamImpl.valueEqZero_61 (w := w) θ X' hX') rfl
  have e1 : (toExtLeMatrix 1 Prod.fst Prod.snd derivationGtGt_2).Y (pairVariables Z X') =
      aevalEqRange w.A.toGaussianGeometry 1 (hMinGt.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') := rfl
  have e2 : y0Impl.Y (pairVariables Z X') = hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
