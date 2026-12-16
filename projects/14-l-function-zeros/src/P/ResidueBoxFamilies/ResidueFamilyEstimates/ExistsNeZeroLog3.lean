module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem vLePow {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hv0Impl : 0 ≤ v) (inlInr : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (hvImpl : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have hPowIdentity_328 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have memComplSingletonIff_6 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hPowIdentity_328 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear hPowIdentity_328
  have hExpIdentity_8 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowBound_148 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num]
    rw [← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have ht0Impl : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have powLePowIffRightOfLtOne : 1 / T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
  have wittVector_115 : N ≤ P + 1 := by nlinarith
  have hMvPolynomialNeRightNeZeroOfMulEq : 0 ≤ P * e := by positivity
  have hMulEqLeTrans_19 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right memComplSingletonIff_6 he0) hExpIdentity_8
  have h6Impl : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right memComplSingletonIff_6 hMvPolynomialNeRightNeZeroOfMulEq) hPowBound_148
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right wittVector_115 he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have hMulEqLeMulOfOneLeLeft_24 : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have logHeightLeFinrank : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) hv0Impl
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem existsNeZeroLog_15 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, TendstoNhdsCondition sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AtTopMeasureCondition sc Q b) → Nonempty (w.AtTopMeasureCondition sc Q₂ b) → (∃ ζ' : NeZeroFamZModCellData w sc q' b, NeZeroSubmoduleZModData ζ') →
    ∀ {hMinGt_3 : NeZeroFamZModCellData w sc q b}, NeZeroSubmoduleZModData hMinGt_3 → ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X →
      radius ((univCard θ hMinGt_3.toFamImpl).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ hAlgDistinct _hdvd hq' hQ hLogLePow_11 hQ₂ hLogLePow_18 ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ hMinGt_3 hValueNeZero_28 X hX
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', hMulEqBy_13⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := ZMod q') X hX
  have hHcell_3 : IsUniformLocal (pairVariables X X') := hMulEqBy_13
  obtain ⟨Z, hZImpl⟩ : ∃ Z : MixedSampleSpace → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have hIndepIdentity_28 : IsUniformLocal (pairVariables Z X') := by
    convert IsUniformLocal.addGt hHcell_3 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [hZImpl]
    funext o
    simp [sub_eq_add_neg]
  have hZu : IsUniformLocal Z := hIndepIdentity_28.computableGt
  have hIndepIffIdentity : IsUniformLocal X' := hIndepIdentity_28.snd
  have hIndepIdentity_150 : ArithmeticProofFramework.ResidueGeometry.Indep Z X' := hIndepIdentity_28.pEqZero
  have hIndepIdentity_118 : ArithmeticProofFramework.ResidueGeometry.Indep X X' := hHcell_3.pEqZero
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [hZImpl]
  have hsh : mvPolynomialPolynomial_2 Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [mvPolynomialPolynomial_2, hZImpl]
  have realInProof_54 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)).trans hq'
  have hqQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)).trans hQ
  have hCastPosIdentity_2 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hIndepIffIdentity.H, ZMod.card]
    exact (Real.log_le_log hCastPosIdentity_2 (realInProof_54.trans hqQ)).trans hLogLePow_11
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : IsFixedByStabilizer X (hMinGt_3.Y X) := hMinGt_3.fix X hX
  have hLinearIndependentEqBy_3 : IsFixedByStabilizer Z (hMinGt_3.Y Z) := hMinGt_3.fix Z hZu
  have hSubmoduleMatrixEqSmul_6 : IsFixedByStabilizer X' (θ • entropyFiltration w.A.toGaussianGeometry X') := (submoduleMatrixIsClosed X').1.smul θ _ (submoduleMatrix_3 hIndepIffIdentity.1)
  have hfst : ∀ {Γ Δ : Type} (E : MixedSampleSpace → Γ) (E' : MixedSampleSpace → Δ), IsDeterminedBy E (pairVariables E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : MixedSampleSpace → Γ) (E' : MixedSampleSpace → Δ), IsDeterminedBy E' (pairVariables E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have hHcell_5 : SubmoduleMatrixSubmoduleSize (hMinGt_3.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') :=
    IsFixedByStabilizer.impMono ((submoduleMatrixIsClosed (pairVariables X X')).1.box _ (hfX.mono (hfst X X')) _ (hSubmoduleMatrixEqSmul_6.mono (hsnd X X'))) hHcell_3.1
  have hHcell_6 : SubmoduleMatrixSubmoduleSize (hMinGt_3.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') :=
    IsFixedByStabilizer.impMono ((submoduleMatrixIsClosed (pairVariables Z X')).1.box _ (hLinearIndependentEqBy_3.mono (hfst Z X')) _ (hSubmoduleMatrixEqSmul_6.mono (hsnd Z X'))) hIndepIdentity_28.1
  have h1 := distBound_91 (ζ := hMinGt_3) (θ := θ) hAlgDistinct hθ hQ hLogLePow_11 hT J hQ₂ hLogLePow_18 J₂ hValueNeZero_28 hIndepIffIdentity.1 hIndepIffIdentity hH hZu hIndepIdentity_150
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [hsh] at h1
  have hcXImpl : aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') =
      aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X) := by
    rw [boxMidIdentityEq, lamSubmoduleIdentity hIndepIffIdentity hIndepIdentity_118.symm hfX le_rfl, tsub_self, RadialMetricAction.valueEqZero_3, boxMidIdentityEq, RadialMetricAction.boxEqTop]
  have submoduleMatrix_215 : aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') =
      aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z) := by
    rw [boxMidIdentityEq, lamSubmoduleIdentity hIndepIffIdentity hIndepIdentity_150.symm hLinearIndependentEqBy_3 le_rfl, tsub_self, RadialMetricAction.valueEqZero_3, boxMidIdentityEq, RadialMetricAction.boxEqTop]
  have hd1Impl : dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) ≤ oneInProof sc 2 := by
    have h := distBound_25 hHcell_5 hHcell_6 θ
    rw [hcXImpl, submoduleMatrix_215] at h
    exact h.trans h1
  have hfu : IsFixedByStabilizer Z (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) := submoduleMatrix_35 hZu.1 hLinearIndependentEqBy_3 θ
  have hcell := distBound_83 (ζ := hMinGt_3) (ζ' := ζ') hq' hQ hLogLePow_11 hT J hValueNeZero_28 hζ' hIndepIdentity_28
  rw [hXZ] at hcell
  have hind : conePairing (ζ'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) =
      conePairing (entropyFiltration w.A.toGaussianGeometry Z) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) :=
    IndepIsDenseTheory.matrixIdentity_51 hIndepIdentity_150.symm (matrixCondition_4 w.A.prod (ζ'.mean X' hIndepIffIdentity)) (ζ'.fix X' hIndepIffIdentity)
      (submoduleMatrix_3 hZu.1) hfu
  have prodMulDistribHprod := matrixBound (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) (hMinGt_3.Y X) (entropyFiltration w.A.toGaussianGeometry Z)
  rw [matrixIdentity _ (hMinGt_3.Y X), matrixIdentity _ (entropyFiltration w.A.toGaussianGeometry Z), matrixIdentity _ (hMinGt_3.Y X ⊞₂ _)] at prodMulDistribHprod
  have hq2Impl := matrixLeDist_3 (hMinGt_3.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (ζ'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry Z)
    (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) 0
  rw [matrixEqZero, matrixEqZero] at hq2Impl
  have hDerivativeLeMul : 0 ≤ dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) 0 := dist_nonneg
  have hm2Impl := mul_le_mul_of_nonneg_right hcell hDerivativeLeMul
  have h2 : conePairing (hMinGt_3.Y X) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) ≤
      oneInProof sc 2 * dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hfw : IsFixedByStabilizer X (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) := submoduleMatrix_35 hX.1 hfX θ
  have hSubmoduleMatrixIdentity_37 : SubmoduleMatrixSubmoduleSize (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) := IsFixedByStabilizer.impMono hfw hX.1
  have hpc := projIdentity (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 (hMinGt_3.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
  have hw2Impl : conePairing (hMinGt_3.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) =
      radius (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) ^ 2 := by
    rw [iocIdentity hB hfX θ]
    exact hpc.2.1
  have hopImpl : B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry ⊞₂ B.top w.A.toGaussianGeometry = 0 := by
    rw [boxMidIdentityEq]
    exact FamElimInrDepNilData.topInProof B
  have hp : IdealIndRenameBindData (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry) (hMinGt_3.Y X) := by
    have h := LevelLift.topInProof_4 (W := w.A.toGaussianGeometry) (LevelLift.subringInProof_29 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (IdealIndRenameBindData.addIdentity_25 hopImpl hp 0 θ).2
  rw [zero_add, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at hsplit
  have hValueNonneg_100 : 0 ≤ conePairing (entropyFiltration w.A.toGaussianGeometry X) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) :=
    matrixNonneg submoduleInProof_64 submoduleInProof_68 hX hSubmoduleMatrixIdentity_37
  have h3 : radius (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) ^ 2 ≤ conePairing (hMinGt_3.Y X) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) := by
    have hb := matrixBound (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) (hMinGt_3.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
      (θ • B.top w.A.toGaussianGeometry)
    rw [hsplit, matrixIdentity _ (hMinGt_3.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry), hw2Impl, matrixIdentity _ (θ • B.top w.A.toGaussianGeometry),
      matrixIdentity_4, FamElimInrDepNilData.Is.top (W := w.A.toGaussianGeometry) hB, matrixIdentity _ (hMinGt_3.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg hValueNonneg_100]
  have hq3 := matrixLeDist_3 (hMinGt_3.Y X) 0 (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z))
  rw [matrixEqZero_2, matrixEqZero_2] at hq3
  have htriImpl : dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) 0 ≤
      dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) +
        dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) 0 := by
    linarith [dist_triangle (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) 0,
      dist_comm (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y Z)) (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X))]
  have inlInr : 0 ≤ dist (hMinGt_3.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) 0 := dist_nonneg
  have hMBound := mul_le_mul_of_nonneg_left hd1Impl inlInr
  have hltInProof_2 := mul_le_mul_of_nonneg_left (add_le_add_left hd1Impl (dist (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) 0)) he0
  have hDvdIdentity := mul_le_mul_of_nonneg_left htriImpl he0
  have hvImpl : radius (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) ^ 2 ≤
      oneInProof sc 2 * (radius (aevalEqRange w.A.toGaussianGeometry θ (hMinGt_3.Y X)) + oneInProof sc 2) + radius (hMinGt_3.Y X) * oneInProof sc 2 := by
    show dist _ 0 ^ 2 ≤ oneInProof sc 2 * (dist _ 0 + oneInProof sc 2) + dist (hMinGt_3.Y X) 0 * oneInProof sc 2
    change radius _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, hValuationIdentity_5⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := ZMod Q) X hX
  have hg := (ArtinLSeries.ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory.logBound_81 J (IsUniformLocal.snd (hValuationIdentity_5 : IsUniformLocal (pairVariables X Y₀)))).trans hT.2.1
  have hN : radius (hMinGt_3.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (hValueNeZero_28.powEqFinrank X hX)).2
    linarith
  exact vLePow hT.1 (valueNonneg _) (valueNonneg _) hN hvImpl

end ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory
