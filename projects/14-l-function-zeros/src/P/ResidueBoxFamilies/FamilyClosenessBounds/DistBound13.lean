module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

namespace RpowAddOnePowRpowInvNatCastTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem integrableOnEqIoi (x y : w.A.M.F) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold conePairing
  ring

theorem powBoundInProof_193 (sc : UltrafilterTendstoAtTopRepData) (hT : TendstoNhdsCondition sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h10Impl : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h10Impl.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hr

theorem powBoundInProof_1877 (sc : UltrafilterTendstoAtTopRepData) (hT : TendstoNhdsCondition sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (powBoundInProof_193 sc hT (by norm_num) hc) (Real.rpow_nonneg hT0Impl.le _)

theorem mulLePow_92 (sc : UltrafilterTendstoAtTopRepData) (hT : TendstoNhdsCondition sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 hT0Impl.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one hT0Impl.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)

theorem powIdentity_944 (sc : UltrafilterTendstoAtTopRepData) (hT : TendstoNhdsCondition sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]
  norm_num

theorem powBoundInProof_996 (sc : UltrafilterTendstoAtTopRepData) (hT : TendstoNhdsCondition sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := powBoundInProof_193 sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem indepGt_5 {W : MixedSampleSpace → ZMod Q'} {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q}
    (h : IsUniformLocal fun o => (W o, (B o, X o))) :
    IsUniformLocal W ∧ IsUniformLocal B ∧ IsUniformLocal X ∧ IsUniformLocal (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : IsUniformLocal (pairVariables B X) := IsUniformLocal.snd (E := W) (E' := pairVariables B X) h
  exact ⟨IsUniformLocal.computableGt (E := W) (E' := pairVariables B X) h, IsUniformLocal.computableGt hBX, IsUniformLocal.snd hBX, hBX,
    IsUniformLocal.pEqZero (E := W) (E' := pairVariables B X) h, (IsUniformLocal.pEqZero hBX).symm⟩

theorem indepGt_32 {W : MixedSampleSpace → ZMod Q'} {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q}
    (h : IsUniformLocal fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    IsUniformLocal (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := indepGt_5 h
  have hs := Indep.mvPolynomialDvdAeval hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end RpowAddOnePowRpowInvNatCastTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem distBound_186 (hagImpl : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (lab_2 : w.AtTopMeasureCondition sc Q a) (CoprimeSupportSupMatrixToEData : w.AtTopMeasureCondition sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogLePow_19 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (eInProof_4 : w.AtTopMeasureCondition sc Q' a)
    {ζ : NeZeroFamZModCellData w sc q a} (hζ : NeZeroSubmoduleZModData ζ) {W : MixedSampleSpace → ZMod Q'} {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q}
    (hGt_26 : IsUniformLocal fun o => (W o, (B o, X o))) :
    dist (eInProof_4.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (CoprimeSupportSupMatrixToEData.Y B) ^ 2 ≤
      dist (lab_2.Y (fun o => B o + ((X o).val : ZMod Q))) (CoprimeSupportSupMatrixToEData.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := RpowAddOnePowRpowInvNatCastTheory.indepGt_5 hGt_26
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, hVBImpl⟩ := RpowAddOnePowRpowInvNatCastTheory.indepGt_32 hGt_26
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV hVBImpl
  simp only [← add_assoc] at hV hVBImpl
  have hS : IsUniformLocal fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.mvPolynomialDvdAeval hB (IsUniformLocal.pEqZero hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with hVdef
  set S := fun o => B o + ((X o).val : ZMod Q) with hSdef
  set F := entropyFiltration w.A.toGaussianGeometry B with hF
  have h0 : conePairing (eInProof_4.Y V) (CoprimeSupportSupMatrixToEData.Y B) = 0 :=
    matrixEqZero_3 hVBImpl (matrixCondition_4 w.A.prod (eInProof_4.mean V hV)) (eInProof_4.fix V hV) (CoprimeSupportSupMatrixToEData.fix B hB)
  have hn1 := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w eInProof_4 hV)
  have hn2 := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w lab_2 hS)
  have differentiableOnEqExp : Real.log Q ≤ sc.T / 2 := hLogLePow_11.trans (RpowAddOnePowRpowInvNatCastTheory.powBoundInProof_996 sc hT)
  have hsh : mvPolynomialPolynomial_2 B (lieLeNorm X) = S := by
    funext o
    simp [mvPolynomialPolynomial_2, lieLeNorm, hSdef]
  have hc := ζ.cell Q hQ differentiableOnEqExp lab_2 B X hBX
  rw [hsh] at hc
  have hIsPrimitiveRootIdentity : IsPolarToInvariants (ζ.Y X) := matrixCondition_4 w.A.prod (ζ.mean X hX)
  have hprodImpl := (distIdentity_2 (Z := X) (Z' := B) hXB hIsPrimitiveRootIdentity (x' := 0) (fun p _ => by simp)
    (by rwa [boxEqTop]) (ζ.fix X hX) (submoduleMatrixIsClosed X).1.zero (submoduleMatrix_3 hB.1) (CoprimeSupportSupMatrixToEData.fix B hB)).2.1
  rw [xIdentity, matrixEqZero, zero_add] at hprodImpl
  have hsup := matrixBound (CoprimeSupportSupMatrixToEData.Y B) (lab_2.Y S) F
  have hlip := matrixLeDist (CoprimeSupportSupMatrixToEData.Y B) (lab_2.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := valueNonneg (CoprimeSupportSupMatrixToEData.Y B)
  have hPowEqZeroLe_2 := LeOneAddRightTheory.powBoundInProof_245 hT CoprimeSupportSupMatrixToEData hB
  have hg : radius (CoprimeSupportSupMatrixToEData.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := RpowAddOnePowRpowInvNatCastTheory.powBoundInProof_193 sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (radius (CoprimeSupportSupMatrixToEData.Y B) - 1)]
  have hd : radius (CoprimeSupportSupMatrixToEData.Y B) * dist (lab_2.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc radius (CoprimeSupportSupMatrixToEData.Y B) * dist (lab_2.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ radius (CoprimeSupportSupMatrixToEData.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := matrixIdentity (CoprimeSupportSupMatrixToEData.Y B) (ζ.Y X ⊞₂ F)
  have c2 := matrixIdentity (CoprimeSupportSupMatrixToEData.Y B) F
  have c3Impl := matrixIdentity (lab_2.Y S) (CoprimeSupportSupMatrixToEData.Y B)
  have he := RpowAddOnePowRpowInvNatCastTheory.mulLePow_92 sc hT
  have hr := RpowAddOnePowRpowInvNatCastTheory.powIdentity_944 sc hT
  have hm := RpowAddOnePowRpowInvNatCastTheory.powBoundInProof_1877 sc hT (c := 206) (by norm_num)
  rw [RpowAddOnePowRpowInvNatCastTheory.integrableOnEqIoi, RpowAddOnePowRpowInvNatCastTheory.integrableOnEqIoi, h0]
  nlinarith

theorem distBound_213 (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (hLogLePow_19 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) (CoprimeSupportSupMatrixToEData : w.AtTopMeasureCondition sc Q g) (eInProof_4 : w.AtTopMeasureCondition sc Q' a) {ζ : NeZeroFamZModCellData w sc q a}
    (hζ : NeZeroSubmoduleZModData ζ) {W : MixedSampleSpace → ZMod Q'} {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q}
    (hGt_26 : IsUniformLocal fun o => (W o, (B o, X o))) :
    dist (eInProof_4.Y (fun o => W o + ((X o).val : ZMod Q'))) (CoprimeSupportSupMatrixToEData.Y B) ^ 2 ≤
      dist (ζ.Y X) (CoprimeSupportSupMatrixToEData.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := RpowAddOnePowRpowInvNatCastTheory.indepGt_5 hGt_26
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, hVBImpl⟩ := RpowAddOnePowRpowInvNatCastTheory.indepGt_32 hGt_26 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV hVBImpl
  set V := fun o => W o + ((X o).val : ZMod Q') with hVdef
  have h0 : conePairing (eInProof_4.Y V) (CoprimeSupportSupMatrixToEData.Y B) = 0 :=
    matrixEqZero_3 hVBImpl (matrixCondition_4 w.A.prod (eInProof_4.mean V hV)) (eInProof_4.fix V hV) (CoprimeSupportSupMatrixToEData.fix B hB)
  have h1 : conePairing (ζ.Y X) (CoprimeSupportSupMatrixToEData.Y B) = 0 :=
    matrixEqZero_3 hXB (matrixCondition_4 w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (CoprimeSupportSupMatrixToEData.fix B hB)
  have hn1 := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w eInProof_4 hV)
  have hn2 := abs_le.mp (hζ.powEqFinrank X hX)
  have honeImpl : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := RpowAddOnePowRpowInvNatCastTheory.powBoundInProof_193 sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right honeImpl hT0Impl.le
  have he := RpowAddOnePowRpowInvNatCastTheory.mulLePow_92 sc hT
  have hr := RpowAddOnePowRpowInvNatCastTheory.powIdentity_944 sc hT
  have hm := RpowAddOnePowRpowInvNatCastTheory.powBoundInProof_1877 sc hT (c := 101) (by norm_num)
  rw [RpowAddOnePowRpowInvNatCastTheory.integrableOnEqIoi, RpowAddOnePowRpowInvNatCastTheory.integrableOnEqIoi, h0, h1]
  nlinarith

end ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory
