module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow3
public import P.SmallPlaneModels.AdmissibleFamilies.CoeffConditionLeNatDegree
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.BranchClasses.ClassesLcInv
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity
public import P.SmallPlaneModels.ChartEquations.SizeLePow
import all P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G)
  {i b : ℕ}
include hG

theorem SubgroupZModOnePointZModPairAddData.SizePolyCentreClassesData.sizeMaxLePow_6 {κ : Type} {L : SubgroupZModOnePointZModPairAddData κ F} (hL : L.SizePolyCentreClassesData (sizeMax F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hsh : L.UnitNumData n m) {x y : K} (hxy : TranscendentalTranscendentalMonic x y L.G)
    {η : Frame F K} (hη : η.T = L.coordImpl x) {u : K} (hu : SizeMaxSizeCondition F J x y (G^[i] b) u)
    (hreg : η.RelIndexCondition u) : (sizeMax F J).starRingEndEqPadicAlgCl.size (η.aevalIdentityTrace u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := hu
  have hAddSubgroupDistinct : n ≤ G^[i] b := by
    rw [← hsh.numInProof_2.natDegreeEqDegree]
    exact (sizeMax F J).starRingEndEqPadicAlgCl.minpolyBound hG hL.kerEqIdeal
  have hPowEqBy_194 : m ≤ G^[i] b := by
    rw [← hsh.numInProof_3.natDegreeEqDegree]
    exact (sizeMax F J).minpolyBound hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (sizeMax F J).valueNeZero_78 hG hn hm hsh.numInProof_2 hsh.numInProof_3 hsh.unit
    hAddSubgroupDistinct hPowEqBy_194 hL.kerEqIdeal hQ hL.poly hL.centre hL.radius hL.elimBranch
  have hxy' : TranscendentalTranscendentalMonic x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have hAevalAevalDistinct : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using hAevalGtElim
  have hDne : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' hAevalAevalDistinct
  have hAevalAevalIdentity : aevalAeval x y (U * Q) = aeval (L.coordImpl x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← hAevalAevalIdentity, map_mul, map_mul, ← hPQ]
    ring
  have htrImpl := Frame.aevalEqMul_2 hreg D
  rw [hmul, aevalAevalEqAdd hsh hn hm hxy _ hη] at htrImpl
  have hPU : (sizeMax F J).finsuppEqAdd.size (P * U) ≤ G^[i + 51] b :=
    (sizeMax F J).finsuppEqAdd.mulLeMax hG (hG.up hP (by omega)) hU
  have hT : (sizeMax F J).starRingEndEqPadicAlgCl.size (rangeCoeff_5 n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (sizeMax F J).sizeLePow_23 hG (hG.up hAddSubgroupDistinct (by omega)) (hG.up hPowEqBy_194 (by omega))
      (hG.up hL.kerEqIdeal (by omega)) (hG.up hL.poly (by omega)) hPU
  have hlinImpl : (sizeMax F J).starRingEndEqPadicAlgCl.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.add_memInProof hG
      ((sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG (hG.up ((sizeMax F J).sizeLePow_2 hG hL.radius) (by omega))
        ((sizeMax F J).sizeLePow_4 hG))
      (hG.up ((sizeMax F J).sizeLePow_2 hG hL.centre) (by omega))
  have hcomp : (sizeMax F J).starRingEndEqPadicAlgCl.size ((rangeCoeff_5 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (sizeMax F J).sizeLePow_5 hG hT (hG.up hlinImpl (by omega))
  exact hG.up (sizeMaxLePow_2 hG hDne (by rw [mul_comm]; exact htrImpl.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end Arithmetic.CurveReduction
