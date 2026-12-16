import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesIsCoprimeCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.DivFin
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesPadicValIntCondition
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms ArithmeticProofFramework.IsCoprimePadicValIntTheory

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalIdentityCastNeZeroCondition.xEqY_6 EvalIdentityCastNeZeroCondition.subEqZero_3 (A.B.hGrpOverIdentity ℓ ⊥).1 bot_le
    (by rw [(A.B.hGrpOverIdentity ℓ ⊥).2, EvalIdentityCastNeZeroCondition.subEqZero_10, FiniteMassSubmoduleSystem.rank_bot])).symm

theorem grpOverIdentity_8 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) = (A.B.grpOver ℓ S).map t := by
  refine le_antisymm ?_ (PrimesSupportMonomialCondition.toLinearMapIdentity A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      intMatrixCast A.F (a * b) = intMatrixCast A.F a * intMatrixCast A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    rw [← mul,
      ← show intMatrixCast A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [comapSubmoduleIdentity_13 h', comapSubmoduleIdentity_13 h, A.B.grpOverIdentity, e, ← top_inf_eq (SubmoduleSystem.Sub.comap _ ⊥), A.B.grpOverIdentity,
      subEqBot]
  exact inf_le_inf_right _ inf_le_right

theorem grpOverLeMul_2 {z : A.M.F} (hz : A.RangeStepCondition z) (q : ℕ) (R j : ℝ) :
    (A.natDegreeNeEval_2 ℓ).T.scale (j * q) (A.B.grpOver ℓ (z.step (R - j))) ≤
      (A.natDegreeNeEval_2 ℓ).T.scale (R * q) ((A.natDegreeNeEval_2 ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2Filtration.stepEqBot]
    · rw [L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.grpOver ℓ S ∈ (A.natDegreeNeEval_2 ℓ).T.C Unit := fun S => (A.B.hGrpOverIdentity ℓ S).1.1
  have lub := ((A.natDegreeNeEval_2 ℓ).isLUB_realizeFiltration _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, singleEqMul _ _ (mem _),
    monotoneInProof _ ((A.natDegreeNeEval_2 ℓ).T.scale_mem_C _ _ (mem _)) ((A.natDegreeNeEval_2 ℓ).T.L_le_C _ ((A.natDegreeNeEval_2 ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneInProof _ (mem _) (mem _)).2 ((A.B.grpOver ℓ).mono step)) ?_
  rwa [A.B.hGrpOverIdentity_2]

theorem grpOverLePadicValInt {z : A.M.F} (hz : A.RangeStepCondition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.grpOver ℓ (piSubspace fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.natDegreeNeEval_2 ℓ).T.scale (R * padicValInt ℓ u) ((A.natDegreeNeEval_2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arithmeticActionMembership (i := ()) fun j => mulMembership_7 (a := u ^ (j : ℕ)) (grpOverLeMul_2 A ℓ hz _ R j ?_) _
  rw [PrimesSupportMonomialCondition.grpOverEqUniv] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.grpOver ℓ (z.step (R - j))).1 :=
    comapSubmoduleIff_4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.normLeN ℓ _ (A.B.hGrpOverIdentity ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrixMembership_9 coord _

variable {A} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : ℤ × ℤ}

theorem valueNeZero_141 (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    toAffinePoint_18 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((toAffinePoint_18 E v p : ℤ) : A.F) = E.natDegreeNeEval v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [toAffinePoint_18, BinaryForms.Data.natDegreeNeEval, E.cast, intMatrixCast]
    rw [← cast, h, Int.cast_zero])

theorem grpOverLePadicValInt_2 (hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.grpOver ℓ (E.sections e)).map (monomialRow p e) ≤ (A.natDegreeNeEval_2 ℓ).T.scale (E.R v * padicValInt ℓ (toAffinePoint_18 E v p))
      ((A.natDegreeNeEval_2 ℓ).realizeFiltration ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.sections e ≤
      (piSubspace fun j : Fin e => (E.z v).step (E.R v - j)).map (intMatrixCast A.F (symPowMatrix (E.existsIsUnitFactorial v) e)) := by
    rw [show intMatrixCast A.F (symPowMatrix (E.existsIsUnitFactorial v) e) = symPowMatrix (intMatrixCast A.F (E.existsIsUnitFactorial v)) e from
      matrixIdentity_35 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (monoIdentity _ ((A.B.grpOver ℓ).mono le)).trans ?_
  rw [grpOverIdentity_8 A ℓ (adjugateEqOne (E.one v) e), hIdentity, matrixIdentity_38]
  exact grpOverLePadicValInt A ℓ (E.fin v) (valueNeZero_141 E hp v) _ _ e

variable (A)

theorem padicValIntLeFromCols {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toGaussianGeometry.IsStepGenerated S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.grpOver ℓ S).map t ≤ (A.natDegreeNeEval_2 ℓ).T.scale ϑ n.pt.1) :
    ϑ * FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t)) - A.B.grpOverPrimes ℓ (S.map (intMatrixCast A.F t)) n ≤
        (A.B.relGrpOver ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.hGrpOverIdentity ℓ (S.map (intMatrixCast A.F t))
  have low := comapDistinctBound (φ := 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SubmoduleSystem.Sub.nIdentity _).symm)
    (by rw [neg_zero, sIdentity pure.1]; exact PrimesSupportMonomialCondition.toLinearMapIdentity A ℓ t S)
    (PrimesSupportMonomialCondition.matrixDistinct A ℓ (A.dg.summable t S hS))
  have shift := addIdentity_30 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, comapDistinct, (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le (PrimesSupportMonomialCondition.toLinearMapIdentity A ℓ t S), ENNReal.toReal_zero] at low
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, NumberFieldPrimesPlaceDegData.relGrpOver]
  linarith

end PrimesPadicValIntCondition

open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl PrimesPadicValIntCondition in
theorem finTransEq : PrimesPadicValIntCondition := by
  intro A k E ℓ p v e hp
  refine padicValIntLeFromCols A ℓ (PrimesSupportMonomialCondition.finInProof E e) ((grpOverLePadicValInt_2 ℓ E hp v e).trans_eq ?_)
  rw [GeometryPlace.negNegPreStepEq, ← singleEqMul _ _ ((A.natDegreeNeEval_2 ℓ).T.L_le_C _ ((A.natDegreeNeEval_2 ℓ).realizeFiltration _).pt.2), L2Filtration.mulIdentity_2,
      NNReal.coe_natCast]
  congr 1
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
