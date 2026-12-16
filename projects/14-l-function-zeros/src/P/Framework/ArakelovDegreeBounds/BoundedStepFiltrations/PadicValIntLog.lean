module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes)

theorem grpOverLeMul_2 {z : A.M.F} (hz : A.IsFiniteStepGenerated z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.scale (j * q) (A.realize ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.scale (R * q) ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.realize_eq_pl]
  have hC : ∀ S, P.realize S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, L2Filtration.stepEqBot], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]
      split_ifs <;> simp
    · have hs := L2Filtration.stepBoundInProof (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (monotoneInProof (R * q) (P.T.scale_mem_C _ _ (hC _)) (P.T.L_le_C Unit (P.realizeFiltration y).pt.2)).2
    (((monotoneInProof _ (hC _) (hC _)).2 (P.realize.monotone hle)).trans ((P.isLUB_realizeFiltration y hfin).1 ⟨_, rfl⟩))
  rw [← singleEqMul _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem grpOverLePadicValInt {z : A.M.F} (hz : A.IsFiniteStepGenerated z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.realize ℓ (piSubspace fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.pl ℓ).T.scale (R * padicValInt ℓ u) ((A.pl ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have hpowImpl : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [ArithmeticGaussianGeometry.grpOverEqUniv]
  rintro _ ⟨x, hx, rfl⟩
  refine IsCoprimePadicValIntTheory.arithmeticActionMembership (i := ()) fun j => IsCoprimePadicValIntTheory.mulMembership_7 (a := u ^ (j : ℕ)) ?_ _
  have hm := IsCoprimePadicValIntTheory.matrixMembership_9 (N := A.realize ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [arithmeticAction, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      submoduleSystemIffArithmeticAction.1 (infIff.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ hu), hpowImpl] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (grpOverLeMul_2 ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem grpOverLePadicValInt_2 (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) (e : ℕ) :
    (A.realize ℓ (E.sections e)).map (monomialRow p e) ≤ (A.pl ℓ).T.scale (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.sections e ≤
      rationalImage (symPowMatrix (E.existsIsUnitFactorial v) e) (piSubspace fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [rationalImage, IsCoprimePadicValIntTheory.castRingHomEq_2, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (monoIdentity _ ((A.realize ℓ).monotone hG)) ?_
  rw [ArithmeticGaussianGeometry.grpOverIdentity_3 ℓ (IsCoprimePadicValIntTheory.adjugateEqOne (E.one v) e), hIdentity, matrixIdentity_38]
  exact grpOverLePadicValInt ℓ (E.fin v) (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v) _ _ e

theorem padicValIntLeFromCols (d : ArakelovDegree A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.IsStepGenerated S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.scale ϑ n.pt.1) :
    ϑ * FiniteMassSubmoduleSystem.rank (rationalImage t S) - A.grpOverPrimes ℓ (rationalImage t S) n ≤ A.localImageDefect ℓ t S := by
  have hP := (A.isPure_and_localRank_eq_rank ℓ (rationalImage t S)).1
  have hX := A.map_realize_le ℓ t S
  have hn := hSTendstoMem ϑ n.pt.2
  have key := comapDistinctBound hP hn (φ := 0) (by rwa [ClosedSubmoduleSystem.nIdentity])
    (by rwa [neg_zero, sIdentity hP.1]) (ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable t S hS))
  rw [ClosedSubmoduleSystem.comapDistinct, (A.pl ℓ).T.rel_eq_zero_of_le hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, addIdentity_30 hP n.pt.2, (A.isPure_and_localRank_eq_rank ℓ _).2] at key
  delta ArithmeticGaussianGeometry.grpOverPrimes; rw [ArithmeticGaussianGeometry.localImageDefect]; linarith

theorem padicValIntBound_4 (d : ArakelovDegree A) (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).firstMoment) * padicValInt ℓ (E.u v p) * FiniteMassSubmoduleSystem.rank (rationalImage (monomialRow p e) (E.sections e)) -
      A.grpOverPrimes ℓ (rationalImage (monomialRow p e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localImageDefect ℓ (monomialRow p e) (E.sections e) := by
  refine padicValIntLeFromCols ℓ d (ArithmeticGaussianGeometry.finInProof E.toData E.fin e) ?_
  rw [(A.pl ℓ).negNegPreStepEq, ← singleEqMul _ _ ((A.pl ℓ).T.L_le_C Unit ((A.pl ℓ).realizeFiltration _).pt.2), L2Filtration.mulIdentity_2]
  convert grpOverLePadicValInt_2 ℓ E hp v e using 2
  push_cast
  ring

theorem padicValIntLog_2 (u : ℤ) (y z : A.M.F) :
    |A.logPadicValInt ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).distBound_13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at h1
  rw [ArithmeticGaussianGeometry.logPadicValInt, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
