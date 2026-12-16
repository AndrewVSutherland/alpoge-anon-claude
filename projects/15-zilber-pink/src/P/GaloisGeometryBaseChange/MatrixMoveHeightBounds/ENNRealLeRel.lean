module
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.MultisetNatDegreeLinearLe
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

theorem eNNRealLeRel_9 {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.IsPure X) (hY : T.IsPure Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ SubmoduleSystem.Sub.comap t ⊥ ≤ Y ⊔ T.scale q X) :
    ENNReal.ofReal (q * (T.localRank X - T.localRank Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [MeasuredSubmoduleSystem.relIdentity_32 T.toMeasuredSubmoduleSystem t hYX]
  refine le_trans ?_ (MeasuredSubmoduleSystem.relBound T.toMeasuredSubmoduleSystem X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.localRank X) ≤ T.rel X (Y ⊔ T.scale q X) + ENNReal.ofReal (q * T.localRank Y) := by
    rw [← PadicValIntPureTheory.relEqENNReal_5 hX hYX hq, ← T.toMeasuredSubmoduleSystem.rel_inf Y (T.scale q (T.o.pow ι)), hY.2.2 q hq, hY.relEqENNReal hq]
  have hrk : 0 ≤ q * T.localRank Y := mul_nonneg hq (by unfold ClosedSubmoduleSystem.localRank; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel

theorem matrixIdentity_1346 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    linearMulMatrix p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • linearMulMatrix (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • linearMulMatrix (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [linearMulMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem eNNRealLeRel_2 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.subalgebraMvPolynomial (atTopElim p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (FiniteMassSubmoduleSystem.rank (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) -
        FiniteMassSubmoduleSystem.rank (subInProof_77 E.toData (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))).map (monomialRow p (d + 1)))
        ((A.realize ℓ (subInProof_77 E.toData (d + 1) m (d + 1))).map (monomialRow p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have hoff' : E.toData.subalgebraMvPolynomial (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [BinaryForms.Data.natDegreeNeEval, atTopElim] at h ⊢
      linear_combination -h
  have hBc : (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)).comap (linearMulMatrix (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      subInProof_77 E.toData (d + 1) (v ::ₘ m) d :=
    comapSubmoduleIdentity_25 E.toData (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) hoff' hcard
  have hkerImpl : ArithmeticGaussianGeometry.restrictedKernel (monomialRow p (d + 1)) (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) =
      ArithmeticGaussianGeometry.rationalImage (linearMulMatrix p.2 (-p.1) d) (subInProof_77 E.toData (d + 1) (v ::ₘ m) d) := by
    simp only [ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.rationalImage]
    rw [IsCoprimePadicValIntTheory.castRingHomEq, submoduleSystemSub_2 hoff.1 d, IsCoprimePadicValIntTheory.castRingHomEq_4, Int.cast_neg, ← hBc,
      SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := IsCoprimePadicValIntTheory.mulEqOne_21 hp.symm.neg_right d
  have hbkImpl : A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) ⊓ SubmoduleSystem.Sub.comap (monomialRow p (d + 1)) ⊥ =
      (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).map (linearMulMatrix p.2 (-p.1) d) := by
    rw [← ArithmeticGaussianGeometry.submoduleSystemIdentity_4, hkerImpl, ArithmeticGaussianGeometry.grpOverIdentity_3 ℓ hs]
  have hMatrixIdentity_228 : linearMulMatrix p.2 (-p.1) d = (p.2 * E.existsIsUnitFactorial v 1 1 + p.1 * E.existsIsUnitFactorial v 1 0) • linearMulMatrix (E.existsIsUnitFactorial v 0 0) (E.existsIsUnitFactorial v 0 1) d +
      (-E.u v p) • linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d := matrixIdentity_1346 (E.one v) p d
  have hBLtP := (A.isPure_and_localRank_eq_rank ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).1
  have hX := A.isPure_and_localRank_eq_rank ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.isPure_and_localRank_eq_rank ℓ (subInProof_77 E.toData (d + 1) m (d + 1))
  have h1 : (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).map (linearMulMatrix (E.existsIsUnitFactorial v 0 0) (E.existsIsUnitFactorial v 0 1) d) ≤
      A.realize ℓ (subInProof_77 E.toData (d + 1) m (d + 1)) := by
    refine (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone ?_)
    have mulIdentity_22 : ((E.existsIsUnitFactorial v 0 0 : ℤ) : ℚ) = E.toData.g v 0 0 := by rw [E.cast v]; rfl
    have hPermIdentity : ((E.existsIsUnitFactorial v 0 1 : ℤ) : ℚ) = E.toData.g v 0 1 := by rw [E.cast v]; rfl
    rw [IsCoprimePadicValIntTheory.castRingHomEq_4, comapSubmoduleIdentity_46 E.toData (d + 1) v m d, mulIdentity_22, hPermIdentity]
    exact SubmoduleSystem.Sub.comapSubmoduleLeB _ _
  have h2 : (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).map (linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d) ≤
      A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone ?_)
    rw [IsCoprimePadicValIntTheory.castRingHomEq_4]
    exact matrixLeAdd E.toData hcard _ _
  have submoduleMatrix_8 : (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).map (linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.map_mem_C _ _ hBLtP.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (IsCoprimePadicValIntTheory.valueNeZero_23 E hoff v)
  have hvalImpl : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d) ≤
      (A.pl ℓ).T.scale (padicValInt ℓ (E.u v p)) (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) := by
    have hsmImpl : (-E.u v p) • linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * linearMulMatrix (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hsmImpl, ← SubmoduleSystem.Sub.hIdentity, A.map_smul_eq_scale_padicValInt ℓ _ submoduleMatrix_8 _ hu0, hvalImpl]
    exact (ClosedSubmoduleSystem.monotoneInProof _ submoduleMatrix_8 hX.1.1).2 h2
  have hK : A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) ⊓ SubmoduleSystem.Sub.comap (monomialRow p (d + 1)) ⊥ ≤
      A.realize ℓ (subInProof_77 E.toData (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.scale (padicValInt ℓ (E.u v p)) (A.realize ℓ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [hbkImpl, hMatrixIdentity_228]
    exact (PadicValIntPureTheory.addBound_21 _ _ _).trans (sup_le_sup ((SubmoduleSystem.Sub.matrixLeS _ _ _).trans h1) h2')
  have hmainImpl := eNNRealLeRel_9 hX.1 hY.1
    ((A.realize ℓ).monotone (submoduleSystemSubLe_2 E.toData (by omega) v)) (monomialRow p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at hmainImpl

end ZeroFreeHalfPlane
