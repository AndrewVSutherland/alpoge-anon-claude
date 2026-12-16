module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open RadialMetricAction ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {P : Nat.Primes} {E' E'' : Data (A.res P).M k}

theorem eIdentity_11 (h : E.ResCondition P E') (h' : E.ResCondition P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem eqTopIffAnti {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {r : ℕ} (h : IsIntegerStepWithin z r) :
    z.LowStepFtopData r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem dataEq (h : E.ResCondition P E') : E'.sumR = E.sumR := by simp only [BinaryForms.Data.sumR, h.2.2]

theorem extIffInt (h : E.ResCondition P E') {p : ℤ × ℤ} (hp : E'.subalgebraMvPolynomial (p.1, p.2)) : E.subalgebraMvPolynomial (atTopElim p) := by
  obtain ⟨hp0, hplImpl⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v hvImpl => hplImpl v ?_⟩
  · simp only [atTopElim, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [BinaryForms.Data.natDegreeNeEval, atTopElim, E.cast v, intMatrixCast, Matrix.map_apply] at hvImpl
    have hu : E.existsIsUnitFactorial v 0 0 * p.1 + E.existsIsUnitFactorial v 0 1 * p.2 = 0 := by exact_mod_cast hvImpl
    simp only [BinaryForms.Data.natDegreeNeEval, h.1 v, intMatrixCast, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → AlgebraicClosureZMod P) hu

def polynomialMvPolynomial_2 (E' : Data (A.res P).M k) (e : ℕ) : ℝ := FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)

theorem valueNonneg_28 (h : E.ResCondition P E') (e : ℕ) : 0 ≤ polynomialMvPolynomial_2 E E' e :=
  sub_nonneg.2 (by simpa [A.rank_red] using FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (resBound E h e))

open Classical in
def evalInProof_2 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.ResCondition P E' then ∑ j ∈ Finset.range (2 * E.sumR), polynomialMvPolynomial_2 E h.choose (j + 1) else 0

theorem evalEqRange_7 (h : E.ResCondition P E') : evalInProof_2 E P = ∑ j ∈ Finset.range (2 * E.sumR), polynomialMvPolynomial_2 E E' (j + 1) := by
  have hex : ∃ E'', E.ResCondition P E'' := ⟨E', h⟩
  rw [evalInProof_2, dite_eq_left hex, eIdentity_11 E hex.choose_spec h]

theorem evalNonnegInProof (P : Nat.Primes) : 0 ≤ evalInProof_2 E P := by
  unfold evalInProof_2
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => valueNonneg_28 E h.choose_spec (j + 1), le_rfl]

theorem evalLeRange (d : ArakelovDegree A) (P : Nat.Primes) :
    evalInProof_2 E P ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localImageDefect P (generalTypeAdjoin E (j + 1)) (numMemSpan E (j + 1)) := by
  unfold evalInProof_2
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => subBound_10 E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem powEqEval (h : E.ResCondition P E') {p : ℚ × ℚ} {p' : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (E'.saturatedFiltration.fiber p') ^ 2 = radius (E.saturatedFiltration.fiber p) ^ 2 + 2 * evalInProof_2 E P := by
  have hE := E.rangeEqSum hp
  have hEImpl := E'.rangeEqSum hp'
  simp only [dataEq E h, h.2.1, ArithmeticGaussianGeometry.resIdentity_2, (A.res P).mass] at hEImpl
  rw [A.mass] at hE
  simp only [evalEqRange_7 E h, polynomialMvPolynomial_2, Finset.sum_sub_distrib]
  linarith

theorem relBound_16 (h : E.ResCondition P E') (p : ℤ × ℤ) (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.sections e).map (monomialRow (atTopElim p) e))) ≤ polynomialMvPolynomial_2 E E' e := by
  have hq : intMatrixCast ℚ (monomialRow p e) = monomialRow (atTopElim p) e := matrixIdentity_69 (Int.castRingHom ℚ) p e
  have hK : intMatrixCast (AlgebraicClosureZMod P) (monomialRow p e) = monomialRow ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) e :=
    matrixIdentity_69 (Int.castRingHom (AlgebraicClosureZMod P)) p e
  rw [← hq, ← hK]
  refine (RealValuedLattice.relBound _ (A.map_red_le_and_rel_le P _ _).1).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4]
  refine (ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)).trans_eq ?_
  rw [FiniteMassSubmoduleSystem.relEqSub (resBound E h e), A.rank_red]
  rfl

theorem stepEqAdd {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (D : Data M k) {p : K × K} (hp : D.subalgebraMvPolynomial p) (j : ℕ) :
    (D.ringHomBound p).step (D.sumR - j) = (D.sections (j + 1)).map (monomialRow p (j + 1)) := by
  have hc : ⌈((D.sumR : ℝ) - j)⌉ = (D.sumR : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.sumR : ℤ) - j)
  rw [BinaryForms.Data.stepEqComapDistinct D hp, show D.sectionCoeffCountAt (D.sumR - j) = j + 1 by simp only [BinaryForms.Data.sectionCoeffCountAt, hc]; omega]

theorem distIdentity_31 (h : E.ResCondition P E') {p : ℤ × ℤ} (hp' : E'.subalgebraMvPolynomial (p.1, p.2)) :
    dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (E'.ringHomBound (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * evalInProof_2 E P := by
  have hoff := extIffInt E h hp'
  have hCardLeR := dataEq E h
  have hxl : IsIntegerStepWithin (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) E.sumR :=
    hCardLeR ▸ E'.stepIdentityUnusedVariablesEq hp' ▸ E'.onePointInfty hp'.1
  have uniformPoints_2 : IsIntegerStepWithin (A.reduceFiltration P (E.ringHomBound (atTopElim p))) E.sumR :=
    E.stepIdentityUnusedVariablesEq hoff ▸ ArithmeticGaussianGeometry.supportMonomialRes P (E.onePointInfty hoff.1)
  have spanUniv_33 : L2Filtration.firstMoment (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) =
      L2Filtration.firstMoment (A.reduceFiltration P (E.ringHomBound (atTopElim p))) := by
    rw [ArithmeticGaussianGeometry.resIdentity_2, ← E.stepIdentityUnusedVariablesEq hoff, E.sumIdentity_3 hoff.1, ← E'.stepIdentityUnusedVariablesEq hp',
      E'.sumIdentity_3 hp'.1]
    simp only [h.2.1, ArithmeticGaussianGeometry.resIdentity_2]
  have hxw := eqTopIffAnti hxl
  have hyw := eqTopIffAnti uniformPoints_2
  set x := E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))
  set y := A.reduceFiltration P (E.ringHomBound (atTopElim p)) with hy
  have hsum : ∫ a, RealValuedLattice.rel (x.step a) (y.step a) ≤ evalInProof_2 E P := by
    have realInProof_63 := integralEqIoc (f := fun a => RealValuedLattice.rel (x.step a) (y.step a)) one_pos
      (r := E.sumR) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, uniformPoints_2.1 a])
      (fun a ha => RealValuedLattice.relEqZero ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => RealValuedLattice.relEqZero ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at realInProof_63
    rw [realInProof_63.trans (iocEqRange E.sumR fun a => RealValuedLattice.rel (x.step a) (y.step a)), evalEqRange_7 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hCardLeR, stepEqAdd E' hp' j, hy, ArithmeticGaussianGeometry.resEqRed, hCardLeR, stepEqAdd E.toData hoff j]
    exact relBound_16 E h p (j + 1)
  have hd := (L2Filtration.distLeMeasure hxw hyw).1
  rw [L2Filtration.measureEqRel spanUniv_33] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.sumR : (0 : ℝ) ≤ E.sumR)]

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
