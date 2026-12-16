import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.Pair.NormExpIMulOfRealSubOneLeMonoFunTheory

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k F']

theorem valueEqZero_2 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) : P.val (0 : F) = 0 := by
  have h := P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (0 : k)
  rwa [map_zero] at h

theorem valueEqZero_684 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (h : P.oneLeFinrank 1 a) :
    P.val a = 0 :=
  P.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (by simpa using h)

theorem valueNeZero_324 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0)
    (h : P.valuationIdentity a = 0) : P.val a ≠ 0 := by
  intro hvImpl
  have h1 := P.algebraMapInProof_8 hL.ratFunc_2 (Or.inr h.ge : P.oneLeFinrank 0 a)
  rw [hvImpl, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem algebraMapInProof_63 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : P.oneLeFinrank 0 a)
    (h : P.val a = 0) : P.oneLeFinrank 1 a := by
  simpa [h] using P.algebraMapInProof_8 hL.ratFunc_2 ha

theorem algebraMapIdentity_12 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : P.oneLeFinrank 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2
    (P.algebraMapInProof_4 hL.ratFunc c) ha, P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2]

theorem powIdentity_393 (hL : CardInjectiveSupportMonomialPrimes) (U : Submodule k (F × F')) (x : PlaceImpl k F) (y : PlaceImpl k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.oneLeFinrank 0 u.1 ∧ y.oneLeFinrank 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.oneLeFinrank 0 q.1 ∧ y.oneLeFinrank 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hC := hL.ratFunc
  have hV := hL.ratFunc_2
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.algebraMapInProof_4 hC c, y.algebraMapInProof_4 hC c, ?_⟩
    rw [x.algebraMapEqC hM hA hC hV, y.algebraMapEqC hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨hq1Impl, hq2Impl, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.algebraMapInProof_3 hM hq1Impl hu1, by simpa using y.algebraMapInProof_3 hM hq2Impl hu2, ?_⟩
      rw [y.algebraMapInProof_2 hM hA hC hV hq2Impl hu2, x.algebraMapInProof_2 hM hA hC hV hq1Impl hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨hq1Impl, hq2Impl, hq3⟩ := hq
      obtain ⟨hr1, hr2Impl, hr3Impl⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ hq1Impl hr1, hA k F' y 0 _ _ hq2Impl hr2Impl, ?_⟩
      rw [y.addNePadicValRat hM hA hC hV hq2Impl hr2Impl, x.addNePadicValRat hM hA hC hV hq1Impl hr1, mul_add, mul_add, hq3, hr3Impl]

end Arithmetic.FunctionFieldCurves.Pair.NormExpIMulOfRealSubOneLeMonoFunTheory
