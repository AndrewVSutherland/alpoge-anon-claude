import P.AbcPolynomialMethod.CurveEquationsModP.HouseBound
import P.AbcPolynomialMethod.CurveEquationsModP.DvdMulOfDvdRightDerivative
import P.AbcPolynomialMethod.CurveEquationsModP.DerivativeDivisibility

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

section
variable {K : Type} [Field K]

private theorem evalIdentity_431 {G : K[X][X]} {t0 s0 : K} (h0 : evalInProof_6 G t0 s0 = 0)
    (u : K[X][X]) : evalInProof_6 (u %ₘ G) t0 s0 = evalInProof_6 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [evalInProof_6, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem ExplicitBoundsCondition_2.divModByMonicUnique {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs cardLeIntermediateField R R' : K[X][X]} (h : ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R') :
    ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem uEqCoeff (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem natDegreeInProof_32 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    ArithmeticDeductionCondition a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have hiN : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have hdegImpl : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left hiN (Int.natCast_nonneg a)]

private theorem mulEqAlgebraMap_2 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem hNeMul {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ HsImpl : K[X][X], G ∣ C h - H * HsImpl := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := mulEqAlgebraMap_2 (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨HsImpl, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨HsImpl, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem ArithmeticDeductionCondition.derivativeSumMonomial {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : ArithmeticDeductionCondition a n u) (hG : ArithmeticDeductionCondition a (a * N) G) :
    ArithmeticDeductionCondition a (n + a * N - a - 1) (derivativeSumMonomial G u) :=
  ArithmeticDeductionCondition.intermediateFieldGt ((hG.sizeLePow_3.mul hu.sumMonomial_3).mono (by linarith))
    ((hG.sumMonomial_3.mul hu.sizeLePow_3).mono (by linarith))

private theorem natDegreeInProof_23 {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : ArithmeticDeductionCondition a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (hZImpl : ArithmeticDeductionCondition a n Z) : ArithmeticDeductionCondition a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (ArithmeticDeductionCondition.submoduleInProof_227 hG hN hwG hZImpl).1
  rw [← e] at hw
  exact (ArithmeticDeductionCondition.submoduleIff_21 hh).mp (hw.mono (by linarith))

end

theorem evalNeZero_37 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : OneLeTwoLeMonicAdjoinRootData p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (hG0Impl : evalInProof_6 G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs cardLeIntermediateField R R' : K[X][X], ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R' ∧
      ExplicitBoundsCurvesCondition p a N (explicitBoundsCurves_8 p N : ℤ) R R' ∧
      evalInProof_6 R t0 s0 + evalInProof_6 R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, cardLeIntermediateField, R, R', hrep, ⟨hLogLeR, hLen_2⟩, hR'⟩ := houseBound_9 hA hp
  have ha1Impl : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((explicitBoundsCurves_8 p N + 2 * a * N : ℕ) : ℤ) =
      explicitBoundsCurves_8 p N + 2 * a * N := by push_cast; ring
  rw [hk] at hLogLeR hLen_2
  have powEqMul_21 : ArithmeticDeductionCondition a ((p - 1 : ℕ) : ℤ) (explicitBoundsCurves_10 p : K[X][X]) := by
    have := ArithmeticDeductionCondition.sizeLePow_6 (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have hSubmoduleIdentity_38 := (hLogLeR.derivativeSumMonomial hA.adjoinRoot_6).intermediateFieldGt
    (((hA.adjoinRoot_6.sizeLePow_3.mul powEqMul_21).mul hLen_2).mono (by linarith))
  have hSubmoduleIdentity_35 := hLen_2.derivativeSumMonomial hA.adjoinRoot_6
  have hAdjoinRoot := hrep.derivativeSumMonomial hA
  obtain ⟨h, hh, HsImpl, hHs⟩ := hNeMul hA.monic hA.irreducible
    (derivativeDivisibility hA hp hR')
  have hG1Impl : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have hdegImpl (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic hG1Impl
  obtain ⟨m1, realInProof_37, hA1, algebraMapInProof_148⟩ :=
    uEqCoeff h ((C (Δ ^ p) * HsImpl * R') %ₘ G)
  obtain ⟨prodEqMul, impCastHomEq, hA2, algebraMapInProof_151⟩ :=
    uEqCoeff h ((-(C (Δ ^ p) * HsImpl * derivativeSumMonomial G R')) %ₘ G)
  have hAdjoinRoot_3 := natDegreeInProof_32 (a := a) hh (hdegImpl _) algebraMapInProof_148
  have hAdjoinRoot_4 := natDegreeInProof_32 (a := a) hh (hdegImpl _) algebraMapInProof_151
  have d1 : G ∣ C h * m1 + realInProof_37 - C (Δ ^ p) * HsImpl * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * prodEqMul + impCastHomEq + C (Δ ^ p) * HsImpl * derivativeSumMonomial G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * HsImpl * derivativeSumMonomial G R')) G
  have tendstoGtAtTop := ((explicitBoundsCurves_14.add (hAdjoinRoot.pivotInProof (-m1))).add (hrep.pivotInProof (-prodEqMul))).divModByMonicUnique
  set derivationAddSubmonoid_2 := derivativeSumMonomial G R - derivative G * explicitBoundsCurves_10 p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * derivationAddSubmonoid_2 + -prodEqMul * R) - (realInProof_37 * derivationAddSubmonoid_2 + impCastHomEq * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 derivationAddSubmonoid_2)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have submoduleZModIdentity_7 : G ∣ C h * (0 + -m1 * derivativeSumMonomial G R' + -prodEqMul * R') -
      (realInProof_37 * derivativeSumMonomial G R' + impCastHomEq * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (derivativeSumMonomial G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have hMonicIdentity_4 := natDegreeInProof_23 hA.monic hA.natDegree_eq hA.adjoinRoot_6 hh dX
    ((hAdjoinRoot_3.mul hSubmoduleIdentity_38).add ((hAdjoinRoot_4.mul hLogLeR).mono (by linarith)))
  have hMonicIdentity_6 := natDegreeInProof_23 hA.monic hA.natDegree_eq hA.adjoinRoot_6 hh submoduleZModIdentity_7
    ((hAdjoinRoot_3.mul hSubmoduleIdentity_35).add ((hAdjoinRoot_4.mul hLen_2).mono (by linarith)))
  by_cases hvImpl : evalInProof_6 R t0 s0 + evalInProof_6 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, cardLeIntermediateField, R, R', hrep, ⟨hLogLeR.mono (by linarith), hLen_2.mono (by linarith)⟩, hvImpl⟩
  by_cases hRangeNotMem : evalInProof_6 derivationAddSubmonoid_2 t0 s0 + evalInProof_6 (derivativeSumMonomial G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, hAdjoinRoot, ⟨hSubmoduleIdentity_38.mono (by linarith), hSubmoduleIdentity_35.mono (by linarith)⟩, hRangeNotMem⟩
  refine ⟨_, _, _, _, _, tendstoGtAtTop, ⟨hMonicIdentity_4.mono (by linarith), hMonicIdentity_6.mono (by linarith)⟩, ?_⟩
  rw [evalIdentity_431 hG0Impl, evalIdentity_431 hG0Impl]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [evalInProof_6, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz hvImpl hRangeNotMem
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hRangeNotMem + ((prodEqMul.eval (C s0)).eval t0) * hvImpl

end ExplicitBounds.CurvesImpl
