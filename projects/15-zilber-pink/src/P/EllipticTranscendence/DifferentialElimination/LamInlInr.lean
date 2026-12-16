import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.MaxSynthPendingDepth
import P.EllipticTranscendence.DifferentialElimination.SupportLeCard
import P.EllipticTranscendence.DifferentialElimination.ToSubmonoidVarsRename
import P.EllipticTranscendence.DifferentialElimination.SupportBound
import P.EllipticTranscendence.DifferentialElimination.Submodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

theorem matrixZModLePow (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((matrixZMod_7 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      OutEqCondition z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have hd2Impl : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have lamInProof_83 : 1 ≤ d := by omega
  have hk : matrixZMod_7 d ≤ d ^ 14 := by
    unfold matrixZMod_7 matrixZMod
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have hCardIdentity_21 : matrixZMod_7 d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold matrixZMod_7 matrixZMod
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have pointsInProof_14 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have h10Impl : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have hLe_74 : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have hNu : matrixZMod_18 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold matrixZMod_18
    have h1 : (matrixZMod_7 d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left hCardIdentity_21 z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : matrixZMod_7 d + 1 ≤ d ^ 14 := by
      unfold matrixZMod_7 matrixZMod
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLe_74 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have h6Impl : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right lamInProof_83 (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : OutEqCondition z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold OutEqCondition
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * matrixZMod_7 d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right lamInProof_83 (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul hNu (Nat.add_le_add h1 hNu)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := powBoundInProof_629 hd2Impl 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (powBoundInProof_629 (hLe_74.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have hc2Impl : matrixZMod_7 d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := powBoundInProof_629 hd2Impl 14
    have : matrixZMod_7 d + 1 ≤ 2 ^ (d * 14) := by
      have depInProof_131 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : matrixZMod_7 d < d ^ 14 := by
        unfold matrixZMod_7 matrixZMod
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact xLePow_35 this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((matrixZMod_7 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        OutEqCondition z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul hc2Impl (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right lamInProof_83 (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right lamInProof_83 (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right lamInProof_83 (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem matrixZModLePow_4 (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + matrixZMod_7 d ≤ d ^ 43 := by
  have hk : matrixZMod_7 d ≤ d ^ 14 := by
    unfold matrixZMod_7 matrixZMod
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem aevalEqLam {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] (lam : Fin 10 → MvPolynomialCarrier_2) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    aeval η (bind₁ lam mvPolynomialInProof_180) = aevalLamLam lam η := by
  rw [aeval_bind₁]
  simp [mvPolynomialInProof_180, mvPolynomialInProof_173, mvPolynomialInProof_74, aevalLamLam, aevalLam_2, aevalLam]

theorem valueNonneg_390 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] (v : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (a b : FractionRingMvPolynomialCarrier)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨cardFactorial, hkbImpl⟩ := IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.evalIdentity_13 v hb
  have hNeInProof : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.evalIdentity_13 v hNeInProof
  have ha : v a = ((m + cardFactorial : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, hkbImpl]; rfl
  rw [hm] at h
  rw [hkbImpl, ha] at hab
  have h1 : cardFactorial ≤ m + cardFactorial := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem irreducibleEqZero_3 {M FractionRingMvPolynomialCarrier : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field FractionRingMvPolynomialCarrier] (E : M →+* FractionRingMvPolynomialCarrier) (x : M) (hx : x ≠ 0) (hEx : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx hEx
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, hMulEqJ⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, hMulEqJ⟩

theorem powIdentity_1026 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] (a u v : FractionRingMvPolynomialCarrier) (hvImpl : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

namespace IsogenyEstimates.X

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

theorem lamInlInr_2 : IsogenyEstimates.X.logLeSubmodule := by
  intro F _ _ y q z δ ξ lam mu m hδ hS FractionRingMvPolynomialCarrier _ _ η hG w hw inlInr_2 hi'0InProof lamInlInr_5 c hc ht hvImpl hvalImpl
  classical
  obtain ⟨hz, hLP, -, hTypeInProof_8, -⟩ := hS
  obtain ⟨-, hAI, -, hLogEqBy_22, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ l1InProof_2 (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, hunImpl, hValuationPolynomial, submoduleZMod_125⟩ := bindBound_2 δ c hδ hc lam hl
  obtain ⟨b, complexInProof_10, hb, A, -, hrel⟩ := IsogenyEstimates.E.relHcardLamHdesc z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (mvPolynomialInProof_180 ^ relInProof δ)) (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) hTypeInProof_8 hud hValuationPolynomial hunImpl submoduleZMod_125
  have hMatrixZModAeval : ∑ i : Fin (matrixZMod_7 δ + 1), aeval η (b i) * (aevalLamLam lam η ^ relInProof δ) ^ (matrixZMod_7 δ - i.val) *
      (aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, aevalEqLam] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hLogEqBy_22 j (Finset.mem_filter.1 hj).2, mul_zero]
  have hbSImpl : ∀ i, ∃ b' : MvPolynomial (submoduleInProof_32 z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using hbSImpl
  set mvPolynomialEqDet := aevalLamLam lam η ^ relInProof δ with hIdealGtElim
  set morGt := aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)) with hvv
  have hMvPolynomialEqAeval_3 : ∀ i, (mvPolynomialInProof_206 z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialInProof_206, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (submoduleInProof_32 z) ℤ := fun n =>
    if h : n ≤ matrixZMod_7 δ then b' ⟨matrixZMod_7 δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (submoduleInProof_32 z) ℤ) :=
    ∑ n ∈ Finset.range (matrixZMod_7 δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have hCoeffIdentity_75 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have hMatrixZModIdentity_8 : ∀ i : Fin (matrixZMod_7 δ + 1), B' (matrixZMod_7 δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have hValueEqZero_20 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := complexInProof_10
    intro h
    have h1 := hCoeffIdentity_75 (matrixZMod_7 δ - i.val)
    rw [h, Polynomial.coeff_zero, hMatrixZModIdentity_8] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have hInrMembership : morGt ^ matrixZMod_7 δ * (χ.map (mvPolynomialInProof_206 z η).toRingHom).eval (mvPolynomialEqDet / morGt) =
      ∑ n ∈ Finset.range (matrixZMod_7 δ + 1), (mvPolynomialInProof_206 z η).toRingHom (B' n) * mvPolynomialEqDet ^ n * morGt ^ (matrixZMod_7 δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact powIdentity_1026 _ mvPolynomialEqDet morGt hvImpl n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hsum2 : ∑ n ∈ Finset.range (matrixZMod_7 δ + 1),
      (mvPolynomialInProof_206 z η).toRingHom (B' n) * mvPolynomialEqDet ^ n * morGt ^ (matrixZMod_7 δ - n) =
      ∑ i : Fin (matrixZMod_7 δ + 1), aeval η (b i) * mvPolynomialEqDet ^ (matrixZMod_7 δ - i.val) * morGt ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show matrixZMod_7 δ + 1 - 1 - i.val = matrixZMod_7 δ - i.val by omega, hMatrixZModIdentity_8, hMvPolynomialEqAeval_3,
      show matrixZMod_7 δ - (matrixZMod_7 δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (mvPolynomialInProof_206 z η).toRingHom).eval (mvPolynomialEqDet / morGt) = 0 := by
    have h := hInrMembership.trans (hsum2.trans hMatrixZModAeval)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hvImpl)
  obtain ⟨P, hPirr, hHPirr_3, hHPirr_2⟩ := irreducibleEqZero_3
    ((Polynomial.evalRingHom (mvPolynomialEqDet / morGt)).comp (Polynomial.mapRingHom (mvPolynomialInProof_206 z η).toRingHom)) χ hValueEqZero_20
    (by simpa using hχφ)
  have hAevalIdentity_13 : (P.map (mvPolynomialInProof_206 z η).toRingHom).eval (mvPolynomialEqDet / morGt) = 0 := by simpa using hHPirr_2
  have hInjOnEqBy_3 := injectiveMvPolynomial_8 z η hAI
  have hCastRingHomEqTotalDegree : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at hAevalIdentity_13
    have h2 : P.coeff 0 = 0 := hInjOnEqBy_3 (by rw [map_zero (mvPolynomialInProof_206 z η)]; exact hAevalIdentity_13)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let algebraicNumbers_3 : MvPolynomial (submoduleInProof_32 z) ℤ →+* MvPolynomialCarrier_2 := (rename (Subtype.val : submoduleInProof_32 z → Fin 10)).toRingHom
  have hInjectiveEqRenameInjective : Function.Injective algebraicNumbers_3 := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, algebraicNumbers_3 p = rename Subtype.val p := fun p => rfl
  set PpImpl := P.map algebraicNumbers_3 with algebraicNumbers_27
  have hCoeffEqRename : ∀ n, PpImpl.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [algebraicNumbers_27, Polynomial.coeff_map]; rfl
  have hNatDegreeIdentity_33 : PpImpl.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hInjectiveEqRenameInjective P
  set f := (finSuccEquiv ℤ 10).symm PpImpl with hfdefImpl
  set finSuccEquivAlgebraicNumbers_2 := (finSuccEquiv ℤ 10).symm (χ.map algebraicNumbers_3) with finSuccEquivAlgebraicNumbers
  have hff : finSuccEquiv ℤ 10 f = PpImpl := AlgEquiv.apply_symm_apply _ _
  have hFinSuccEquivEqAlgebraicNumbers : finSuccEquiv ℤ 10 finSuccEquivAlgebraicNumbers_2 = χ.map algebraicNumbers_3 := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ finSuccEquivAlgebraicNumbers_2 := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd algebraicNumbers_3 hHPirr_3)
  have hHPirr : finSuccEquivAlgebraicNumbers_2 ≠ 0 := by
    intro h
    apply hValueEqZero_20
    apply Polynomial.map_injective algebraicNumbers_3 hInjectiveEqRenameInjective
    rw [Polynomial.map_zero, ← hFinSuccEquivEqAlgebraicNumbers, h, map_zero]
  have hAlgebraicNumbersIdentity_10 : ∀ n, (χ.map algebraicNumbers_3).coeff n =
      if h : n ≤ matrixZMod_7 δ then b ⟨matrixZMod_7 δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, hCoeffIdentity_75]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero algebraicNumbers_3
  have hTotalDegreeEqBy_21 : finSuccEquivAlgebraicNumbers_2.totalDegree ≤ δ ^ 43 := by
    apply totalDegreeLeD_3 finSuccEquivAlgebraicNumbers_2
    intro i hi
    rw [hFinSuccEquivEqAlgebraicNumbers, hAlgebraicNumbersIdentity_10] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨matrixZMod_7 δ - i, by omega⟩).2.1
      have := matrixZModLePow_4 δ hδ
      omega
    · exact absurd rfl hi
  have hMap_14 := IsogenyEstimates.G.zeroMulMulZero (δ ^ 43) f finSuccEquivAlgebraicNumbers_2 hHPirr hdvd hTotalDegreeEqBy_21
  have hAlgebraicNumbersBound : ∀ n, l1InProof_2 ((χ.map algebraicNumbers_3).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * OutEqCondition z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [hAlgebraicNumbersIdentity_10]
    split_ifs with h
    · refine (supportBound_10 _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact supportLeTotalDegree _ _ (hb _).2.1
    · simp [l1InProof_2]
  have hAlgebraicNumbersEqBy_4 : (χ.map algebraicNumbers_3).natDegree ≤ matrixZMod_7 δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hAlgebraicNumbersIdentity_10, dif_neg (by omega)]
  have hMatrixZModBound : l1InProof_2 finSuccEquivAlgebraicNumbers_2 ≤ (matrixZMod_7 δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * OutEqCondition z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [rangeIdentity_105 finSuccEquivAlgebraicNumbers_2, hFinSuccEquivEqAlgebraicNumbers]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map algebraicNumbers_3).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * OutEqCondition z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => hAlgebraicNumbersBound n
      _ = ((χ.map algebraicNumbers_3).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * OutEqCondition z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have rEqZero : f ≠ 0 := fun h => hHPirr (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have hTotalDegreeEqBy_11 : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => hHPirr (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain rEqZero hg0
    rw [← hg] at this
    omega
  obtain ⟨hRBound_3, hInlInrDistinct⟩ := exists_rename_eq_of_vars_subset_range inlInr_2 (Subtype.val : submoduleInProof_32 z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := hi'0InProof.1.1 hj
      simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier),
      IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) v π → 0 < v (mvPolynomialInProof_206 z η hRBound_3) → 0 ≤ v (mvPolynomialEqDet / morGt) := by
    intro v π hvp hpos
    have e : mvPolynomialInProof_206 z η hRBound_3 = aeval η inlInr_2 := by rw [← hInlInrDistinct, mvPolynomialInProof_206, aeval_rename]; rfl
    rw [e] at hpos
    exact valueNonneg_390 v mvPolynomialEqDet morGt hvImpl (hvalImpl v π hvp hpos)
  have hcop := intermediateFieldMvPolynomial z η w hw hAI hfin P hPirr hCastRingHomEqTotalDegree (mvPolynomialEqDet / morGt) hAevalIdentity_13 hRBound_3 hN'
  refine ⟨PpImpl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [hCoeffEqRename] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [univFilter_4, j.2]
  · intro n hn
    by_cases hc0 : PpImpl.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : PpImpl.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← rangeIdentity_105 f]
    refine hMap_14.trans ((Nat.mul_le_mul_left _ hMatrixZModBound).trans (matrixZModLePow δ z hδ hz))
  · unfold rangeNatDegree_3
    rw [hNatDegreeIdentity_33]
    have h1 : morGt ^ P.natDegree * (P.map (mvPolynomialInProof_206 z η).toRingHom).eval (mvPolynomialEqDet / morGt) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (PpImpl.coeff n) * mvPolynomialEqDet ^ n * morGt ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [powIdentity_1026 _ mvPolynomialEqDet morGt hvImpl n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), hCoeffEqRename]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialInProof_206, aeval_rename]
      rfl
    rw [← h1, hAevalIdentity_13, mul_zero]
  · rw [← hInlInrDistinct, algebraicNumbers_27, Polynomial.leadingCoeff_map_of_injective hInjectiveEqRenameInjective]
    exact hcop

end IsogenyEstimates.X
