import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2

noncomputable section
namespace Arithmetic.IntegralPoints
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5
open Polynomial

section
variable {K : Type} [Field K]

private theorem submoduleInProof_361 {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : submoduleInProof_3 a n u) : submoduleInProof_3 a m u := h ▸ hu

private theorem gDvdSub {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem aevalIdentityIdentity_88 {G : K[X][X]} {t0 s0 : K} (h0 : aevalIdentity_25 G t0 s0 = 0) (u : K[X][X]) :
    aevalIdentity_25 (u %ₘ G) t0 s0 = aevalIdentity_25 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [aevalIdentity_25, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem inlCondition_33 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs cardLeIntermediateField R R' : K[X][X]}
    (h : InlCondition p G b c Δ q qs cardLeIntermediateField R R') : InlCondition p G b c Δ q qs cardLeIntermediateField (R %ₘ G) (R' %ₘ G) := by
  unfold D.InlCondition at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (gDvdSub R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (gDvdSub R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem uEqCoeff (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have hdivImpl : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have hmodImpl : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, hmodImpl⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, hdivImpl, hmodImpl]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem submoduleNatDegree_3 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : submoduleInProof_3 a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have hiN : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have hdegImpl : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a hiN
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem mulEqAlgebraMap_2 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem hNeMul {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ HsImpl : K[X][X], G ∣ C h - H * HsImpl := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := mulEqAlgebraMap_2 pb.basis (AdjoinRoot.mk G H)
    obtain ⟨HsImpl, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨HsImpl, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem submoduleInProof_476 (h0 : MvPolynomialCondition_3) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : submoduleInProof_3 a (a * N) G) (hu : submoduleInProof_3 a n u) :
    submoduleInProof_3 a (n + a * N - a - 1) (finrankStrictBound G u) := by
  obtain ⟨hmul, haddImpl, -, hdt, hderImpl, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (hderImpl _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (hderImpl _ _ hu)
  exact (haddImpl _ _ _ (submoduleInProof_361 (by ring) e1) (submoduleInProof_361 (by ring) e2)).2

private theorem submoduleNatDegree_4 (h0 : MvPolynomialCondition_3) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : submoduleInProof_3 a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : submoduleInProof_3 a n X) :
    submoduleInProof_3 a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, hmodImpl, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (hmodImpl N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (submoduleInProof_361 (by ring) hw)

end

theorem hmonoHR (h0 : MvPolynomialCondition_3) (h2 : IsAlgClosedPrimeCondition_3) (h3 : PrimeCharPCondition_25) (h4 : IsAlgClosedPrimeCondition_4) : IsAlgClosedPrimeCondition_2 := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 hG0Impl hΔ
  obtain ⟨hmul, haddImpl, hmono, -, hderImpl, -, -, hmonImpl⟩ := h0 K a
  obtain ⟨q, qs, cardLeIntermediateField, R, R', hrep, ⟨hLogLeR, hLen_2⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨hd0Impl, hlinImpl, hsum, honeImpl⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have ha1Impl : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have hValueNeZero_18 : (p : ℤ) ≤ subringIdentity p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((k1Impl p N + 2 * a * N : ℕ) : ℤ) = (k1Impl p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have matrixInProof_104 : submoduleInProof_3 a (a * N - a) (derivative G) := hderImpl _ _ hA.mvPolynomialEval_5
  have powEqMul_21 : submoduleInProof_3 a ((p - 1 : ℕ) : ℤ) (evalEqSuccAbove p : K[X][X]) := by
    have := hmonImpl (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have hSubmoduleIdentity_38 := (haddImpl _ _ _ (submoduleInProof_476 h0 hA.mvPolynomialEval_5 hLogLeR)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ matrixInProof_104 powEqMul_21) hLen_2))).2
  have hSubmoduleIdentity_35 := submoduleInProof_476 h0 hA.mvPolynomialEval_5 hLen_2
  obtain ⟨h, hh, HsImpl, hHs⟩ := hNeMul hA.monic hA.vanishingIdealEqIdeal hH
  obtain ⟨A1, hAdjoinRoot_15⟩ : ∃ A1, A1 = (C (Δ ^ p) * HsImpl * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, hAdjoinRoot_12⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * HsImpl * finrankStrictBound G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, realInProof_37, hA1, algebraMapInProof_148⟩ := uEqCoeff h A1
  obtain ⟨prodEqMul, impCastHomEq, hA2, algebraMapInProof_151⟩ := uEqCoeff h A2
  have hG1Impl : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have hNatDegreeEqBy_8 : A1.natDegree < N := by
    rw [hAdjoinRoot_15, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hG1Impl
  have hNatDegreeEqBy_7 : A2.natDegree < N := by
    rw [hAdjoinRoot_12, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hG1Impl
  have hAdjoinRoot_3 := submoduleNatDegree_3 (a := a) hh hNatDegreeEqBy_8 algebraMapInProof_148
  have hAdjoinRoot_4 := submoduleNatDegree_3 (a := a) hh hNatDegreeEqBy_7 algebraMapInProof_151
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * HsImpl * R' := by
    rw [hAdjoinRoot_15]
    exact gDvdSub _
  have d2 : G ∣ A2 + C (Δ ^ p) * HsImpl * finrankStrictBound G R' := by
    rw [hAdjoinRoot_12, ← sub_neg_eq_add]
    exact gDvdSub _
  have hAdjoinRoot := hd0Impl q qs cardLeIntermediateField R R' hrep
  have tendstoGtAtTop := inlCondition_33 (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ honeImpl (hlinImpl (-m1) _ _ _ _ _ hAdjoinRoot))
    (hlinImpl (-prodEqMul) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') + -prodEqMul * R) -
      (realInProof_37 * (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') + impCastHomEq * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') + -prodEqMul * R) -
        (realInProof_37 * (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') + impCastHomEq * R) =
        C (Δ ^ p) * (C h - (R' * finrankStrictBound G R - R * finrankStrictBound G R' - derivative G * evalEqSuccAbove p * R' ^ 2) * HsImpl) -
          (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') * (A1 - C (Δ ^ p) * HsImpl * R') -
          R * (A2 + C (Δ ^ p) * HsImpl * finrankStrictBound G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have submoduleZModIdentity_7 : G ∣ C h * (0 + -m1 * finrankStrictBound G R' + -prodEqMul * R') - (realInProof_37 * finrankStrictBound G R' + impCastHomEq * R') := by
    have e : C h * (0 + -m1 * finrankStrictBound G R' + -prodEqMul * R') - (realInProof_37 * finrankStrictBound G R' + impCastHomEq * R') =
        -(finrankStrictBound G R' * (A1 - C (Δ ^ p) * HsImpl * R')) - R' * (A2 + C (Δ ^ p) * HsImpl * finrankStrictBound G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have hFibIdentity := (haddImpl _ _ _ (hmul _ _ _ _ hAdjoinRoot_3 hSubmoduleIdentity_38) (hmono _ _ _ (by linarith) (hmul _ _ _ _ hAdjoinRoot_4 hLogLeR))).1
  have hHmonoIdentity_3 := (haddImpl _ _ _ (hmul _ _ _ _ hAdjoinRoot_3 hSubmoduleIdentity_35) (hmono _ _ _ (by linarith) (hmul _ _ _ _ hAdjoinRoot_4 hLen_2))).1
  have hMonicIdentity_4 := submoduleNatDegree_4 h0 hA.monic hA.deg hA.mvPolynomialEval_5 hh dX hFibIdentity
  have hMonicIdentity_6 := submoduleNatDegree_4 h0 hA.monic hA.deg hA.mvPolynomialEval_5 hh submoduleZModIdentity_7 hHmonoIdentity_3
  by_cases hvImpl : aevalIdentity_25 R t0 s0 + aevalIdentity_25 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, cardLeIntermediateField, R, R', hrep, And.intro (hmono _ _ _ (by linarith) hLogLeR) (hmono _ _ _ (by linarith) hLen_2), hvImpl⟩
  by_cases hRangeNotMem : aevalIdentity_25 (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') t0 s0 + aevalIdentity_25 (finrankStrictBound G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, hAdjoinRoot, And.intro (hmono _ _ _ (by linarith) hSubmoduleIdentity_38) (hmono _ _ _ (by linarith) hSubmoduleIdentity_35), hRangeNotMem⟩
  refine ⟨_, _, _, _, _, tendstoGtAtTop, And.intro (hmono _ _ _ (by linarith) hMonicIdentity_4) (hmono _ _ _ (by linarith) hMonicIdentity_6), ?_⟩
  rw [aevalIdentityIdentity_88 hG0Impl, aevalIdentityIdentity_88 hG0Impl]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [aevalIdentity_25, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz hvImpl hRangeNotMem
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hRangeNotMem + ((prodEqMul.eval (C s0)).eval t0) * hvImpl

end Arithmetic.IntegralPoints
