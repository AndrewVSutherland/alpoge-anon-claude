import P.AbcPolynomialMethod.MonicCurveModels.Subring
import P.AbcPolynomialMethod.MonicCurveModels.AevalIdentity

namespace ExplicitBounds.CurveHeights
open Arithmetic
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 F)[X]) (k : ℕ) :
    (natDegreeBound i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [natDegreeBound, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem subringEqMvPolynomial_6 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    natDegreeBound i (subringInProof_82 f n N) = C (-MvPolynomial.pderiv i (subringInProof_110 f n)) := by
  ext k : 1
  rw [coeffEqMvPolynomial_2, subringInProof_82, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases hkN : k = N <;> simp [hk, hkN, show N ≠ 0 by omega]

private theorem mvPolynomialEqDerivative_4 (P : subringInProof_4 F) :
    mvPolynomialPolynomial_5 (MvPolynomial.pderiv 1 P) = derivative (mvPolynomialPolynomial_5 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_5]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [mvPolynomialPolynomial_5, MvPolynomial.pderiv_X]

private theorem subringEqF {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    mvPolynomialPolynomial_5 (subringInProof_110 f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [subringInProof_110, mvPolynomialPolynomial_5, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem subringEqMvPolynomial_5 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    subringInProof_110 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * subringInProof_110 f f.natDegree := by
  refine pEqQ_3 (subringIsHomogeneous f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (subringIsHomogeneous f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, subringEqF hn, subringEqF le_rfl]
    simp [mvPolynomialPolynomial_5]

private theorem mvPolynomialNeZero_32 {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (subringInProof_110 f f.natDegree) ≠ 0 := by
  rw [mvPolynomialEqCoeff_5 (subringIsHomogeneous f _), subringEqF le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem isUnitInProof_29 {p : subringInProof_4 F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem natDegreeNeZero_2 [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : subringInProof_4 F}
    (hπ : Prime π)
    (hg : π ∣ subringInProof_110 f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (subringInProof_110 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (subringInProof_110 f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have rEqZero : f ≠ 0 := hf.ne_zero
  have hAevalIdentity_22 : mvPolynomialPolynomial_5 (subringInProof_110 f n) = f := subringEqF hdn
  have hAevalIdentity_28 := congrArg mvPolynomialPolynomial_5 (subringIsHomogeneous f n).sum_X_mul_pderiv
  have hClosedBallMembership : mvPolynomialPolynomial_5 (MvPolynomial.X 0 : subringInProof_4 F) = 1 := by simp [mvPolynomialPolynomial_5]
  have hX1 : mvPolynomialPolynomial_5 (MvPolynomial.X 1 : subringInProof_4 F) = Polynomial.X := by simp [mvPolynomialPolynomial_5]
  have hMvPolynomialEqPolynomial : mvPolynomialPolynomial_5 (MvPolynomial.C β : subringInProof_4 F) = Polynomial.C β := by simp [mvPolynomialPolynomial_5]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, mvPolynomialEqDerivative_4, hAevalIdentity_22, hClosedBallMembership, hX1,
    one_mul] at hAevalIdentity_28
  have incInProof_3 : mvPolynomialPolynomial_5 (MvPolynomial.pderiv 0 (subringInProof_110 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (subringInProof_110 f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, mvPolynomialEqDerivative_4, hAevalIdentity_22, hMvPolynomialEqPolynomial, ← hAevalIdentity_28]
    ring
  have hunit : IsUnit (mvPolynomialPolynomial_5 π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have hlinImpl : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : mvPolynomialPolynomial_5 π ∣ f := hAevalIdentity_22 ▸ map_dvd mvPolynomialPolynomial_5 hg
    have h2 : mvPolynomialPolynomial_5 π ∣ n • f + (C β - X) * derivative f := incInProof_3 ▸ map_dvd mvPolynomialPolynomial_5 hw
    have h3 : mvPolynomialPolynomial_5 π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (hlinImpl.mul_right hsep).isUnit_of_dvd' h1 h3
  have hValueNeZero : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (subringInProof_110 f f.natDegree) ≠ 0 := mvPolynomialNeZero_32 rEqZero
  have hsplit : subringInProof_110 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * subringInProof_110 f f.natDegree :=
    subringEqMvPolynomial_5 hdn
  have eqvInProof_57 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have hq0Impl : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain hValueNeZero hq0Impl, MvPolynomial.totalDegree_X] at htd
      have hdegImpl : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (isUnitInProof_29 hValueNeZero h0)
      have hLogBound_46 : IsUnit q := isUnitInProof_29 hq0Impl (by omega)
      exact hLogBound_46.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := totalDegreeLeNatDegree (subringIsHomogeneous f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (isUnitInProof_29 hValueNeZero (by omega))
  have heval : ∀ P : subringInProof_4 F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (eqvInProof_57.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (eqvInProof_57.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem totalDegreeEqZero_5 {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : subringInProof_4 F}
    (h1 : h ∣ finrankBound (subringInProof_82 f n N) (derivative (subringInProof_82 f n N)))
    (h2 : h ∣ finrankBound (subringInProof_82 f n N) (mvPolynomialLam (subringInProof_82 f n N) 1 β 0)) : h.totalDegree = 0 := by
  have hmonImpl : (subringInProof_82 f n N).Monic := subringMonic f n hN
  have hdim : (AdjoinRoot.powerBasis' hmonImpl).dim = N := subringEqN f n N
  have hnorm : ∀ u : subringInProof_4 F, Algebra.norm (subringInProof_4 F) (AdjoinRoot.of (subringInProof_82 f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' hmonImpl).basis,
      Fintype.card_fin, hdim]
  have oneLeExpExp : AdjoinRoot.root (subringInProof_82 f n N) ^ N =
      AdjoinRoot.of (subringInProof_82 f n N) (subringInProof_110 f n) := by
    have h0 : AdjoinRoot.mk (subringInProof_82 f n N) (X ^ N - C (subringInProof_110 f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (subringInProof_4 F) (AdjoinRoot.root (subringInProof_82 f n N)) ^ N = subringInProof_110 f n ^ N := by
    rw [← map_pow, oneLeExpExp, hnorm]
  have hderImpl : derivative (subringInProof_82 f n N) = C (N : subringInProof_4 F) * X ^ (N - 1) := by
    simp [subringInProof_82, derivative_X_pow]
  have hMetricIdentity : finrankBound (subringInProof_82 f n N) (derivative (subringInProof_82 f n N)) =
      (N : subringInProof_4 F) ^ N * Algebra.norm (subringInProof_4 F) (AdjoinRoot.root (subringInProof_82 f n N)) ^ (N - 1) := by
    rw [finrankBound, hderImpl, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have hfDImpl : mvPolynomialLam (subringInProof_82 f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (subringInProof_110 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (subringInProof_110 f n))) := by
    rw [mvPolynomialLam, subringEqMvPolynomial_6 f n hN, subringEqMvPolynomial_6 f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have hrestrict : finrankBound (subringInProof_82 f n N) (mvPolynomialLam (subringInProof_82 f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (subringInProof_110 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (subringInProof_110 f n))) ^ N := by
    rw [finrankBound, hfDImpl, AdjoinRoot.mk_C, hnorm]
  rw [hMetricIdentity] at h1
  rw [hrestrict] at h2
  have rEqZero : f ≠ 0 := hf.ne_zero
  have hg0 : subringInProof_110 f n ≠ 0 := subringNeZero rEqZero (by omega)
  have hr0 : Algebra.norm (subringInProof_4 F) (AdjoinRoot.root (subringInProof_82 f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have hNu : IsUnit ((N : subringInProof_4 F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hNu.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain listHeightLog hb0Impl, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, hWfDvdMonoidExistsIrreducibleFactor⟩ := WfDvdMonoid.exists_irreducible_factor hu listHeightLog
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have hNormEqBy_3 : π ∣ Algebra.norm (subringInProof_4 F) (AdjoinRoot.root (subringInProof_82 f n N)) := by
    rcases hπ.dvd_or_dvd (hWfDvdMonoidExistsIrreducibleFactor.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h hNu) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have hAevalEqMvPolynomial : π ∣ subringInProof_110 f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow hNormEqBy_3 (by omega)
  have hDvdNegIdentity := dvd_neg.mp (hπ.dvd_of_dvd_pow (hWfDvdMonoidExistsIrreducibleFactor.trans h2))
  exact natDegreeNeZero_2 hf hn hβ hπ hAevalEqMvPolynomial hDvdNegIdentity

end ExplicitBounds.CurveHeights
