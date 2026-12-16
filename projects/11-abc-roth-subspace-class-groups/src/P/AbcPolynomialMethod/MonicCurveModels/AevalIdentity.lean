import Mathlib

noncomputable section

namespace ExplicitBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def mvPolynomialPolynomial_5 : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem finsuppEqAdd_14 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem addEqQ {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  finsuppEqAdd_14 m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeffEqZero_116 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (addEqQ hP h)

private theorem mIdentity_56 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := addEqQ hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem supportLeAdd {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := addEqQ hc hm; simp; omega)
    fun m hm m' hm' h ↦ mIdentity_56 hc (addEqQ hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem coeffEqOptionEquivLeft (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvPolynomialPolynomial_5 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [mvPolynomialPolynomial_5, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem coeffIdentity_122 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (mvPolynomialPolynomial_5 P).coeff (m 1) = P.coeff m := by
  rw [coeffEqOptionEquivLeft, Finset.sum_eq_single m
    (fun b hb hbmImpl ↦ ite_eq_right fun h ↦ hbmImpl (mIdentity_56 hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem coeffIdentity_51 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (mvPolynomialPolynomial_5 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := coeffIdentity_122 hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [coeffEqOptionEquivLeft, coeffEqZero_116 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := addEqQ hP hb
    omega

theorem pEqQ_3 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : mvPolynomialPolynomial_5 P = mvPolynomialPolynomial_5 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeffIdentity_122 hP m hm,
      ← coeffIdentity_122 hQ m hm, h]
  · rw [coeffEqZero_116 hP hm, coeffEqZero_116 hQ hm]

theorem mvPolynomialEqCoeff_5 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (mvPolynomialPolynomial_5 P).coeff n := by
  rw [MvPolynomial.eval_eq', coeffEqOptionEquivLeft]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := addEqQ hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem natDegreeLeTotalDegree_2 (P : MvPolynomial (Fin 2) R) :
    (mvPolynomialPolynomial_5 P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeffEqOptionEquivLeft]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem mvPolynomialIdentity_61 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (mvPolynomialPolynomial_5 P).map f = mvPolynomialPolynomial_5 (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp mvPolynomialPolynomial_5)
    (g := mvPolynomialPolynomial_5.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [mvPolynomialPolynomial_5]) fun i ↦ by fin_cases i <;> simp [mvPolynomialPolynomial_5]) P

end

section
variable {K : Type} [Field K]

theorem totalDegreeLeNatDegree {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (h01Impl : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (mvPolynomialPolynomial_5 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [mvPolynomialEqCoeff_5 hΔ] at h01Impl
  have hNeInProof : h * q ≠ 0 := by rintro h0; simp [h0] at h01Impl
  have hdegImpl : (mvPolynomialPolynomial_5 (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegreeLeTotalDegree_2 _).trans hΔ.totalDegree_le)
      h01Impl
  have coeffInProof_52 := hΔ.totalDegree hNeInProof
  have hne' : mvPolynomialPolynomial_5 (h * q) ≠ 0 := by rintro h0; simp [h0] at h01Impl
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hNeInProof)
    (right_ne_zero_of_mul hNeInProof)] at coeffInProof_52
  rw [map_mul] at hdegImpl hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hdegImpl
  have := natDegreeLeTotalDegree_2 h
  have := natDegreeLeTotalDegree_2 q
  omega

def aevalIdentity_19 (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem aevalIdentityIsHomogeneous (k : ℕ) (g : K[X]) : (aevalIdentity_19 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem aevalIdentityEqP {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    mvPolynomialPolynomial_5 (aevalIdentity_19 k g) = g := by
  rw [aevalIdentity_19, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mvPolynomialPolynomial_5, C_mul_X_pow_eq_monomial]

theorem aevalIdentityDvdP {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ mvPolynomialPolynomial_5 P) : aevalIdentity_19 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : mvPolynomialPolynomial_5 P = 0
  · rw [pEqQ_3 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have hdegImpl : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (natDegreeLeTotalDegree_2 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * aevalIdentity_19 r.natDegree r,
    pEqQ_3 hP ?_ ?_⟩
  · convert (aevalIdentityIsHomogeneous _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (aevalIdentityIsHomogeneous _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, aevalIdentityEqP le_rfl, aevalIdentityEqP le_rfl,
      hr]
    simp [mvPolynomialPolynomial_5]

theorem gcdStrictBound [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (hNeInProof : mvPolynomialPolynomial_5 Δ ≠ 0) :
    (gcd (mvPolynomialPolynomial_5 Φ) (mvPolynomialPolynomial_5 Δ)).natDegree + c < μ := by
  set g := gcd (mvPolynomialPolynomial_5 Φ) (mvPolynomialPolynomial_5 Δ)
  have hg0 : g ≠ 0 := fun h ↦ hNeInProof ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : aevalIdentity_19 g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← aevalIdentityEqP (le_refl g.natDegree), h, map_zero]
  have := hR _ (aevalIdentityDvdP hΔ (gcd_dvd_right _ _)) (aevalIdentityDvdP hΦ (gcd_dvd_left _ _))
  rwa [(aevalIdentityIsHomogeneous g.natDegree g).totalDegree hne'] at this

end

section

theorem isHomogeneousInProof_3 {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem mvPolynomialIdentity_21 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← addEqQ hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem mvPolynomialPderiv {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem mvPolynomialAeval_67 (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = mvPolynomialPolynomial_5 p :=
  rfl

theorem coeffEqSupport_11 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [mvPolynomialAeval_67, coeffEqOptionEquivLeft, Finset.sum_filter, eq_comm]

theorem coeffEqSupport_8 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem eIdentity_14 {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (heImpl : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  mIdentity_56 hp (addEqQ hp heImpl) he i h

theorem supportEqCoeff_4 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (eIdentity_14 hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem coeffIdentity_62 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (coeffIdentity_51 hp k)

theorem coeffIdentity_108 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := coeffIdentity_122 hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem valueNeZero_80 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, coeffEqSupport_8,
    supportEqCoeff_4 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem natDegreeLeN_3 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeffEqSupport_8]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := addEqQ hp he.1
  omega

end

section

theorem evalEqMvPolynomial {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem mvPolynomialIdentity_96 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end ExplicitBounds
