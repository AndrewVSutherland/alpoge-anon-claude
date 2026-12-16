import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.QEqZero

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open Arithmetic.MilnorWood.GenusImpl NormalForms.CoeffSingleMulAddNonemptyOfNeEmptyTheory

variable {R : Type} [CommRing R]

private theorem aevalEqZero_147 {a b K : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    (H : MvPolynomial (Fin 2) R) (hH : ∀ m ∈ H.support, m 0 * a + m 1 * b < K) :
    ∀ n ≤ -(K : ℤ), (aeval ![y, z] H).coeff n = 0 := by
  intro n hn
  rw [aevalEqSupport_3]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : ((m 0 * a + m 1 * b : ℕ) : ℤ) < K := by exact_mod_cast hH m hm
  have hmonImpl := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy (m 0)) (coeffCondition_6 hz (m 1))
  rw [hmonImpl.2 n (by linarith), mul_zero]

private theorem aevalEqZero_150 {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    {F : MvPolynomial (Fin 2) R} (hF : SupportCondition a b F) : ∀ n : ℕ, a * b ≤ n → (aeval ![y, z] F).coeff (-(n : ℤ)) = 0 := by
  intro n hn
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hab : ((a * b : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  have mvPolynomialEval_42 := aevalEqZero_147 hy hz G (K := a * b) hF
  rw [hFG, map_add, map_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub, mvPolynomialEval_42 _ (by linarith)]
  simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hza := coeffCondition_6 hz a
  have hyb : CoeffCondition_2 (a * b) (y ^ b) := Nat.mul_comm b a ▸ coeffCondition_6 hy b
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [hza.1, hyb.1, sub_self, add_zero]
  · have h' : ((a * b : ℕ) : ℤ) < n := by exact_mod_cast h
    rw [hza.2 _ (by linarith), hyb.2 _ (by linarith), sub_self, add_zero]

open Classical in
private def rangeFilter_43 (a b : ℕ) : Finset ℕ :=
  (Finset.range (a * b)).filter fun n => ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n

open Classical in
private def arithmeticGenus_12 (a b n : ℕ) : Fin 2 →₀ ℕ :=
  if h : ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n then h.choose else 0

private theorem rangeFilterIffAdd {a b n : ℕ} :
    n ∈ rangeFilter_43 a b ↔ n < a * b ∧ ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n := by
  simp only [rangeFilter_43, Finset.mem_filter, Finset.mem_range]

private theorem addEqN_4 {a b n : ℕ} (hn : n ∈ rangeFilter_43 a b) :
    arithmeticGenus_12 a b n 0 * a + arithmeticGenus_12 a b n 1 * b = n := by
  have h := (rangeFilterIffAdd.1 hn).2
  unfold arithmeticGenus_12
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

private def matrixMvPolynomial_25 (a b : ℕ) (y z : R⸨X⸩) : Matrix (rangeFilter_43 a b) (rangeFilter_43 a b) R :=
  Matrix.of fun q p => (y ^ arithmeticGenus_12 a b p 0 * z ^ arithmeticGenus_12 a b p 1).coeff (-((q : ℕ) : ℤ))

private def rangeFilter_39 (a b : ℕ) (y z : R⸨X⸩) : rangeFilter_43 a b → R :=
  fun q => (z ^ a - y ^ b).coeff (-((q : ℕ) : ℤ))

private theorem detEqOne_11 {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) :
    (matrixMvPolynomial_25 a b y z).det = 1 := by
  have hmonImpl : ∀ p : rangeFilter_43 a b,
      CoeffCondition_2 (p : ℕ) (y ^ arithmeticGenus_12 a b p 0 * z ^ arithmeticGenus_12 a b p 1) := by
    intro p
    have h := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy (arithmeticGenus_12 a b p 0))
      (coeffCondition_6 hz (arithmeticGenus_12 a b p 1))
    rwa [addEqN_4 p.2] at h
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun p _ => (hmonImpl p).1
  · intro q p hpq
    have h : (p : ℕ) < q := hpq
    exact (hmonImpl p).2 _ (by omega)

private def mvPolynomialInProof_791 (a b : ℕ) (y z : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  X 1 ^ a - X 0 ^ b + ∑ p : rangeFilter_43 a b,
    monomial (arithmeticGenus_12 a b p) (-(Matrix.mulVec (matrixMvPolynomial_25 a b y z).adjugate (rangeFilter_39 a b y z)) p)

private theorem mvPolynomialInProof_893 {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) :
    SupportConditionAevalCondition a b y z (mvPolynomialInProof_791 a b y z) := by
  set M := matrixMvPolynomial_25 a b y z with hM
  set r := rangeFilter_39 a b y z with hr
  set c := -(Matrix.mulVec M.adjugate r) with hc
  have hAevalIdentity_6 : Matrix.mulVec M c = -r := by
    rw [hc, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hM, detEqOne_11 hy hz, one_smul,
      Matrix.one_mulVec]
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (d : R), aeval ![y, z] (monomial m d) = d • (y ^ m 0 * z ^ m 1) := by
    intro m d
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, HahnSeries.algebraMap_apply']
    simp
  have hComapAlgebraMap : aeval ![y, z] (mvPolynomialInProof_791 a b y z) =
      z ^ a - y ^ b + ∑ p : rangeFilter_43 a b, c p • (y ^ arithmeticGenus_12 a b p 0 * z ^ arithmeticGenus_12 a b p 1) := by
    simp only [mvPolynomialInProof_791, map_add, map_sub, map_pow, aeval_X, map_sum, hmono, hc, hM, hr]
    simp
  have hshapeImpl : SupportCondition a b (mvPolynomialInProof_791 a b y z) := by
    intro m hm
    have e : mvPolynomialInProof_791 a b y z - X 1 ^ a + X 0 ^ b =
        ∑ p : rangeFilter_43 a b, monomial (arithmeticGenus_12 a b p) (c p) := by
      show X 1 ^ a - X 0 ^ b + (∑ p : rangeFilter_43 a b, monomial (arithmeticGenus_12 a b p) (c p)) - X 1 ^ a + X 0 ^ b = _
      ring
    rw [e] at hm
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hp), addEqN_4 p.2]
    exact (rangeFilterIffAdd.1 p.2).1
  refine ⟨hshapeImpl, fun i j => ?_⟩
  by_cases hn : i * a + j * b < a * b
  · have hq : i * a + j * b ∈ rangeFilter_43 a b :=
      rangeFilterIffAdd.2 ⟨hn, Finsupp.single 0 i + Finsupp.single 1 j, by simp⟩
    have h1 := congrFun hAevalIdentity_6 ⟨_, hq⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, hr, matrixMvPolynomial_25, rangeFilter_39, Matrix.of_apply] at h1
    rw [hComapAlgebraMap, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [show (∑ p : rangeFilter_43 a b, c p * (y ^ arithmeticGenus_12 a b p 0 * z ^ arithmeticGenus_12 a b p 1).coeff
        (-((i * a + j * b : ℕ) : ℤ))) = -(z ^ a - y ^ b).coeff (-((i * a + j * b : ℕ) : ℤ)) by
      rw [← h1]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _]
    ring
  · exact aevalEqZero_150 hy hz hshapeImpl _ (not_lt.1 hn)

private theorem aStrictBound {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  omega

private theorem fIdentity_47 {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    {F F' : MvPolynomial (Fin 2) R} (hF : SupportConditionAevalCondition a b y z F) (hF' : SupportConditionAevalCondition a b y z F') : F = F' := by
  set D := F - F' with hD
  have key : D = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by rw [hD]; ring
  have hlowImpl : ∀ m ∈ D.support, m 0 * a + m 1 * b < a * b := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hF.1 m h
    · exact hF'.1 m h
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) D.support :=
    (injOnGtAdd hab).mono fun m hm => aStrictBound (hlowImpl m hm)
  by_contra hNeInProof
  have hD0 : D ≠ 0 := sub_ne_zero.2 hNeInProof
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup D.support
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
    (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have key2Impl := (aevalEqSupport_6 hy hz D
    (N := D.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  have hzeroImpl : (aeval ![y, z] D).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 0 := by
    rw [hD, map_sub, HahnSeries.coeff_sub, hF.2, hF'.2, sub_zero]
  rw [hmax] at key2Impl
  rw [hzeroImpl, Finset.sum_eq_single_of_mem (s := D.support.filter fun m' : Fin 2 →₀ ℕ =>
    m' 0 * a + m' 1 * b = m 0 * a + m 1 * b) m (Finset.mem_filter.2 ⟨hm, rfl⟩)] at key2Impl
  · exact (MvPolynomial.mem_support_iff.1 hm) key2Impl.symm
  · intro m' hm' hNeInProof
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm (Finset.mem_filter.1 hm').2) hNeInProof

private theorem coeffIdentity_383 {R' : Type} [CommRing R'] (ρ : R →+* R') {k l M : ℕ} {u v : R⸨X⸩}
    {u' v' : R'⸨X⸩} (hu : ∀ n < -(k : ℤ), u.coeff n = 0) (hvImpl : ∀ n < -(l : ℤ), v.coeff n = 0)
    (hu' : ∀ n < -(k : ℤ), u'.coeff n = 0) (hv' : ∀ n < -(l : ℤ), v'.coeff n = 0)
    (hIdealGtElim : ∀ w ≤ M, u'.coeff ((w : ℤ) - k) = ρ (u.coeff ((w : ℤ) - k)))
    (hvv : ∀ w ≤ M, v'.coeff ((w : ℤ) - l) = ρ (v.coeff ((w : ℤ) - l))) :
    ∀ w ≤ M, (u' * v').coeff ((w : ℤ) - (k + l : ℕ)) = ρ ((u * v).coeff ((w : ℤ) - (k + l : ℕ))) := by
  intro w hw
  rw [coeffEqHasAntidiagonal_2 hu' hv' w, coeffEqHasAntidiagonal_2 hu hvImpl w, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, hIdealGtElim _ (by omega), hvv _ (by omega)]

private theorem coeffIdentity_250 {R' : Type} [CommRing R'] (ρ : R →+* R') {a M : ℕ} {y : R⸨X⸩} {y' : R'⸨X⸩}
    (hy : CoeffCondition_2 a y) (hy' : CoeffCondition_2 a y') (h : ∀ w ≤ M, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)))
    (n : ℕ) : ∀ w ≤ M, (y' ^ n).coeff ((w : ℤ) - (n * a : ℕ)) = ρ ((y ^ n).coeff ((w : ℤ) - (n * a : ℕ))) := by
  induction n with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact coeffIdentity_383 ρ (coeffCondition_6 hy n).2 hy.2 (coeffCondition_6 hy' n).2 hy'.2 ih h

private theorem addLeMul_47 {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : SupportCondition a b F) :
    ∀ m ∈ F.support, m 0 * a + m 1 * b ≤ a * b := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have hG : m ∉ (F - X 1 ^ a + X 0 ^ b).support := fun h => by have := hF m h; omega
  rw [MvPolynomial.notMem_support_iff] at hG
  have h1 : Finsupp.single 1 a ≠ m := by
    rintro rfl
    simp at hlt
  have h0 : Finsupp.single 0 b ≠ m := by
    rintro rfl
    simp [mul_comm] at hlt
  rw [MvPolynomial.mem_support_iff] at hm
  exact hm (by simpa [coeff_X_pow, h1, h0] using hG)

private theorem hshapeSupportCondition {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    {F : MvPolynomial (Fin 2) R} (hF : SupportConditionAevalCondition a b y z F) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (y' z' : R'⸨X⸩) (hy' : CoeffCondition_2 a y') (hz' : CoeffCondition_2 b z')
    (h : ∀ w ≤ a * b, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧
      z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) :
    SupportConditionAevalCondition a b y' z' (map ρ F) := by
  have hshapeImpl : SupportCondition a b (map ρ F) := by
    intro m hm
    have e : map ρ F - X 1 ^ a + X 0 ^ b = map ρ (F - X 1 ^ a + X 0 ^ b) := by simp
    rw [e] at hm
    exact hF.1 m (MvPolynomial.support_map_subset _ _ hm)
  refine ⟨hshapeImpl, fun i j => ?_⟩
  set n := i * a + j * b with hn
  by_cases hnab : a * b ≤ n
  · exact aevalEqZero_150 hy' hz' hshapeImpl n hnab
  have hle := addLeMul_47 hF.1
  have htermImpl : ∀ m ∈ F.support, (y' ^ m 0 * z' ^ m 1).coeff (-(n : ℤ)) =
      ρ ((y ^ m 0 * z ^ m 1).coeff (-(n : ℤ))) := by
    intro m hm
    have hk := hle m hm
    have hmonImpl := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy (m 0)) (coeffCondition_6 hz (m 1))
    have hmon' := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy' (m 0)) (coeffCondition_6 hz' (m 1))
    by_cases hnk : m 0 * a + m 1 * b < n
    · rw [hmonImpl.2 _ (by omega), hmon'.2 _ (by omega), map_zero]
    · have hw := coeffIdentity_383 ρ (coeffCondition_6 hy (m 0)).2 (coeffCondition_6 hz (m 1)).2 (coeffCondition_6 hy' (m 0)).2
        (coeffCondition_6 hz' (m 1)).2 (coeffIdentity_250 ρ hy hy' (fun w hw => (h w hw).1) (m 0))
        (coeffIdentity_250 ρ hz hz' (fun w hw => (h w hw).2) (m 1)) (m 0 * a + m 1 * b - n) (by omega)
      have e : ((m 0 * a + m 1 * b - n : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast [Nat.cast_sub (not_lt.1 hnk)]
        ring
      rw [e] at hw
      exact hw
  rw [aevalEqSupport_3, Finset.sum_subset (MvPolynomial.support_map_subset ρ F)]
  · rw [← map_zero ρ, ← hF.2 i j, aevalEqSupport_3, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.coeff_map, htermImpl m hm, map_mul]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

private theorem coeffConditionAeval_2 {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    {F : MvPolynomial (Fin 2) R} (hF : SupportCondition a b F) (t : R) (ht : a * t = 1) :
    CoeffCondition_2 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F)) := by
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hd : pderiv 1 F = C (a : R) * X 1 ^ (a - 1) + pderiv 1 G := by
    rw [hFG, map_add, map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    simp
  have hsupp : ∀ m ∈ (pderiv 1 G).support, m 0 * a + m 1 * b < (a - 1) * b := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      rw [h, zero_mul] at hm
      exact hm rfl
    have h1 := hF _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    simp at h1
    rw [Nat.sub_mul, one_mul]
    have : m 0 * a + m 1 * b + b < a * b := by linarith
    omega
  have hE := aevalEqZero_147 hy hz (pderiv 1 G) hsupp
  have hzmImpl := coeffCondition_6 hz (a - 1)
  have hvalImpl : aeval ![y, z] (pderiv 1 F) =
      HahnSeries.single 0 (a : R) * z ^ (a - 1) + aeval ![y, z] (pderiv 1 G) := by
    rw [hd, map_add, map_mul, aeval_C, map_pow, aeval_X, algebraMapEqHahnSeries]
    rfl
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hvalImpl, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ le_rfl, hzmImpl.1]
    simp [mul_comm t, ht]
  · rw [hvalImpl, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ hn.le, hzmImpl.2 _ hn]
    simp

private theorem monotoneInProof_8 {x y : ℕ} (h : x ≤ y) : ex x ≤ ex y := by
  unfold ex
  calc (x + 2) ^ (x + 2) ≤ (y + 2) ^ (x + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_1450 (s : ℕ) :
    2 + s * (s * (2 ^ ex (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1)) *
      2 ^ (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1) + 1))) ≤ 2 ^ ex^[3] s := by
  set S := 2 ^ (s + 1) * (s + 1) with hS
  set E := S * (S + 1) with hE
  have hS2 : 2 * (s + 1) ≤ S := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have hPrimeIdentity_4 : S ≤ ex s := by
    unfold ex
    calc S ≤ (s + 2) ^ (s + 1) * (s + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (s + 2) ^ (s + 2) := by ring
  have hAddEqBy_210 : E + 1 ≤ ex (ex s) := by
    have h1 : E + 1 ≤ (ex s + 2) ^ 2 := by
      have : S + 1 ≤ ex s + 2 := by omega
      calc E + 1 ≤ (S + 1) ^ 2 := by rw [hE]; nlinarith
        _ ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left this _
    exact h1.trans (by unfold ex; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hiterImpl : ex (E + 1) ≤ ex^[3] s := monotoneInProof_8 hAddEqBy_210
  set X := ex E with hX
  have hX2 : E + 2 ≤ X := by
    rw [hX]; unfold ex
    calc E + 2 = (E + 2) ^ 1 := (pow_one _).symm
      _ ≤ (E + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hAddEqBy_176 : (E + 3) * X ≤ ex (E + 1) := by
    rw [hX]; unfold ex
    calc (E + 3) * (E + 2) ^ (E + 2) ≤ (E + 3) * (E + 3) ^ (E + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (E + 1 + 2) ^ (E + 1 + 2) := by ring
  have hexpImpl : X + E + 1 + (2 * s + 1) ≤ ex^[3] s := by
    refine le_trans ?_ (hAddEqBy_176.trans hiterImpl)
    nlinarith
  have hsq : 2 + s * s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h1
    have h3 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by ring
    omega
  calc 2 + s * (s * (2 ^ X * 2 ^ (E + 1))) ≤ (2 + s * s) * 2 ^ (X + E + 1) := by
        have e : (2 : ℕ) ^ (X + E + 1) = 2 ^ X * 2 ^ (E + 1) := by rw [← pow_add, add_assoc]
        rw [e]
        have : 1 ≤ 2 ^ X * 2 ^ (E + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ (2 * s + 1) * 2 ^ (X + E + 1) := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (X + E + 1 + (2 * s + 1)) := by ring
    _ ≤ 2 ^ ex^[3] s := Nat.pow_le_pow_right (by norm_num) hexpImpl

private theorem sumBound_252 (ν : RingSeminorm R) {ι : Type} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem mvPolynomialLePow_19 (searchInProof_2 : SmoothHypersurfacesEffectiveForm) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y z : R⸨X⸩}
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (hysImpl : Bd ν s y) (hzs : Bd ν s z) (hs : a * b ≤ s) (m : Fin 2 →₀ ℕ) :
    ν ((mvPolynomialInProof_791 a b y z).coeff m) ≤ 2 ^ ex^[3] s := by
  obtain ⟨hsingle, hOneBound_44, -, -, hdetImpl⟩ := searchInProof_2 R ν hν
  set S := 2 ^ (s + 1) * (s + 1) with hSdef
  set E := S * (S + 1) with hBallIdentity_2
  have hsS : s ≤ S := le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (by positivity))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have hstepImpl : ∀ (T : ℕ) (u v : R⸨X⸩), s ≤ T → Bd ν s u → Bd ν T v → Bd ν (2 * T + 1) (u * v) :=
    fun T u v hT hu hvImpl => (hOneBound_44 T u ((hOneBound_44 s u hu).1 T hT)).2.2.2.2.1 v hvImpl
  have honeImpl : Bd ν s (1 : R⸨X⸩) := by
    have h := hsingle s 0 1 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
    simpa using h
  have hTendstoGtLog : ∀ k, 2 * (2 ^ k * (s + 1) - 1) + 1 = 2 ^ (k + 1) * (s + 1) - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k * (s + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have h2 : 2 ^ (k + 1) * (s + 1) = 2 * (2 ^ k * (s + 1)) := by ring
    omega
  have hle : ∀ k, s ≤ 2 ^ k * (s + 1) - 1 := by
    intro k
    have : s + 1 ≤ 2 ^ k * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    omega
  have hMultiplicativeIdentity : ∀ j, Bd ν (2 ^ j * (s + 1) - 1) (z ^ j) := by
    intro j
    induction j with
    | zero => simpa using honeImpl
    | succ j ih =>
      rw [← hTendstoGtLog, pow_succ']
      exact hstepImpl _ _ _ (hle j) hzs ih
  have hpowImpl : ∀ i j, Bd ν (2 ^ (i + j) * (s + 1) - 1) (y ^ i * z ^ j) := by
    intro i j
    induction i with
    | zero => simpa using hMultiplicativeIdentity j
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by ring, ← hTendstoGtLog, pow_succ', mul_assoc]
      exact hstepImpl _ _ _ (hle (i + j)) hysImpl ih
  have hmono : ∀ i j, i + j ≤ s + 1 → Bd ν S (y ^ i * z ^ j) := by
    intro i j hij
    refine (hOneBound_44 _ _ (hpowImpl i j)).1 S ?_
    have : 2 ^ (i + j) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hij
    have : 2 ^ (i + j) * (s + 1) ≤ S := Nat.mul_le_mul_right _ this
    omega
  have hcoefImpl : ∀ u : R⸨X⸩, Bd ν S u → ∀ q : ℕ, q ≤ S → ν (u.coeff (-(q : ℤ))) ≤ 2 ^ E := by
    intro u hu q hq
    have h := hu.2 (S - q)
    rw [show ((S - q : ℕ) : ℤ) - S = -(q : ℤ) by push_cast [Nat.cast_sub hq]; ring] at h
    refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have hlowImpl : ∀ p : rangeFilter_43 a b, (p : ℕ) < a * b := fun p => (rangeFilterIffAdd.1 p.2).1
  have hM : ∀ q p, ν (matrixMvPolynomial_25 a b y z q p) ≤ 2 ^ E := by
    intro q p
    have hw := addEqN_4 p.2
    have h0 : arithmeticGenus_12 a b p 0 ≤ arithmeticGenus_12 a b p 0 * a := Nat.le_mul_of_pos_right _ ha
    have h1 : arithmeticGenus_12 a b p 1 ≤ arithmeticGenus_12 a b p 1 * b := Nat.le_mul_of_pos_right _ hb
    have := hlowImpl p
    have := hlowImpl q
    exact hcoefImpl _ (hmono _ _ (by omega)) q (by omega)
  have haS : a ≤ s := le_trans (Nat.le_mul_of_pos_right _ hb) hs
  have hbSImpl : b ≤ s := le_trans (Nat.le_mul_of_pos_left _ ha) hs
  have hr : ∀ q, ν (rangeFilter_39 a b y z q) ≤ 2 ^ (E + 1) := by
    intro q
    have := hlowImpl q
    have hz' : Bd ν S (z ^ a) := by simpa using hmono 0 a (by omega)
    have hy' : Bd ν S (y ^ b) := by simpa using hmono b 0 (by omega)
    simp only [rangeFilter_39, HahnSeries.coeff_sub]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [pow_succ]
    linarith [hcoefImpl _ hz' q (by omega), hcoefImpl _ hy' q (by omega)]
  have hcard : Fintype.card (rangeFilter_43 a b) ≤ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun n hn => Finset.mem_range.2 (rangeFilterIffAdd.1 hn).1).trans ?_
    simpa using hs
  have hadj := (hdetImpl (rangeFilter_43 a b) (matrixMvPolynomial_25 a b y z) E (hcard.trans (hsS.trans hSE)) hM).2
  set c := -(Matrix.mulVec (matrixMvPolynomial_25 a b y z).adjugate (rangeFilter_39 a b y z)) with hc
  have hcb : ∀ p, ν (c p) ≤ s * (2 ^ ex E * 2 ^ (E + 1)) := by
    intro p
    rw [hc, Pi.neg_apply, map_neg_eq_map]
    simp only [Matrix.mulVec, dotProduct]
    refine (sumBound_252 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ ex E * 2 ^ (E + 1)) fun q _ => ?_).trans ?_
    · exact (map_mul_le_mul ν _ _).trans (mul_le_mul (hadj p q) (hr q) (apply_nonneg ν _) (by positivity))
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hX : ∀ (i : Fin 2) (n : ℕ), ν ((X i ^ n : MvPolynomial (Fin 2) R).coeff m) ≤ 1 := by
    intro i n
    rw [coeff_X_pow]
    split_ifs
    · exact hν
    · simp
  have hF : (mvPolynomialInProof_791 a b y z).coeff m = ((X 1 ^ a : MvPolynomial (Fin 2) R).coeff m -
      (X 0 ^ b : MvPolynomial (Fin 2) R).coeff m) + ∑ p : rangeFilter_43 a b, (monomial (arithmeticGenus_12 a b p) (c p)).coeff m := by
    rw [mvPolynomialInProof_791, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum]
    rfl
  have hsum : ν (∑ p : rangeFilter_43 a b, (monomial (arithmeticGenus_12 a b p) (c p)).coeff m) ≤
      s * (s * (2 ^ ex E * 2 ^ (E + 1))) := by
    refine (sumBound_252 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((s : ℝ) * (2 ^ ex E * 2 ^ (E + 1))) fun p _ => ?_).trans ?_
    · rw [coeff_monomial]
      split_ifs
      · exact hcb p
      · simp only [map_zero]; positivity
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hnum : (2 : ℝ) + s * (s * (2 ^ ex E * 2 ^ (E + 1))) ≤ 2 ^ ex^[3] s := by
    exact_mod_cast powBoundInProof_1450 s
  rw [hF]
  refine le_trans ?_ hnum
  refine (map_add_le_add ν _ _).trans (add_le_add ?_ hsum)
  refine (map_sub_le_add ν _ _).trans ?_
  linarith [hX 1 a, hX 0 b]

theorem mvPolynomialFIdentity : ArithmeticGenusCondition_33 := by
  intro searchInProof_2 R _ a b y z ha hb hab hy hz
  refine ⟨⟨mvPolynomialInProof_791 a b y z, mvPolynomialInProof_893 hy hz,
    fun F hF => fIdentity_47 hab hy hz hF (mvPolynomialInProof_893 hy hz)⟩, fun F hF => ?_⟩
  obtain rfl := fIdentity_47 hab hy hz hF (mvPolynomialInProof_893 hy hz)
  refine ⟨fun R' _ ρ y' z' hy' hz' h => hshapeSupportCondition hy hz hF ρ y' z' hy' hz' h,
    fun t ht => coeffConditionAeval_2 hy hz hF.1 t ht, fun ν s hν hysImpl hzs hs m => ?_⟩
  exact mvPolynomialLePow_19 searchInProof_2 ha hb ν s hν hysImpl hzs hs m

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
