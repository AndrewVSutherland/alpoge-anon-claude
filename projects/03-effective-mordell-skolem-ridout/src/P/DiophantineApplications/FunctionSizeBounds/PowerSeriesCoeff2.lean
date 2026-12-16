module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace Corollaries.Curves

open Polynomial

variable {k : Type} [Field k]

private def polynomialLsum (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem polynomialLsumEqMul (b : ℕ → k) (c : k) (n : ℕ) :
    polynomialLsum b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [polynomialLsum, mul_comm]

private theorem polynomialLsumIdentity (b : ℕ → k) (n : ℕ) : polynomialLsum b (X ^ n) = b n := by
  simpa using polynomialLsumEqMul b 1 n

private def matrixInProof_800 (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def corollariesCurves_24 {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem degreeLtD {D : ℕ} (v : Fin D → k) : (corollariesCurves_24 v).degree < D :=
  degree_sum_fin_lt v

private theorem coeffIdentity_375 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (corollariesCurves_24 v).coeff i = v i := by
  classical
  simp only [corollariesCurves_24, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem coeffEqR_2 {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    corollariesCurves_24 (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeffIdentity_375 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (degreeLtD _) (by exact_mod_cast not_lt.mp hn))

private theorem matrixEqPolynomialLsum (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (matrixInProof_800 b D).mulVec v j = polynomialLsum b (corollariesCurves_24 v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, matrixInProof_800, Matrix.of_apply, corollariesCurves_24, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, polynomialLsumEqMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem vNeDegree {b : ℕ → k} {D : ℕ} (h : (matrixInProof_800 b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polynomialLsum b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨corollariesCurves_24 w, fun h0 => hw0 ?_, degreeLtD w, fun j hj => ?_⟩
  · funext i
    simpa [coeffIdentity_375] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [matrixEqPolynomialLsum] at this

private theorem rEqZero_7 {b : ℕ → k} {m : ℕ} (h : (matrixInProof_800 b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, polynomialLsum b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← coeffEqR_2 hr, h0]
    simp [corollariesCurves_24]
  · funext j
    rw [matrixEqPolynomialLsum, coeffEqR_2 hr]
    exact hz j j.2

private theorem monicEqZero_3 {b : ℕ → k} {m : ℕ} (h : (matrixInProof_800 b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, polynomialLsum b (g * X ^ j) = 0 := by
  classical
  set H := matrixInProof_800 b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + corollariesCurves_24 (H⁻¹.mulVec w), monic_X_pow_add (degreeLtD _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degreeLtD _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [matrixEqPolynomialLsum] at this
    rw [add_mul, map_add, this, ← pow_add, polynomialLsumIdentity]
    simp [w]

private theorem valueEqZero_190 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem leadingCoeffIdentity_3 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem polynomialLsumEqZero {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, polynomialLsum b (r * X ^ j) = 0) → r = 0)
    (hsingImpl : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polynomialLsum b (v * X ^ j) = 0)
    (hlowImpl : ∀ j < m, polynomialLsum b (g * X ^ j) = 0) : ∀ j < N, polynomialLsum b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have hNeInProof : ∃ j, j < N ∧ polynomialLsum b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find hNeInProof
  have coprimeCard : p < N := (Nat.find_spec hNeInProof).1
  have hp : polynomialLsum b (g * X ^ p) ≠ 0 := (Nat.find_spec hNeInProof).2
  have hbelow : ∀ n < p, polynomialLsum b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min hNeInProof hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (hlowImpl p (not_le.mp hlt))
  obtain ⟨v, hv0Impl, rationalInProof_3, hvImpl⟩ := hsingImpl (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (polynomialLsum b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = polynomialLsum b (g * h) := fun h => rfl
  have hMvPolynomialIdentity_11 : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have hTotalDegreeEqBy_5 : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hv0Impl).mpr (by exact_mod_cast rationalInProof_3))
  have hAddEqModByMonicAddDiv : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := hvImpl j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine valueEqZero_190 ψ _ fun n hn => hMvPolynomialIdentity_11 n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← hAddEqModByMonicAddDiv, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have hq0Impl : v /ₘ g ≠ 0 := by
    intro h0
    apply hv0Impl
    rw [← hAddEqModByMonicAddDiv, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have hdegImpl : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) hq0Impl]
    omega
  have h1 := hvImpl (p - s) (by omega)
  rw [← hAddEqModByMonicAddDiv, hr, zero_add, mul_assoc, ← hψ,
    leadingCoeffIdentity_3 ψ _ fun n hn => hMvPolynomialIdentity_11 n (hdegImpl ▸ hn), hdegImpl, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq0Impl) hp h1

private theorem polynomialLsumEqRange (b : ℕ → k) (g : k[X]) (j : ℕ) :
    polynomialLsum b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, polynomialLsumEqMul]

private theorem powerSeriesEqPolynomialLsum (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      polynomialLsum b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, polynomialLsumEqRange]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem powerSeriesCoeff_5 : PowerSeriesMatrixCondition := by
  intro k _ f D₀ D₁ hD hdetImpl
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (matrixInProof_800 b D).det ≠ 0) D₀
  have hm : (matrixInProof_800 b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (matrixInProof_800 b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have hMLeD : m ≤ D₀ := Nat.findGreatest_le D₀
  have hsingImpl : ∀ D, m < D → D ≤ D₁ → (matrixInProof_800 b D).det = 0 := fun D hD' hPowBound_73 => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact hdetImpl D (by omega) hPowBound_73
  obtain ⟨g, hg, hgm, hlowImpl⟩ := monicEqZero_3 hm
  have hallImpl := polynomialLsumEqZero hg hgm (fun r hr hz => rEqZero_7 hm hr hz)
    (fun D hD' hPowBound_73 => vNeDegree (hsingImpl D hD' hPowBound_73)) hlowImpl
  set B := PowerSeries.mk b
  set Q := g.reverse
  have hDegreeEqWithBot : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have hmkImpl : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases hT0Impl : T = 0
    · exact Or.inr hT0Impl
    · left
      exact (natDegree_lt_iff_degree_lt hT0Impl).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at hmkImpl ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, hDegreeEqWithBot.trans hMLeD, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hDegreeEqWithBot.trans hMLeD)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [hmkImpl]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, powerSeriesEqPolynomialLsum, hallImpl j (by omega), sub_zero]

end Corollaries.Curves
