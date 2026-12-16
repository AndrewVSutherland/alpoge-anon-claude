import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.UnfoldProjIdentity
import P.NumberFieldHouses.HomogeneousProjections.OutPrime
import P.NumberFieldHouses.HomogeneousProjections.HdiffHideal
import P.NumberFieldHouses.HomogeneousProjections.IdealMemSpanRangeIffExistsFun

noncomputable section
namespace Arithmetic.IntegralPoints
open MvPolynomial D

namespace PrimeCharPCondition_162
variable {K : Type} [Field K]

theorem derivationGtSubMembership_2 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : MatrixDetCondition K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) n) :
    (derivationInProof_12 p K u).IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((subMembership ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [subMembership]
  have e1 : ((subMembership ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [subMembership]
  have h0 := pderivGtSingle hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := pderivGtSingle hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (subMembership ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [mvPolynomialIdentity_134]
  refine isWeightedHomogeneous h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem derivationGtSubMembership {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : MatrixDetCondition K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) e) (j : ℕ) :
    (inlGtInr (derivationInProof_12 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := derivationGtSubMembership_2 (K := K) hp ω hu
    show (derivationInProof_12 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := derivationGtSubMembership_2 hp ω hg
    have h1 := hg.mul (derivationGtSubMembership_2 hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (subMembership ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * derivationInProof_12 p K (inlGtInr (derivationInProof_12 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : MatrixDetCondition K) * (derivationInProof_12 p K g * inlGtInr (derivationInProof_12 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine isWeightedHomogeneous ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem projGtSubMembership {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g finsuppStrictBound u : MatrixDetCondition K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) eg)
    (hw : finsuppStrictBound.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) e) :
    (proj p (derivationInProof_12 p K) g finsuppStrictBound u).IsWeightedHomogeneous (fun v => (subMembership ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine sumMemIsWeightedHomogeneous _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((isWeightedHomogeneousMvPolynomial hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (subMembership ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (derivationGtSubMembership hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end PrimeCharPCondition_162

theorem hdiffHideal : PrimeCharPCondition_162 := by
  intro p _ K _ _ ω eg D κ δ T e finsuppStrictBound w1Impl Q endInProof_3 hω hg hw1 hEvalEqZero hw0 isWeightedHomogeneous_36 hQ hΔ hmem hle
  obtain ⟨hlinImpl, haddImpl, hdiff, hideal_2⟩ := unfoldProjIdentity p K (MatrixDetCondition K) (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound w1Impl hg rfl hw1
  have hX : ∀ k : ℕ, derivationInProof_12 p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, valueEqZero_714 p K 2 (by decide), smul_zero, smul_zero]
  have hMvPolynomialEqZero_2 : (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ T)).IsWeightedHomogeneous (subMembership ω p) (T * D + 2 * p * eg) := by
    have hValueEqZero_21 := (isWeightedHomogeneousIff_3 (subMembership ω p) _ _).2 hEvalEqZero
    have hRename := (isWeightedHomogeneousIff_3 (subMembership ω p) _ _).2 hw0
    rw [Nat.cast_add] at hRename
    have hAevalNePoint := (isWeightedHomogeneousIff_3 (subMembership ω p) _ _).2 (isWeightedHomogeneous_6 hQ T)
    have h := PrimeCharPCondition_162.projGtSubMembership (Fact.out : p.Prime).one_lt.le ω hValueEqZero_21 hRename hAevalNePoint
    refine (isWeightedHomogeneousIff_3 (subMembership ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have logHeightLeFinrank : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ finsuppStrictBound = 0 →
      eval ξ (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ T)) =
        eval ξ (derivationInProof_12 p K finsuppStrictBound) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMaxIdentity_4⟩ := Ideal.mem_span_insert.1 hmem
  have hRenameSubmodule : (endInProof_3 ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {finsuppStrictBound, w1Impl} := by
    rw [← Ideal.Quotient.eq, hMaxIdentity_4]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', hIndepIdentity_2⟩ := Ideal.mem_span_pair.1 hRenameSubmodule
  have hc : derivationInProof_12 p K (endInProof_3 ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (MatrixDetCondition K) p, zero_mul, zero_mul]
  have hkeyImpl : endInProof_3 ^ (p * T) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (α ^ T) +
        (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (finsuppStrictBound * E) + proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (w1Impl * E')) := by
    rw [← hlinImpl _ _ hc]
    have e' : endInProof_3 ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (finsuppStrictBound * E + w1Impl * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -hIndepIdentity_2
    rw [e', haddImpl, haddImpl, hlinImpl _ _ (hX _)]
  rw [mul_comm] at hle
  have hmemI : endInProof_3 ^ (p * T) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, finsuppStrictBound ^ p, w1Impl]) := by
    have hsub : Ideal.span {finsuppStrictBound ^ p, w1Impl} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, finsuppStrictBound ^ p, w1Impl]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hkeyImpl]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (hideal_2 E).1) (hsub (hideal_2 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have submoduleSpanInProof_54 : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, finsuppStrictBound ^ p, w1Impl] i).IsWeightedHomogeneous (subMembership ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := isWeightedHomogeneous_6 (isWeightedHomogeneous_X K (subMembership ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [subMembership, hω] using h
    · exact isWeightedHomogeneous_6 hw0 p
    · exact isWeightedHomogeneous_36
  have hPe := (isWeightedHomogeneous_6 hΔ (p * T)).mul hMvPolynomialEqZero_2
  obtain ⟨c, hc, algebraMapInProof_149⟩ := idealMemSpanRangeIffExistsFun K (subMembership ω p) _ _ _ _ submoduleSpanInProof_54 hPe hmemI
  refine ⟨proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ T), c 0, c 1, c 2, hMvPolynomialEqZero_2, logHeightLeFinrank, ?_, (algebraMapInProof_149 0).1, (algebraMapInProof_149 1).1,
    (algebraMapInProof_149 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end Arithmetic.IntegralPoints
