module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory MvPolynomial

private theorem mEqFinsupp_5 (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem eBound_9 {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem coeffLeSupport {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : Bounded e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem mvPolynomialBoundedDegree_3 (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | Bounded e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast coeffLeSupport hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [mEqFinsupp_5 m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have hzeroImpl (H : MvPolynomial (Fin 2) ℤ) (hH : Bounded e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨eBound_9 hH hm' 0, eBound_9 hH hm' 1⟩
      rw [hzeroImpl _ h₁, hzeroImpl _ h₂]

private theorem evalEqZero_124 (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, Exceptional e t → eval t Q = 0 := by
  let s := (mvPolynomialBoundedDegree_3 e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have hprodImpl : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) hprodImpl
  · rintro t ⟨H, hH0, boundedDegree_138, hHt⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(mvPolynomialBoundedDegree_3 e).mem_toFinset.mpr boundedDegree_138, hH0⟩) hHt

private def factorialInProof_53 (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem factorialInProof_178 (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    NaiveHeightLE (factorialInProof_53 P) (P i).1 ∧ NaiveHeightLE (factorialInProof_53 P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [NaiveHeightLE, factorialInProof_53] at h ⊢
  omega

theorem factorialInProof_177 : CorollariesCondition_355 := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := evalEqZero_124 (B (factorialInProof_53 P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (factorialInProof_178 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := evalEqZero_124 (B (factorialInProof_53 P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (factorialInProof_178 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := evalEqZero_124 b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end Corollaries.EffectiveNumberFieldBounds
