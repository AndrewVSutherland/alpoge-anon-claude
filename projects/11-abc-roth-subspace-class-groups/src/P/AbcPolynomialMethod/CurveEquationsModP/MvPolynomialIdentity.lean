import P.AbcPolynomialMethod.CurveEquationsModP.MvPolynomialEval
import P.AbcPolynomialMethod.CurveEquationsModP.MulMemIdeal
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousGtAdd
import P.AbcPolynomialMethod.CurveEquationsModP.ExistsMvPolynomialIsWeighted

noncomputable section
namespace ExplicitBounds.CurvesImpl
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem depthEqRename (Δ : MvPolynomial (Fin 2) K) :
    depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem depthEqZero (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    derivationMvPolynomial_3 p K (depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v hvImpl => ?_
  rw [depthEqRename] at hvImpl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvImpl)
  fin_cases i <;> simp [mvPolynomialIdentity_130, pderiv_X]

private theorem depthRename (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) δ := by
  classical
  rw [depthEqRename]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • explicitBoundsCurves_6 a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [explicitBoundsCurves_6, explicitBoundsCurves_5]

end Helpers

private theorem addBound_511 (p a M : ℕ) (ha : 1 ≤ a) :
    p * (explicitBoundsCurves a (M + 1) + 1) ≤
      (explicitBoundsCurves_9 p a (M + 1) + explicitBoundsCurves_8 p (M + 1)) *
        explicitBoundsCurves_11 a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * explicitBoundsCurves_8 p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [explicitBoundsCurves_8]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [explicitBoundsCurves, explicitBoundsCurves_9, explicitBoundsCurves_11, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem mvPolynomialIdentity_317 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {finsuppStrictBound w1Impl Q : mvPolynomialInProof_148 K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : derivationMvPolynomial_3 p K finsuppStrictBound ≠ 0) (hw1 : derivationMvPolynomial_3 p K w1Impl = -(finsuppStrictBound ^ (p - 1) * derivationMvPolynomial_3 p K finsuppStrictBound))
    (hEvalEqZero : (derivationMvPolynomial_3 p K finsuppStrictBound).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (a * (N - 1)))
    (isWeightedHomogeneous_39 : finsuppStrictBound.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (a * N))
    (isWeightedHomogeneous_36 : w1Impl.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (explicitBoundsCurves_9 p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (explicitBoundsCurves_9 p a N + explicitBoundsCurves_8 p N), finsuppStrictBound,
        w1Impl}) :
    ∃ P A subalgebraInProof_4 E1Impl : mvPolynomialInProof_148 K, P.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (p
      * explicitBoundsCurves a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ finsuppStrictBound = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationMvPolynomial_3 p K finsuppStrictBound) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ explicitBoundsCurves_11 a N) ∧
      depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * explicitBoundsCurves_11 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (explicitBoundsCurves a N + 1)) + subalgebraInProof_4 * finsuppStrictBound ^ p + E1Impl * w1Impl ∧
      A.IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
        (p * (explicitBoundsCurves_11 a N * δ + explicitBoundsCurves a N) - p * (explicitBoundsCurves a N + 1)) ∧
      subalgebraInProof_4.IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
        (p * (explicitBoundsCurves_11 a N * δ + explicitBoundsCurves a N) - p * (a * N)) ∧
      E1Impl.IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
        (p * (explicitBoundsCurves_11 a N * δ + explicitBoundsCurves a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : derivationMvPolynomial_3 p K (depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * explicitBoundsCurves_11 a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, depthEqZero, smul_zero, smul_zero]
  have hX : ∀ k, derivationMvPolynomial_3 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, mvPolynomialIdentity_130, pderiv_X]
  have hMvPolynomialEqZero_2 : (unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound
      (Q ^ explicitBoundsCurves_11 a (M + 1))).IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
        (p * explicitBoundsCurves a (M + 1)) := by
    have hHrEqHw : finsuppStrictBound.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (isWeightedHomogeneousIff _ _ _).2 isWeightedHomogeneous_39 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := isWeightedHomogeneousGtAdd hp a ((isWeightedHomogeneousIff _ _ _).2 hEvalEqZero)
      hHrEqHw ((isWeightedHomogeneousIff _ _ _).2 (hQ.pow (explicitBoundsCurves_11 a (M + 1))))
    rw [← isWeightedHomogeneousIff]
    convert h using 1
    simp only [explicitBoundsCurves, explicitBoundsCurves_9, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have logHeightLeFinrank : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ finsuppStrictBound = 0 →
      eval ξ (unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (Q ^ explicitBoundsCurves_11 a (M + 1))) =
        eval ξ (derivationMvPolynomial_3 p K finsuppStrictBound) ^ (2 * p) * eval ξ Q ^ explicitBoundsCurves_11 a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (powMemIdeal_5 (derivationMvPolynomial_3 p K) p (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (Q ^ explicitBoundsCurves_11 a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMaxIdentity_4⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ explicitBoundsCurves_11 a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (explicitBoundsCurves_9 p a (M + 1) +
        explicitBoundsCurves_8 p (M + 1))) ^ explicitBoundsCurves_11 a (M + 1) ∈ Ideal.span {finsuppStrictBound, w1Impl} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [hMaxIdentity_4, add_sub_cancel_left])
  obtain ⟨subalgebraInProof_4, E1Impl, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have hkeyImpl : depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * explicitBoundsCurves_11 a (M + 1)) *
      unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (Q ^ explicitBoundsCurves_11 a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((explicitBoundsCurves_9 p a (M + 1) +
        explicitBoundsCurves_8 p (M + 1)) * explicitBoundsCurves_11 a (M + 1)) *
          unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (α ^ explicitBoundsCurves_11 a (M + 1)) +
        (unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (finsuppStrictBound * subalgebraInProof_4) +
          unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (w1Impl * E1Impl)) := by
    rw [← mulIdentity_682 _ _ _ _ hL, ← mulIdentity_682 _ _ _ _ (hX _),
      ← addIdentity_494, ← addIdentity_494]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (explicitBoundsCurves a (M + 1) + 1)), finsuppStrictBound ^ p, w1Impl])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (explicitBoundsCurves a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {finsuppStrictBound ^ p, w1Impl} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have hmemI : depthInProof_2 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * explicitBoundsCurves_11 a (M + 1)) *
      unfoldProjIdentity p (derivationMvPolynomial_3 p K) (derivationMvPolynomial_3 p K finsuppStrictBound) finsuppStrictBound (Q ^ explicitBoundsCurves_11 a (M + 1)) ∈ I := by
    rw [hkeyImpl]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (addBound_511 p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (mulMemIdeal_4 _ p _ finsuppStrictBound subalgebraInProof_4 rfl))
    · exact mulMemIdeal_5 _ p _ finsuppStrictBound w1Impl E1Impl hw1
  have submoduleSpanInProof_54 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (explicitBoundsCurves a (M + 1) + 1)),
      finsuppStrictBound ^ p, w1Impl] i).IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
        (![p * (explicitBoundsCurves a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [explicitBoundsCurves_6, explicitBoundsCurves_5] using
        (isWeightedHomogeneous_X K (explicitBoundsCurves_6 a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (explicitBoundsCurves a (M + 1) + 1))
    · simpa using isWeightedHomogeneous_39.pow p
    · exact isWeightedHomogeneous_36
  have hLP := ((depthRename a p hΔ).pow
    (p * explicitBoundsCurves_11 a (M + 1))).mul hMvPolynomialEqZero_2
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, algebraMapInProof_149⟩ := existsMvPolynomialIsWeighted _ _ _ submoduleSpanInProof_54 hLP hmemI
  refine ⟨_, c 0, c 1, c 2, hMvPolynomialEqZero_2, logHeightLeFinrank, ?_, (algebraMapInProof_149 0).1, (algebraMapInProof_149 1).1, (algebraMapInProof_149 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ExplicitBounds.CurvesImpl
