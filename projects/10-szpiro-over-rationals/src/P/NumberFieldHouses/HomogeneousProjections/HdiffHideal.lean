import P.NumberFieldHouses.HomogeneousProjections.PrimeCharPCondition

noncomputable section
namespace Arithmetic.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem renameEqZero_5 (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem finsuppIdentity_97 (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem renameInProof_9.renameIsWeightedHomogeneous_3 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsuppIdentity_97 w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section MatrixDetCondition
variable (p : ℕ) (K : Type) [Field K]

theorem valueEqZero_714 (j : Fin 3) (hj : j ≠ 1) : derivationInProof_12 p K (X (j, 0)) = 0 := by
  classical
  simp [derivationInProof_12, pderiv_X, hj]

theorem renameEqZero_6 (Δ : MvPolynomial (Fin 2) K) :
    derivationInProof_12 p K (mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvPolynomialInProof_77, rename_rename]
    rfl
  rw [this]
  refine renameEqZero_5 _ _ (fun i => ?_) Δ
  fin_cases i
  · exact valueEqZero_714 p K 0 (by decide)
  · exact valueEqZero_714 p K 2 (by decide)

theorem powEqZero_41 (k : ℕ) : derivationInProof_12 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, valueEqZero_714 p K 0 (by decide), smul_zero, smul_zero]

theorem renameIsWeightedHomogeneous_2 (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (mvPolynomialEval a p) δ := by
  have : mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvPolynomialInProof_77, rename_rename]
    rfl
  rw [this]
  refine renameInProof_9.renameIsWeightedHomogeneous_3 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [mvPolynomialEval, submoduleExpSym]

end MatrixDetCondition

section Arithmetic

theorem pLeMul (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * k1Impl p N := by
  unfold k1Impl
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem addLeSubmodule_5 (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (algebraMapNeZero a N + 1) ≤ (arithmeticInProof_3 p a N + k1Impl p N) * submoduleInProof_26 a N := by
  have hk := pLeMul p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1Impl p (M + 1) = k at hk ⊢
  simp only [algebraMapNeZero, arithmeticInProof_3, submoduleInProof_26, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem submoduleEqMul_7 (p a N : ℕ) (hN : 1 ≤ N) :
    submoduleInProof_26 a N * arithmeticInProof_3 p a N + 2 * p * (a * (N - 1)) = p * algebraMapNeZero a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [algebraMapNeZero, arithmeticInProof_3, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem isWeightedHomogeneousIff_3 {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem isWeightedHomogeneous_6 {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem hdiffHideal_2 : PrimeCharPCondition_117 := by
  intro p _ K _ _ a N δ finsuppStrictBound w1Impl Q Δ h10Impl isWeightedHomogeneous_41 h11Impl ha hN hg hw1 hEvalEqZero hw0 isWeightedHomogeneous_36 hQ hΔ hmem
  obtain ⟨hlinImpl, haddImpl, hdiff, hideal_2⟩ := h10Impl p K (MatrixDetCondition K) (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound w1Impl hg rfl hw1
  have hMvPolynomialEqZero_2 : (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N)).IsWeightedHomogeneous (mvPolynomialEval a p) (p * algebraMapNeZero a N) := by
    have hHrEqHw : finsuppStrictBound.IsWeightedHomogeneous (mvPolynomialEval a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have hValueEqZero_21 := (isWeightedHomogeneousIff_3 (mvPolynomialEval a p) _ _).2 hEvalEqZero
    have hRename := (isWeightedHomogeneousIff_3 (mvPolynomialEval a p) _ _).2 hHrEqHw
    rw [Nat.cast_add] at hRename
    have hAevalNePoint := (isWeightedHomogeneousIff_3 (mvPolynomialEval a p) _ _).2 (isWeightedHomogeneous_6 hQ (submoduleInProof_26 a N))
    have h := isWeightedHomogeneous_41 p K a _ _ _ finsuppStrictBound _ hValueEqZero_21 hRename hAevalNePoint
    have e : ((submoduleInProof_26 a N * arithmeticInProof_3 p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * algebraMapNeZero a N : ℕ) : ℤ) := by
      rw [← submoduleEqMul_7 p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (isWeightedHomogeneousIff_3 (mvPolynomialEval a p) _ _).1 h
  have logHeightLeFinrank : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ finsuppStrictBound = 0 →
      eval ξ (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N)) =
        eval ξ (derivationInProof_12 p K finsuppStrictBound) ^ (2 * p) * eval ξ Q ^ submoduleInProof_26 a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ submoduleInProof_26 a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMaxIdentity_4⟩ := Ideal.mem_span_insert.1 hmem
  have hRenameSubmodule : (mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ submoduleInProof_26 a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (arithmeticInProof_3 p a N + k1Impl p N)) ^ submoduleInProof_26 a N ∈ Ideal.span {finsuppStrictBound, w1Impl} := by
    rw [← Ideal.Quotient.eq, hMaxIdentity_4]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', hIndepIdentity_2⟩ := Ideal.mem_span_pair.1 hRenameSubmodule
  have hc : derivationInProof_12 p K (mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N)) = 0 := by
    rw [Derivation.leibniz_pow, renameEqZero_6, smul_zero, smul_zero]
  have hkeyImpl : mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((arithmeticInProof_3 p a N + k1Impl p N) * submoduleInProof_26 a N) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (α ^ submoduleInProof_26 a N) +
        (proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (finsuppStrictBound * E) + proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (w1Impl * E')) := by
    rw [← hlinImpl _ _ hc]
    have e : mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N) * Q ^ submoduleInProof_26 a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((arithmeticInProof_3 p a N + k1Impl p N) * submoduleInProof_26 a N) * α ^ submoduleInProof_26 a N + (finsuppStrictBound * E + w1Impl * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -hIndepIdentity_2
    rw [e, haddImpl, haddImpl, hlinImpl _ _ (powEqZero_41 p K _)]
  have hle := addLeSubmodule_5 p a N ha hN
  have hmemI : mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (algebraMapNeZero a N + 1)), finsuppStrictBound ^ p, w1Impl]) := by
    have hsub : Ideal.span {finsuppStrictBound ^ p, w1Impl} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (algebraMapNeZero a N + 1)), finsuppStrictBound ^ p, w1Impl]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hkeyImpl]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (hideal_2 E).1) (hsub (hideal_2 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have submoduleSpanInProof_54 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (algebraMapNeZero a N + 1)), finsuppStrictBound ^ p, w1Impl] i).IsWeightedHomogeneous (mvPolynomialEval a p)
      (![p * (algebraMapNeZero a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := isWeightedHomogeneous_6 (isWeightedHomogeneous_X K (mvPolynomialEval a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (algebraMapNeZero a N + 1))
      simpa [mvPolynomialEval, submoduleExpSym] using h
    · exact isWeightedHomogeneous_6 hw0 p
    · exact isWeightedHomogeneous_36
  have hPe : (mvPolynomialInProof_77 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N) * proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N)).IsWeightedHomogeneous
      (mvPolynomialEval a p) (p * (submoduleInProof_26 a N * δ + algebraMapNeZero a N)) := by
    have h := (isWeightedHomogeneous_6 (renameIsWeightedHomogeneous_2 p K a hΔ) (p * submoduleInProof_26 a N)).mul hMvPolynomialEqZero_2
    have e : p * (submoduleInProof_26 a N * δ + algebraMapNeZero a N) = p * submoduleInProof_26 a N * δ + p * algebraMapNeZero a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, algebraMapInProof_149⟩ := h11Impl K (mvPolynomialEval a p) _ _ _ _ submoduleSpanInProof_54 hPe hmemI
  refine ⟨proj p (derivationInProof_12 p K) (derivationInProof_12 p K finsuppStrictBound) finsuppStrictBound (Q ^ submoduleInProof_26 a N), c 0, c 1, c 2, hMvPolynomialEqZero_2, logHeightLeFinrank, ?_, (algebraMapInProof_149 0).1, (algebraMapInProof_149 1).1,
    (algebraMapInProof_149 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end Arithmetic.D
