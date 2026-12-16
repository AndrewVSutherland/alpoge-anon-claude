import P.NumberFieldHouses.HomogeneousProjections.PrimeCharPCondition

noncomputable section
namespace Arithmetic.D
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem qMemDep {ω : ι → ℝ} {x y : ℝ} {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep p dep K ω x) (hxy : x ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

theorem depMembership_5 (ω : ι → ℝ) (c : K) : (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.asIdealEqP]
  · exact absurd rfl ha

theorem depMemSubmoduleDep_19 (v : elimInr dep) (e : ℕ) : (X v ^ e : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (e * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p v) := by
  classical
  refine depIffSupport_2.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem depMembership_21 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p v) := by
  have h := depMemSubmoduleDep_19 (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).le

theorem prodMemDep_3 {σ : Type} (f : σ → idealMvPowerSeries K dep) {γ : ℝ} (hf : ∀ i, f i ∈ submoduleDep p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ submoduleDep p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact depMembership_5 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (powMemDep (hf i) _) ih

theorem aevalMemDep {σ : Type} (f : σ → idealMvPowerSeries K dep) {γ : ℝ} (hf : ∀ i, f i ∈ submoduleDep p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ submoduleDep p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact prodMemDep_3 f hf s.support s

end degrees


section primeDefectAxioms
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mulEqX_2 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem submoduleDepMembership_23 (l : Fin 5) : (X (isTranscendenceBasisEqTrdeg l 0) : idealMvPowerSeries K notAlgebraicIndependent) ∈ submoduleDep p notAlgebraicIndependent K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := depMembership_21 (p := p) (K := K) (isTranscendenceBasisEqTrdeg l 0)
  have hvImpl : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p (isTranscendenceBasisEqTrdeg l 0) = 1 / p := by
    simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound, isTranscendenceBasisEqTrdeg, notAlgebraicIndependent, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [hvImpl] at h

omit [Fact p.Prime] in
theorem grpOverEqPow_2 : grpOver p notAlgebraicIndependent K (X 0) = X (isTranscendenceBasisEqTrdeg 0 0) ^ p := by
  rw [grpOver, aeval_X]
  simp [aevalIdentity, isTranscendenceBasisEqTrdeg, WittVector.coeff_mk]

theorem coeffMemSubmodule_7 (r : Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent)) {k : ℕ} (hk : 1 ≤ k)
    (v : elimInr (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ submoduleInProof_15 p K 2 k r := by
  have h := depMemSubmoduleDep_19 (p := p) (K := K) v e
  rw [he] at h
  rw [submoduleInProof_15, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun a ha => (depIffSupport_2.1 h a ha).ge,
    depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeffMemSubmodule_3 (r : Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ submoduleInProof_15 p K 2 k r ∧ (r q).coeff 1 ∈ submoduleInProof_15 p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeffMemSubmodule_7 r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeffMemSubmodule_7 r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem powEqAeval_9 (hS : MvPolynomialIsHomogeneousCondition_36) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (h01Impl : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : idealMvPowerSeries K notAlgebraicIndependent, X (isTranscendenceBasisEqTrdeg 0 0) ^ i * X (isTranscendenceBasisEqTrdeg 2 0) ^ j =
      a * aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] Δ ^ (p * T) + b * grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p notAlgebraicIndependent K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ submoduleDep p notAlgebraicIndependent K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ h01Impl hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] : Fin 2 → idealMvPowerSeries K notAlgebraicIndependent) l ∈ submoduleDep p notAlgebraicIndependent K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using submoduleDepMembership_23 (p := p) (K := K) 0
    · simpa using submoduleDepMembership_23 (p := p) (K := K) 2
  refine ⟨aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] A, aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] idealMvPowerSeries K notAlgebraicIndependent) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, grpOverEqPow_2, ← pow_mul]
  · have := aevalMemDep _ hf hA
    rwa [mulEqX_2] at this
  · have := aevalMemDep _ hf hB
    rwa [mulEqX_2] at this


theorem powEqAeval_8 (hS : MvPolynomialIsHomogeneousCondition_36) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (h01Impl : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : idealMvPowerSeries K notAlgebraicIndependent, (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] Δ ^ (p * T) + b * grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p notAlgebraicIndependent K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDep p notAlgebraicIndependent K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : idealMvPowerSeries K notAlgebraicIndependent,
      y = a * aeval ![X (isTranscendenceBasisEqTrdeg 0 0), X (isTranscendenceBasisEqTrdeg 2 0)] Δ ^ (p * T) + b * grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p notAlgebraicIndependent K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDep p notAlgebraicIndependent K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := powEqAeval_9 (p := p) hS hΔ h01Impl (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : idealMvPowerSeries K notAlgebraicIndependent) ∈ submoduleDep p notAlgebraicIndependent K 1 0 := by
      rw [← map_natCast (C : K →+* idealMvPowerSeries K notAlgebraicIndependent)]
      exact depMembership_5 1 _
    have hc := mulMemDep (mulMemDep hch (powMemDep (submoduleDepMembership_23 (p := p) (K := K) 3) i))
      (powMemDep (submoduleDepMembership_23 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', mulEqX_2] at hc
    refine ⟨_ * a, _ * b, ?_, mulMemDep hc ha, mulMemDep hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : idealMvPowerSeries K notAlgebraicIndependent) * X (isTranscendenceBasisEqTrdeg 3 0) ^ i *
      X (isTranscendenceBasisEqTrdeg 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem sumMemRange_10 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i *
      ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) ^ (L - 1 - i) ∈
      submoduleDep p notAlgebraicIndependent K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0) : idealMvPowerSeries K notAlgebraicIndependent) ∈
      submoduleDep p notAlgebraicIndependent K 1 (1 / p + 1 / p) :=
    add_mem (mulMemDep (submoduleDepMembership_23 3) (submoduleDepMembership_23 0))
      (mulMemDep (submoduleDepMembership_23 4) (submoduleDepMembership_23 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i ∈ submoduleDep p notAlgebraicIndependent K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact depMembership_5 1 _
  have h := mulMemDep hm (powMemDep (powMemDep hη p) (L - 1 - i))
  rw [h2] at h
  refine qMemDep h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem mulEqAdd_42 {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end primeDefectAxioms

theorem subalgebraInProof_123 : PrimeCharPCondition_146 := by
  intro p hp K hK hKpImpl r m Δ P A subalgebraInProof_4 E1Impl δ T n c k hS hm hr1 hΔ h01Impl hP hA hE0 hE1 hrel hk1Impl hk
  have hL := powEqAeval_8 (p := p) (K := K) hS hΔ h01Impl (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := sumMemRange_10 (p := p) m (T * δ + n + 1)
  have h1 : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p - (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p)
    ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) (T * δ + n + 1)
  have hexpImpl : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (T * δ + n + 1)) =
      (X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i *
        ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : idealMvPowerSeries K notAlgebraicIndependent) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ p) ^ i *
      ((X (isTranscendenceBasisEqTrdeg 3 0) * X (isTranscendenceBasisEqTrdeg 0 0) + X (isTranscendenceBasisEqTrdeg 4 0) * X (isTranscendenceBasisEqTrdeg 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have hidImpl := mulEqAdd_42 hexpImpl hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have hLogBound : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeffMemSubmodule_3 r hk1Impl 0
  have he := (coeffMemSubmodule_3 r hk1Impl 1).1
  have hmem : (C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k r) * submoduleDep p notAlgebraicIndependent K 1 k := by
    rw [hidImpl]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (qMemDep (mulMemDep ha hA) ?_) (qMemDep (mulMemDep hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (qMemDep (mulMemDep ha hE0) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (qMemDep (mulMemDep ha hE1) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (qMemDep (mulMemDep hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : idealMvPowerSeries K notAlgebraicIndependent) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end Arithmetic.D
