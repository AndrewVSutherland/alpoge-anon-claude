module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mapDomainInProof_4 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) :
    ArithmeticAbelianHeightsCarrier m ≃ ArithmeticAbelianHeightsCarrier (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem mapDomainIdentity_11 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (s : ArithmeticAbelianHeightsCarrier m) :
    elimInProof_41 (mapDomainInProof_4 σ m s) = σ (elimInProof_41 s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem mapDomainEqIsRight (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (s : ArithmeticAbelianHeightsCarrier m) :
    (mapDomainInProof_4 σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem mapDomainIdentity_12 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ)
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier m) :
    elimInProof_44 (n ∘ (mapDomainInProof_4 σ m).symm) (mapDomainInProof_4 σ m s) = elimInProof_44 n s := by
  funext j
  simp [elimInProof_44, mapDomainIdentity_11, hσ]

private theorem mapDomainIdentity_9 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ)
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    matrixInProof_267 (n ∘ (mapDomainInProof_4 σ m).symm) = matrixInProof_267 n := by
  unfold matrixInProof_267
  exact (Fintype.sum_equiv (mapDomainInProof_4 σ m) _ _ fun s => by
    rw [mapDomainIdentity_12 σ hσ]).symm

private theorem mapDomainIdentity_8 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ)
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    isRightElim (n ∘ (mapDomainInProof_4 σ m).symm) = isRightElim n := by
  unfold isRightElim
  exact (Fintype.sum_equiv (mapDomainInProof_4 σ m) _ _ fun s => by
    rw [mapDomainIdentity_12 σ hσ, mapDomainEqIsRight]).symm

private theorem sumIdentity_389 (hM : 0 < M)
    {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    expElim n = expInProof_17 M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((elimInProof_41 s).1 j : ℕ) : ℤ)) * (((elimInProof_41 s).2 j : ℕ) : ℤ)) := by
  have hM0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [expElim, expInProof_17, ← Complex.exp_int_mul]
  congr 1
  simp only [elimInProof_44, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem powEqExp_6 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k) (t : ℤ) :
    φ (expInProof_17 M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, expInProof_17, Complex.exp_int_mul]

private theorem powEqAdd_16 (M k a b r d : ℕ) (t : ℤ) (hM0Impl : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem expIdentity_261 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k)
    {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    φ (expElim n) = (∏ s : ArithmeticAbelianHeightsCarrier m, expInProof_14 M k (elimInProof_41 s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, elimInProof_44 n s j *
        ((k * ((elimInProof_41 s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have hM0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [sumIdentity_389 hM, powEqExp_6 φ k hφ]
  simp only [expInProof_14, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((elimInProof_41 s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [elimInProof_44, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact powEqAdd_16 M k _ _ _ _ _ hM0Impl (Nat.mod_add_div _ _)

private theorem supportEqProd (k : ℕ)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (expInProof_14 M k) (expInProof_14 M k) x ^ m x =
      ∏ s : ArithmeticAbelianHeightsCarrier m, expInProof_14 M k (elimInProof_41 s) := by
  rw [Fintype.prod_sigma]
  simp only [elimInProof_41, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem mapDomainEquiv (g M : ℕ) (hM : 0 < M) : CoprimeExpCondition_2 g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := mapDomainInProof_4 σ m
  let E : (ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) ≃
      (ArithmeticAbelianHeightsCarrier (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have hOfInjectiveIdentity : Finite {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
      matrixInProof_267 n = A ∧ isRightElim n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
      matrixInProof_267 n = A ∧ isRightElim n = v}
  have hcoeff : matrixExpElim (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ // matrixInProof_267 n = A ∧ isRightElim n = v},
        expElim (E n.1) := by
    have key : ∀ n, (matrixInProof_267 n = A ∧ isRightElim n = v) ↔
        (matrixInProof_267 (E n) = A ∧ isRightElim (E n) = v) := fun n => by
      rw [hE, mapDomainIdentity_9 σ hσ1, mapDomainIdentity_8 σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : ArithmeticAbelianHeightsCarrier
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // matrixInProof_267 n' = A ∧
        isRightElim n' = v} => expElim n'.1).symm
  rw [hcoeff, matrixExpElim, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    supportEqProd]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [expIdentity_261 hM φ k hφ, hE, expElim]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, mapDomainIdentity_12 σ hσ1, mapDomainIdentity_11, hσ, modLt]

end Arithmetic.AbelianHeights
