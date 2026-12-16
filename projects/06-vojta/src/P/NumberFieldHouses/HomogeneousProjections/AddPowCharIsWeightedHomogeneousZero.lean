import P.NumberFieldHouses.HomogeneousProjections.WittStructureIntWittAdd

noncomputable section
namespace Arithmetic.IntegralPoints.SupportMonomialCondition
open MvPolynomial
open Arithmetic.D (isReducedIdeal wittVector mvPolynomialInProof_77)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def MvPolynomialIsWeightedHomogeneous_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map isReducedIdeal f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) f).coeff 0 = mvPolynomialInProof_77 K (MvPolynomial.map isReducedIdeal f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) f).coeff 1 =
      ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f) ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map isReducedIdeal f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f)

omit [CharP K p] in
theorem mapZeroIsWeightedHomogeneousZero (e : ℕ) : MvPolynomialIsWeightedHomogeneous_8 p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem mapCIsWeightedHomogeneousC (c : WittVector p K) : MvPolynomialIsWeightedHomogeneous_8 p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvPolynomialInProof_77, rename_C]
    rfl
  · simp [mvPolynomialInProof_77, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem mapXIsWeightedHomogeneousX (i : Fin 3) : MvPolynomialIsWeightedHomogeneous_8 p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [wittVector, mvPolynomialInProof_77]
  · fin_cases i <;> simp [wittVector, mvPolynomialInProof_77, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem MvPolynomialIsWeightedHomogeneous_8.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : MvPolynomialIsWeightedHomogeneous_8 p K ω e g)
    (hh : MvPolynomialIsWeightedHomogeneous_8 p K ω e h) : MvPolynomialIsWeightedHomogeneous_8 p K ω e (g + h) := by
  obtain ⟨hg0, C1, hcomapImpl, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submoduleMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add listHeightLog,
    C1 + C2Impl + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map isReducedIdeal g, MvPolynomial.map isReducedIdeal h]
      (D.mvPolynomialInProof_182 p), ?_, ?_, ?_, ?_⟩
  · exact (hcomapImpl.add submoduleMatrix_8).add (D.evalCastRingHom (D.mvPolynomialIsHomogeneous_6 p) hg0 listHeightLog)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1Impl, map_add, map_add]
  · rw [eval₂_add, D.coeffIdentity_13, hg1, hh1Impl, hg2, hh2Impl, map_add (MvPolynomial.map isReducedIdeal), ← D.evalIdentity_165]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map isReducedIdeal), map_add, map_add, hg3, hAevalNeRightNeZeroOfMul_2, D.pderivEqEval,
      D.pderivEqMvPolynomial_4, D.pderivEqMvPolynomial_3]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem MvPolynomialIsWeightedHomogeneous_8.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : MvPolynomialIsWeightedHomogeneous_8 p K ω e₁ g)
    (hh : MvPolynomialIsWeightedHomogeneous_8 p K ω e₂ h) : MvPolynomialIsWeightedHomogeneous_8 p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hcomapImpl, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submoduleMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul listHeightLog,
    MvPolynomial.map isReducedIdeal g ^ p * C2Impl + MvPolynomial.map isReducedIdeal h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have k1Impl := (hg0.pow p).mul submoduleMatrix_8
    have k2Impl := (listHeightLog.pow p).mul hcomapImpl
    have w1Impl : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w2Impl : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w1Impl] at k1Impl
    rw [w2Impl] at k2Impl
    exact k1Impl.add k2Impl
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1Impl, map_mul, map_mul]
  · rw [eval₂_mul, D.powerSeriesIdentity_3, hg1, hh1Impl, hg2, hh2Impl]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map isReducedIdeal)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hAevalNeRightNeZeroOfMul_2, mul_zero, add_zero]
    rw [add_pow_char]
    have hpowImpl : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [hpowImpl]
    ring

theorem MvPolynomialIsWeightedHomogeneous_8.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : MvPolynomialIsWeightedHomogeneous_8 p K ω e g) (n : ℕ) :
    MvPolynomialIsWeightedHomogeneous_8 p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using mapCIsWeightedHomogeneousC (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem finsuppWeight_18 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    MvPolynomialIsWeightedHomogeneous_8 p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (mapCIsWeightedHomogeneousC c).mul ((((mapXIsWeightedHomogeneousX 0).pow _).mul ((mapXIsWeightedHomogeneousX 1).pow _)).mul ((mapXIsWeightedHomogeneousX 2).pow _))

theorem asSumSumInduction_2 {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : MvPolynomialIsWeightedHomogeneous_8 p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (MvPolynomialIsWeightedHomogeneous_8 p K ω e) (fun _ _ h1 h2 => h1.add h2) (mapZeroIsWeightedHomogeneousZero e) ?_
  intro m hm
  have hm' := finsuppWeight_18 (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end Arithmetic.IntegralPoints.SupportMonomialCondition
