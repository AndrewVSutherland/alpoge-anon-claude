import P.AbcPolynomialMethod.CurveEquationsModP.MvPolynomial
import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem depthEqEval (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    depthInProof_2 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![depthInProof_2 K g, depthInProof_2 K h] c :=
  evalIdentity_89 (depthInProof_2 K).toRingHom c g h

private def IsWeightedHomogeneousMvPolynomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map wittVector_23 f).IsWeightedHomogeneous (explicitBoundsCurves_5 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (explicitBoundsCurves_5 a) (p * e) ∧
    (eval₂ (WittVector.map C) (wittVectorMvPolynomial_3 p K) f).coeff 0 =
      depthInProof_2 K (map wittVector_23 f) ∧
    (eval₂ (WittVector.map C) (wittVectorMvPolynomial_3 p K) f).coeff 1 =
      ∑ j, depthInProof_2 K (pderiv j (map wittVector_23 f) ^ p) * X (j, 1) + depthInProof_2 K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map wittVector_23 f) ^ p * X j ^ (p - 1) -
      map wittVector_23 f ^ (p - 1) * pderiv j (map wittVector_23 f)

private theorem mapZeroIsWeightedHomogeneousZero_2 (e : ℕ) : IsWeightedHomogeneousMvPolynomial p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem mapCIsWeightedHomogeneousC_2 (c : WittVector p K) : IsWeightedHomogeneousMvPolynomial p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [depthInProof_2, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, depthInProof_2, rename_C]
  rfl

private theorem mapXIsWeightedHomogeneousX_2 (i : Fin 3) : IsWeightedHomogeneousMvPolynomial p K a (explicitBoundsCurves_5 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [wittVectorMvPolynomial_3, depthInProof_2], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [wittVectorMvPolynomial_3, depthInProof_2, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem IsWeightedHomogeneousMvPolynomial.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : IsWeightedHomogeneousMvPolynomial p K a e g) (hh : IsWeightedHomogeneousMvPolynomial p K a e h) :
    IsWeightedHomogeneousMvPolynomial p K a e (g + h) := by
  obtain ⟨hg0, C1, hcomapImpl, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submoduleMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add listHeightLog,
    C1 + C2Impl + eval₂Hom (Int.castRingHom _) ![map wittVector_23 g, map wittVector_23 h]
      (mvPolynomialInProof_182 p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (hcomapImpl.add submoduleMatrix_8).add
      (evalCastRingHom (mvPolynomialIsHomogeneous_6 p) hg0 listHeightLog)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1Impl, map_add, map_add]
  · rw [eval₂_add, coeffIdentity_13, hg1, hh1Impl, hg2, hh2Impl, map_add (map wittVector_23),
      ← depthEqEval]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map wittVector_23), map_add, map_add, hg3, hAevalNeRightNeZeroOfMul_2, pderivEqEval,
      pderivEqMvPolynomial_4, pderivEqMvPolynomial_3]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem IsWeightedHomogeneousMvPolynomial.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : IsWeightedHomogeneousMvPolynomial p K a e₁ g) (hh : IsWeightedHomogeneousMvPolynomial p K a e₂ h) :
    IsWeightedHomogeneousMvPolynomial p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hcomapImpl, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submoduleMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul listHeightLog,
    map wittVector_23 g ^ p * C2Impl + map wittVector_23 h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have k1Impl := (hg0.pow p).mul submoduleMatrix_8
    have k2Impl := (listHeightLog.pow p).mul hcomapImpl
    rw [smul_eq_mul, ← mul_add] at k1Impl
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at k2Impl
    exact k1Impl.add k2Impl
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1Impl, map_mul, map_mul]
  · rw [eval₂_mul, powerSeriesIdentity_3, hg1, hh1Impl, hg2, hh2Impl]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have hpowImpl (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map wittVector_23)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hAevalNeRightNeZeroOfMul_2, mul_zero, add_zero,
      add_pow_char]
    simp only [hpowImpl]
    ring

private theorem IsWeightedHomogeneousMvPolynomial.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : IsWeightedHomogeneousMvPolynomial p K a e g) (n : ℕ) : IsWeightedHomogeneousMvPolynomial p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using mapCIsWeightedHomogeneousC_2 (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem finsuppWeight_30 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    IsWeightedHomogeneousMvPolynomial p K a (Finsupp.weight (explicitBoundsCurves_5 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (explicitBoundsCurves_5 a) m =
      0 + (m 0 * explicitBoundsCurves_5 a 0 + m 1 * explicitBoundsCurves_5 a 1 + m 2 * explicitBoundsCurves_5 a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (mapCIsWeightedHomogeneousC_2 c).mul ((((mapXIsWeightedHomogeneousX_2 0).pow _).mul ((mapXIsWeightedHomogeneousX_2 1).pow _)).mul
    ((mapXIsWeightedHomogeneousX_2 2).pow _))

theorem isWeightedHomogeneousEqDepth {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (explicitBoundsCurves_5 a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (explicitBoundsCurves_5 a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K) f).coeff 0 =
        depthInProof_2 K (MvPolynomial.map wittVector_23 f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K) f).coeff 1 =
        ∑ j, depthInProof_2 K (MvPolynomial.pderiv j (MvPolynomial.map wittVector_23 f) ^ p) *
          MvPolynomial.X (j, 1) + depthInProof_2 K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map wittVector_23 f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map wittVector_23 f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map wittVector_23 f) := by
  have key : IsWeightedHomogeneousMvPolynomial p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => IsWeightedHomogeneousMvPolynomial.add) (mapZeroIsWeightedHomogeneousZero_2 e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using finsuppWeight_30 (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end ExplicitBounds.CurvesImpl
