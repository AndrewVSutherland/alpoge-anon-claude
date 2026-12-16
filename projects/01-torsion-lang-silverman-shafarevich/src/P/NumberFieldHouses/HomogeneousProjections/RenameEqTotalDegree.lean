import P.NumberFieldHouses.HomogeneousProjections.CastNeZeroOut
import P.NumberFieldHouses.HomogeneousProjections.OutPrime
import P.NumberFieldHouses.HomogeneousProjections.MvPolynomialIsHomogeneous

noncomputable section
namespace Arithmetic.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem mvPolynomialRename {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hNeInProof
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact hNeInProof (by rw [← hu, finsuppIdentity_6]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem injectiveGt_33 : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem isWeightedHomogeneousGt {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (submoduleExpSym a j : ℤ)) e) :
    (mvPolynomialInProof_77 K h).IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) e :=
  mvPolynomialRename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [mvPolynomialEval])

theorem mvPolynomialIdentity_609 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (mvPolynomialInProof_77 K h) = mvPolynomialInProof_77 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename injectiveGt_33 i h

theorem mvPolynomialEqZero_111 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (mvPolynomialInProof_77 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (mvPolynomialInProof_77 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [mvPolynomialInProof_77]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [mvPolynomialInProof_77, MvPolynomial.pderiv_X]

theorem mvPolynomialEqZero_42 (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : MatrixDetCondition K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem mvPolynomialIdentity_242 (p : ℕ) (h : MvPolynomial (Fin 3) K) : derivationInProof_12 p K (mvPolynomialInProof_77 K h) = mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 h) := by
  rw [mvPolynomialIdentity_134, mvPolynomialIdentity_609, mvPolynomialEqZero_111, mul_zero, sub_zero]

theorem mvPolynomialEqPow_4 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (hMvPolynomialIdentity_5 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    derivationInProof_12 p K (∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0) =
      -(mvPolynomialInProof_77 K f ^ (p - 1) * derivationInProof_12 p K (mvPolynomialInProof_77 K f)) := by
  rw [mvPolynomialIdentity_242, mvPolynomialIdentity_134]
  simp only [map_add, Derivation.leibniz, mvPolynomialIdentity_609, mvPolynomialEqZero_111, hMvPolynomialIdentity_5, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, mvPolynomialEqZero_42]
  simp [mvPolynomialInProof_77]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem derivativeCoeff_3 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : subringInProof_4 K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem laurentSeriesEqZero_2 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem mvPolynomialIdentity_386 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (finsuppEqAdd_2 d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem evalIdentity_374 {H : (subringInProof_4 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mvPolynomialIdentity_386 hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem polynomialEqMvPolynomial_12 (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem evalEqMvPolynomial_3 (Δ : subringInProof_4 K) (t0 : K) : (mvPolynomialAeval_8 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (polynomialEqMvPolynomial_12 t0) Δ

theorem evalIdentity_379 (H : (subringInProof_4 K)[X]) (t0 s0 : K) :
    aevalIdentity_25 (aevalNeZero H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [aevalIdentity_25, aevalNeZero, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    polynomialEqMvPolynomial_12, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem mvPolynomialEqEval_23 (ξ : Fin 3 × Fin 2 → K) (H : (subringInProof_4 K)[X]) :
    MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_175 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [mvPolynomialInProof_77, MvPolynomial.eval_rename, mvPolynomialInProof_175, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem mvPolynomialEqZero_106 (c : subringInProof_4 K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem mvPolynomialEqDerivative_7 (H : (subringInProof_4 K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (mvPolynomialInProof_175 H) = mvPolynomialInProof_175 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvPolynomialInProof_175, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvPolynomialInProof_175, mvPolynomialInProof_175, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialEqZero_106, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem renameEqTotalDegree : PrimeCharPCondition_18 := by
  intro p _ K _ _ a N EvalBallCondition C0 b ξ liftInProof_39 hhom haffine hMvPolynomialAlgebraMap
  obtain ⟨α, β, lam, hD⟩ := liftInProof_39.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hnatImpl := mvPolynomialIdentity_171 (isReducedIdeal (p := p) (K := K)) EvalBallCondition
  have hf : (MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition)).IsWeightedHomogeneous (fun j => (submoduleExpSym a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneousIff _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hMvPolynomialIdentity_133 : mvPolynomialEval_5 p K EvalBallCondition 1 = ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition)) ^ p) *
      MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0 := liftInProof_39.w1Impl
  have h1 : (submoduleExpSym a 1 : ℤ) = a := by simp [submoduleExpSym]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hnatImpl, hMvPolynomialIdentity_133]
    exact mvPolynomialEqPow_4 p _ C0 liftInProof_39.modularFormDiscriminant_2
  · rw [← hnatImpl, mvPolynomialIdentity_242, ← isWeightedHomogeneousIff]
    have h := isWeightedHomogeneousGt (p := p) (pderivGtSingle hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← hnatImpl, ← isWeightedHomogeneousIff]
    exact isWeightedHomogeneousGt hf
  · rw [hMvPolynomialIdentity_133, ← isWeightedHomogeneousIff]
    refine MvPolynomial.IsWeightedHomogeneous.add (sumMemIsWeightedHomogeneous _ _ fun j _ => ?_) ?_
    · have h := (isWeightedHomogeneousGt (p := p) ((pderivGtSingle hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (mvPolynomialEval a p v : ℤ)) (j, 1))
      convert h using 1
      simp [mvPolynomialEval]
      ring
    · exact isWeightedHomogeneousGt ((isWeightedHomogeneousIff _ _ _).2 liftInProof_39.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have rangeConst : ∀ i, (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)).coeff i ≠ 0 →
        ((EvalBallCondition.map (MvPolynomial.map isReducedIdeal)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hiN : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a hiN⟩
      rw [← Nat.mul_sub]
      exact hG.hom i hiN
    have hComputableGt : ∀ i, (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))).coeff i ≠ 0 →
        ((derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivativeCoeff_3 hG i, not_lt.1 fun h => hi (laurentSeriesEqZero_2 hG i h)⟩
    have hat : aevalIdentity_25 (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvPolynomialEqEval_23, hy, evalIdentity_374 rangeConst hx] at h0
      rw [evalIdentity_379]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [evalEqMvPolynomial_3]
      rw [mvPolynomialIdentity_386 hMvPolynomialAlgebraMap hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [mvPolynomialIdentity_242, mvPolynomialEqDerivative_7, mvPolynomialEqEval_23, hy, evalIdentity_374 hComputableGt hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← evalIdentity_379, aevalNeZero, ← Polynomial.derivative_map, ← aevalNeZero]
    obtain ⟨q, hq⟩ := haffine.hb
    have hE := congrArg (fun u : K[X][X] => aevalIdentity_25 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [aevalIdentity_25, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end Arithmetic.D
