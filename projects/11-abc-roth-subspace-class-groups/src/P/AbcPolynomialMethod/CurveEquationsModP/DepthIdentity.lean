import P.AbcPolynomialMethod.CurveEquationsModP.GrpOverEqMvPolynomial
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousGtAdd
import P.AbcPolynomialMethod.CurveEquationsModP.ExistsMvPolynomialArithmetic
import P.AbcPolynomialMethod.CurveEquationsModP.FEqIsHomogeneous

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem mvPolynomialRename {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hNeInProof
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact hNeInProof (by rw [← hu, finsuppIdentity_6]; exact h hu0)

private theorem depthGt_2 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (explicitBoundsCurves_5 a j : ℤ)) e) :
    (depthInProof_2 K h).IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) e := by
  have hw : (fun v => (explicitBoundsCurves_6 a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (explicitBoundsCurves_5 a j : ℤ) := by
    funext j
    simp [explicitBoundsCurves_6]
  exact mvPolynomialRename (hw ▸ hh)

private theorem mvPolynomialEqDepth (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (depthInProof_2 K h) =
      depthInProof_2 K (MvPolynomial.pderiv i h) := by
  unfold depthInProof_2
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem mvPolynomialEqZero_101 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (depthInProof_2 K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [depthInProof_2]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [depthInProof_2, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem depthIdentity_7 (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    derivationMvPolynomial_3 p K (depthInProof_2 K h) = depthInProof_2 K (MvPolynomial.pderiv 1 h) := by
  rw [mvPolynomialIdentity_130, mvPolynomialEqDepth, mvPolynomialEqZero_101, mul_zero, sub_zero]

private theorem depthIdentity_4 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (hMvPolynomialIdentity_5 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    derivationMvPolynomial_3 p K (∑ j, depthInProof_2 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      depthInProof_2 K C0) = -(depthInProof_2 K f ^ (p - 1) * derivationMvPolynomial_3 p K (depthInProof_2 K f)) := by
  have hpowImpl (u : mvPolynomialInProof_148 K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [depthIdentity_7, mvPolynomialIdentity_130]
  simp only [map_add, Derivation.leibniz, mvPolynomialEqDepth, mvPolynomialEqZero_101, hMvPolynomialIdentity_5,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, hpowImpl]
  simp [depthInProof_2]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem derivativeEqZero_12 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  laurentSeriesEqZero hG hi

private theorem mvPolynomialIdentity_341 {φ : Arithmetic.D.subringInProof_4 K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (finsuppEqAdd_2 d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem evalIdentity_495 {H : (Arithmetic.D.subringInProof_4 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [mvPolynomialIdentity_341 hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem evalRingHomEqMvPolynomial_3 (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem evalEqMvPolynomial_24 (Δ : Arithmetic.D.subringInProof_4 K) (t0 : K) : (mvPolynomialAeval_11 Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHomEqMvPolynomial_3 t0) Δ

private theorem evalIdentity_387 (H : (Arithmetic.D.subringInProof_4 K)[X]) (t0 s0 : K) :
    evalInProof_6 (mvPolynomialPolynomial_5 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [evalInProof_6, mvPolynomialPolynomial_5, eval_map, ← coe_evalRingHom, hom_eval₂, evalRingHomEqMvPolynomial_3,
    coe_evalRingHom, eval_C]

private theorem mvPolynomialEqEval_30 (ξ : Fin 3 × Fin 2 → K) (H : (Arithmetic.D.subringInProof_4 K)[X]) :
    MvPolynomial.eval ξ (depthInProof_2 K (mvPolynomialInProof_161 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [depthInProof_2, MvPolynomial.eval_rename, mvPolynomialInProof_161, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem mvPolynomialEqZero_72 (c : Arithmetic.D.subringInProof_4 K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem mvPolynomialIdentity_634 (H : (Arithmetic.D.subringInProof_4 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvPolynomialInProof_161 H) = mvPolynomialInProof_161 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvPolynomialInProof_161, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvPolynomialInProof_161, mvPolynomialInProof_161, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialEqZero_72, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem depthIdentity_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : RedAlgebraMapTagRedData p K a N EvalBallCondition C0)
    (hw : (mvPolynomialInProof_161 EvalBallCondition).IsWeightedHomogeneous (explicitBoundsCurves_5 a) (a * N))
    (hA : OneLeTwoLeMonicAdjoinRootData p a N (mvPolynomialPolynomial_5 (EvalBallCondition.map (MvPolynomial.map wittVector_23))) b
      (mvPolynomialAeval_15 C0)
      (mvPolynomialAeval_11 (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23)) (derivative
        (EvalBallCondition.map (MvPolynomial.map wittVector_23))))))
    (hΔ : (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23)) (derivative (EvalBallCondition.map
      (MvPolynomial.map wittVector_23)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    derivationMvPolynomial_3 p K (mvPolynomialEval_16 p K EvalBallCondition 1) = -(depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
      (MvPolynomial.map wittVector_23))) ^ (p - 1) *
      derivationMvPolynomial_3 p K (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map (MvPolynomial.map wittVector_23))))) ∧
    (derivationMvPolynomial_3 p K (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
      (MvPolynomial.map wittVector_23))))).IsWeightedHomogeneous
      (explicitBoundsCurves_6 a p) (a * (N - 1)) ∧
    (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
      (MvPolynomial.map wittVector_23)))).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (a * N) ∧
    (mvPolynomialEval_16 p K EvalBallCondition 1).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
      (MvPolynomial.map wittVector_23)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic.D.finrankBound (EvalBallCondition.map
        (MvPolynomial.map wittVector_23)) (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23))))
          ≠ 0 →
      evalInProof_6 (mvPolynomialPolynomial_5 (EvalBallCondition.map (MvPolynomial.map wittVector_23))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvPolynomialAeval_11 (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23)) (derivative
        (EvalBallCondition.map (MvPolynomial.map wittVector_23))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (derivationMvPolynomial_3 p K (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
        (MvPolynomial.map wittVector_23))))) ≠ 0) := by
  set G := EvalBallCondition.map (MvPolynomial.map wittVector_23)
  obtain ⟨_, _, _, hD⟩ := hL.lamArithmetic
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.wittVector_56
  have hnatImpl := mvPolynomialIdentity_95 (wittVector_23 (p := p) (K := K)) EvalBallCondition
  have hf : (MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition)).IsWeightedHomogeneous
      (fun j => (explicitBoundsCurves_5 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneousIff _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hW1Impl : mvPolynomialEval_16 p K EvalBallCondition 1 = ∑ j, depthInProof_2 K (MvPolynomial.pderiv j
      (MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition)) ^ p) * MvPolynomial.X (j, 1) +
      depthInProof_2 K C0 := hL.mvPolynomialEval_18
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hnatImpl, hW1Impl]
    exact depthIdentity_4 p _ C0 hL.hMvPolynomialIdentity_2
  · rw [← hnatImpl, depthIdentity_7, ← isWeightedHomogeneousIff]
    convert depthGt_2 (p := p) (pderivGtSingle hf 1) using 1
    simp [explicitBoundsCurves_5, Nat.cast_sub hN]
    ring
  · rw [← hnatImpl, ← isWeightedHomogeneousIff]
    exact depthGt_2 hf
  · rw [hW1Impl, ← isWeightedHomogeneousIff]
    refine (sumMemIsWeightedHomogeneous _ _ fun j _ => ?_).add
      (depthGt_2 ((isWeightedHomogeneousIff _ _ _).2
        hL.isWeightedHomogeneousElimInr))
    convert (depthGt_2 (p := p)
      ((pderivGtSingle hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (explicitBoundsCurves_6 a p v : ℤ)) (j, 1))
      using 1
    simp [explicitBoundsCurves_6]
    ring
  · intro h0 hx hMvPolynomialEqBy_7
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have rangeConst : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hiN : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i hiN, Nat.mul_le_mul_left a hiN⟩
    have hComputableGt : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivativeCoeff_2 hG i,
        not_lt.1 fun h => hi (laurentSeriesEqZero hG h)⟩
    have hat : evalInProof_6 (mvPolynomialPolynomial_5 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvPolynomialEqEval_30, hy, evalIdentity_495 rangeConst hx] at h0
      rw [evalIdentity_387]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvPolynomialAeval_11 (Arithmetic.D.finrankBound G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [evalEqMvPolynomial_24]
      rw [mvPolynomialIdentity_341 hΔ hx] at hMvPolynomialEqBy_7
      exact right_ne_zero_of_mul hMvPolynomialEqBy_7
    refine ⟨hat, hd, ?_⟩
    rw [depthIdentity_7, mvPolynomialIdentity_634, mvPolynomialEqEval_30, hy,
      evalIdentity_495 hComputableGt hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← evalIdentity_387, mvPolynomialPolynomial_5, ← derivative_map, ← mvPolynomialPolynomial_5]
    obtain ⟨q, hq⟩ := hA.hGDvdDerivative
    have hE := congrArg (fun u : K[X][X] => evalInProof_6 u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [evalInProof_6, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ExplicitBounds.CurvesImpl
