import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition
import P.AbcPolynomialMethod.CurveHouseBounds.MvPolynomialAeval

noncomputable section

namespace ExplicitBounds.CurvesImpl

open Polynomial ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section
variable {K : Type} [Field K]

theorem fIdentity_21 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem mvPolynomialIdentity_278 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvPolynomialEqAevalIdentity {a e : ℕ} {u : K[X][X]} (hu : ArithmeticDeductionCondition a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvPolynomialInProof_187 a e u) =
      ξ (0, 0) ^ e * evalInProof_6 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [evalInProof_6, eval_eq_sum (p := u), sum_def, eval_finsetSum, mvPolynomialInProof_187, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem isWeightedHomogeneous_8 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : ArithmeticDeductionCondition a e u) :
    (mvPolynomialInProof_187 a e u).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) e := by
  rw [mvPolynomialInProof_187, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (explicitBoundsCurves_6 a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (explicitBoundsCurves_6 a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [explicitBoundsCurves_6, explicitBoundsCurves_5]
  simp
  have := Nat.mul_comm i a
  omega

theorem mvPolynomialDivisibility {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : ArithmeticDeductionCondition a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : mvPolynomialInProof_148 K) ^ m ∣ mvPolynomialInProof_187 a e u := by
  rw [mvPolynomialInProof_187, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem mvPolynomialIdentity_428 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    evalInProof_6 (mvPolynomialAeval_15 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_15, evalInProof_6]
  | add f g hf hg => simp only [mvPolynomialAeval_15, map_add, evalInProof_6, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_15, map_mul, evalInProof_6, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem evalEqMvPolynomial_3 (c : subringInProof_4 K) (t0 : K) :
    (mvPolynomialAeval_11 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_11]
  | add f g hf hg => simp only [mvPolynomialAeval_11, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_11, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvPolynomialEqDerivative_2 (c : subringInProof_4 K) : mvPolynomialAeval_11 (MvPolynomial.pderiv 1 c) = derivative
    (mvPolynomialAeval_11 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_11]
  | add f g hf hg => simp only [mvPolynomialAeval_11, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_11, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem coeffEqDerivative (u : K[X][X]) (n : ℕ) : (sumMonomial u).coeff n = derivative (u.coeff n) := by
  rw [sumMonomial, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeffEqMvPolynomial_14 (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) :
    (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [Arithmetic.D.natDegreeBound, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem polynomialCoeffMapEq (G : (subringInProof_4 K)[X]) : CurvesImpl.mvPolynomialPolynomial_5 (natDegreeBound 1 G) = sumMonomial (CurvesImpl.mvPolynomialPolynomial_5 G) := by
  ext1 n
  rw [coeffEqDerivative, CurvesImpl.mvPolynomialPolynomial_5, CurvesImpl.mvPolynomialPolynomial_5, coeff_map, coeff_map,
      coeffEqMvPolynomial_14]
  exact mvPolynomialEqDerivative_2 _

theorem derivativeIdentity_3 (G : (subringInProof_4 K)[X]) : CurvesImpl.mvPolynomialPolynomial_5 (derivative G) = derivative
    (CurvesImpl.mvPolynomialPolynomial_5 G) :=
  (derivative_map G _).symm

private theorem mvPolynomialRename {a d : ℕ} {c : subringInProof_4 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (explicitBoundsCurves_5 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • explicitBoundsCurves_5 a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [explicitBoundsCurves_5]

def CoeffIsHomogeneousCondition_2 (a w : ℕ) (H : (subringInProof_4 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem CoeffIsHomogeneousCondition_2.addLeTotalDegree {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem isWeightedHomogeneous_3 {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) :
    (mvPolynomialInProof_161 H).IsWeightedHomogeneous (explicitBoundsCurves_5 a) w := by
  rw [mvPolynomialInProof_161, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.addLeTotalDegree hi
  convert (mvPolynomialRename (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (explicitBoundsCurves_5 a) (1 : Fin 3)).pow i) using 1
  simp [explicitBoundsCurves_5]
  have := Nat.mul_comm i a
  omega

theorem mvPolynomialEqCurves {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (depthInProof_2 K (mvPolynomialInProof_161 H)) =
      ξ (0, 0) ^ w * evalInProof_6 (CurvesImpl.mvPolynomialPolynomial_5 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [depthInProof_2, MvPolynomial.eval_rename, mvPolynomialInProof_161, hom_eval₂, eval₂_eq_sum, sum_def,
      evalInProof_6, CurvesImpl.mvPolynomialPolynomial_5,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.addLeTotalDegree hi
  have hptImpl : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have hscImpl := mvPolynomialIdentity_278 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [hptImpl] at hscImpl
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := evalEqMvPolynomial_3 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvPolynomialAeval_11] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, hscImpl, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem CoeffIsHomogeneousCondition_2.derivPowerSeries {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) :
    CoeffIsHomogeneousCondition_2 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem CoeffIsHomogeneousCondition_2.pderivLtOrGe {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) :
    CoeffIsHomogeneousCondition_2 a (w - 1) (natDegreeBound 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeffEqMvPolynomial_14, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [coeffEqMvPolynomial_14]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem addIdentity_367 (G H : (subringInProof_4 K)[X]) : mvPolynomialInProof_161 (G + H) = mvPolynomialInProof_161 G +
    mvPolynomialInProof_161 H :=
  eval₂_add _ _

theorem mvPolynomialEqDerivative (H : (subringInProof_4 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvPolynomialInProof_161 H) = mvPolynomialInProof_161 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, addIdentity_367, addIdentity_367, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [mvPolynomialInProof_161, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem mvPolynomialIdentity_105 (H : (subringInProof_4 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvPolynomialInProof_161 H) = mvPolynomialInProof_161 (natDegreeBound 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have haddImpl : natDegreeBound 1 (p + q) = natDegreeBound 1 p + natDegreeBound 1 q := by
      ext1 n
      simp only [coeffEqMvPolynomial_14, coeff_add, map_add]
    rw [haddImpl, addIdentity_367, addIdentity_367, map_add, hp, hq]
  | monomial n c =>
    have hmonImpl : natDegreeBound 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [coeffEqMvPolynomial_14, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [hmonImpl]
    simp only [mvPolynomialInProof_161, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem mvPolynomialIdentity_117 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_161 G) = mvPolynomialInProof_161 (G.map (MvPolynomial.map f)) := by
  rw [mvPolynomialInProof_161, mvPolynomialInProof_161, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvPolynomialIdentity_47 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (explicitBoundsCurves_5 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, depthInProof_2 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + depthInProof_2 K C0) -
      depthInProof_2 K (MvPolynomial.pderiv 1 W) ^ p * mvPolynomialInProof_433 p a - depthInProof_2 K (MvPolynomial.pderiv 2
          W) ^ p * mvPolynomialInProof_363 p -
      MvPolynomial.X (0, 0) ^ p * depthInProof_2 K C0 = (e : mvPolynomialInProof_148 K) * MvPolynomial.X (0, 1) *
          depthInProof_2 K W ^ p := by
  have hnatImpl (n : ℕ) : (n : mvPolynomialInProof_148 K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (depthInProof_2 K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, explicitBoundsCurves_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, depthInProof_2, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hnatImpl] at hP
  simp only [map_pow, Fin.sum_univ_three, mvPolynomialInProof_433, mvPolynomialInProof_363, depthInProof_2]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem derivationIdentity_45 (u v : K[X][X]) (t0 s0 : K) :
    evalInProof_6 (u - v) t0 s0 = evalInProof_6 u t0 s0 - evalInProof_6 v t0 s0 := by
  simp [evalInProof_6]

theorem derivationIdentity_12 (u v : K[X][X]) (t0 s0 : K) :
    evalInProof_6 (u * v) t0 s0 = evalInProof_6 u t0 s0 * evalInProof_6 v t0 s0 := by
  simp [evalInProof_6]

theorem derivationIdentity_35 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : evalInProof_6 (u ^ n) t0 s0 = evalInProof_6 u t0 s0 ^
    n := by
  simp [evalInProof_6]

theorem derivationEqMvPolynomial (h : K[X]) (t0 s0 : K) : evalInProof_6 (C h) t0 s0 = h.eval t0 := by
  simp [evalInProof_6]

theorem mvPolynomialEqPow_7 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (explicitBoundsCurves_5 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (depthInProof_2 K F) =
      ξ (0, 0) ^ e * evalInProof_6 (mvPolynomialAeval_15 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have hptImpl : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ explicitBoundsCurves_5 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [explicitBoundsCurves_5, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [mvPolynomialIdentity_428, depthInProof_2, MvPolynomial.eval_rename, hptImpl, mvPolynomialIdentity_278 hF]

theorem mvPolynomialEqEval_20 {d : ℕ} {r : subringInProof_4 K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvPolynomialAeval_11 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have hptImpl : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [depthInProof_2, MvPolynomial.eval_rename, MvPolynomial.eval_rename, evalEqMvPolynomial_3, hptImpl,
      mvPolynomialIdentity_278 hr]

end

end ExplicitBounds.CurvesImpl
