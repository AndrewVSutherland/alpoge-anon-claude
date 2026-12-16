import P.NumberFieldHouses.HomogeneousProjections.Lift

noncomputable section
namespace Arithmetic.D
open Polynomial

section
variable {K : Type} [Field K]

theorem fIdentity_21 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem mvPolynomialIdentity_278 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvPolynomialEqAevalIdentity {a e : ℕ} {u : K[X][X]} (hu : submoduleInProof_3 a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (sumMvPolynomial_2 a e u) =
      ξ (0, 0) ^ e * aevalIdentity_25 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [aevalIdentity_25, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, sumMvPolynomial_2, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem isWeightedHomogeneous_8 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : submoduleInProof_3 a e u) :
    (sumMvPolynomial_2 a e u).IsWeightedHomogeneous (mvPolynomialEval a p) e := by
  rw [sumMvPolynomial_2, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : MatrixDetCondition K) ^ k).IsWeightedHomogeneous (mvPolynomialEval a p) (k * mvPolynomialEval a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (mvPolynomialEval a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (mvPolynomialEval a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [mvPolynomialEval, submoduleExpSym]
  have := Nat.mul_comm i a
  omega

theorem mvPolynomialDivisibility {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : MatrixDetCondition K) ^ m ∣ sumMvPolynomial_2 a e u := by
  rw [sumMvPolynomial_2, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem aevalIdentityEqMvPolynomial_5 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    aevalIdentity_25 (mvPolynomialAeval_18 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_18, aevalIdentity_25]
  | add f g hf hg => simp only [mvPolynomialAeval_18, map_add, aevalIdentity_25, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_18, map_mul, aevalIdentity_25, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem evalEqMvPolynomial_3 (c : subringInProof_4 K) (t0 : K) : (mvPolynomialAeval_8 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_8]
  | add f g hf hg => simp only [mvPolynomialAeval_8, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_8, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem mvPolynomialEqDerivative_2 (c : subringInProof_4 K) : mvPolynomialAeval_8 (MvPolynomial.pderiv 1 c) = derivative (mvPolynomialAeval_8 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_8]
  | add f g hf hg => simp only [mvPolynomialAeval_8, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvPolynomialAeval_8, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem coeffEqDerivative (u : K[X][X]) (n : ℕ) : (vandermondeGtDet u).coeff n = derivative (u.coeff n) := by
  rw [vandermondeGtDet, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) : (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [natDegreeBound, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem polynomialCoeffMapEq (G : (subringInProof_4 K)[X]) : aevalNeZero (natDegreeBound 1 G) = vandermondeGtDet (aevalNeZero G) := by
  ext1 n
  rw [coeffEqDerivative, aevalNeZero, aevalNeZero, Polynomial.coeff_map, Polynomial.coeff_map, coeffEqMvPolynomial_2]
  exact mvPolynomialEqDerivative_2 _

theorem derivativeIdentity_3 (G : (subringInProof_4 K)[X]) : aevalNeZero (derivative G) = derivative (aevalNeZero G) :=
  (Polynomial.derivative_map G _).symm

private theorem mvPolynomialRename_6 {a d : ℕ} {c : subringInProof_4 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (submoduleExpSym a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • submoduleExpSym a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [submoduleExpSym]

def CoeffIsHomogeneousCondition_2 (a w : ℕ) (H : (subringInProof_4 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem isWeightedHomogeneous_3 {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) :
    (mvPolynomialInProof_175 H).IsWeightedHomogeneous (submoduleExpSym a) w := by
  rw [mvPolynomialInProof_175, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (mvPolynomialRename_6 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (submoduleExpSym a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [submoduleExpSym]
  have := Nat.mul_comm i a
  omega

theorem mvPolynomialEqAevalIdentity_5 {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_175 H)) =
      ξ (0, 0) ^ w * aevalIdentity_25 (aevalNeZero H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [mvPolynomialInProof_77, MvPolynomial.eval_rename, mvPolynomialInProof_175, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    aevalIdentity_25, aevalNeZero, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have hptImpl : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have hscImpl := mvPolynomialIdentity_278 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [hptImpl] at hscImpl
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := evalEqMvPolynomial_3 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvPolynomialAeval_8] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, hscImpl, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem CoeffIsHomogeneousCondition_2.derivPowerSeries {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) :
    CoeffIsHomogeneousCondition_2 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem CoeffIsHomogeneousCondition_2.natDegreeBound {a w : ℕ} {H : (subringInProof_4 K)[X]} (hH : CoeffIsHomogeneousCondition_2 a w H) : CoeffIsHomogeneousCondition_2 a (w - 1) (natDegreeBound 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeffEqMvPolynomial_2]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [coeffEqMvPolynomial_2]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem addIdentity_367 (G H : (subringInProof_4 K)[X]) : mvPolynomialInProof_175 (G + H) = mvPolynomialInProof_175 G + mvPolynomialInProof_175 H := Polynomial.eval₂_add _ _

theorem mvPolynomialEqDerivative (H : (subringInProof_4 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvPolynomialInProof_175 H) = mvPolynomialInProof_175 (derivative H) := by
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
    simp only [mvPolynomialInProof_175, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem mvPolynomialIdentity_105 (H : (subringInProof_4 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvPolynomialInProof_175 H) = mvPolynomialInProof_175 (natDegreeBound 1 H) := by
  have haddImpl : ∀ p q : (subringInProof_4 K)[X], natDegreeBound 1 (p + q) = natDegreeBound 1 p + natDegreeBound 1 q := fun p q => by
    ext1 n
    simp only [coeffEqMvPolynomial_2, Polynomial.coeff_add, map_add]
  have hmonImpl : ∀ (n : ℕ) (c : subringInProof_4 K), natDegreeBound 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [coeffEqMvPolynomial_2, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [haddImpl, addIdentity_367, addIdentity_367, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [hmonImpl]
    simp only [mvPolynomialInProof_175, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem mvPolynomialIdentity_117 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_175 G) = mvPolynomialInProof_175 (G.map (MvPolynomial.map f)) := by
  rw [mvPolynomialInProof_175, mvPolynomialInProof_175, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvPolynomialIdentity_47 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (submoduleExpSym a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0) -
      mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 W) ^ p * mvPolynomialRangeCast p a - mvPolynomialInProof_77 K (MvPolynomial.pderiv 2 W) ^ p * LieCastCondition p -
      MvPolynomial.X (0, 0) ^ p * mvPolynomialInProof_77 K C0 = (e : MatrixDetCondition K) * MvPolynomial.X (0, 1) * mvPolynomialInProof_77 K W ^ p := by
  have hnatImpl : ∀ n : ℕ, ((n : MatrixDetCondition K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hE0 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, submoduleExpSym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at hE0
  have hE := congrArg (mvPolynomialInProof_77 K) hE0
  simp only [map_add, map_mul, map_natCast, mvPolynomialInProof_77, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hnatImpl] at hP
  simp only [map_pow, Fin.sum_univ_three, mvPolynomialRangeCast, LieCastCondition, mvPolynomialInProof_77]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem aevalIdentityIdentity_64 (u v : K[X][X]) (t0 s0 : K) : aevalIdentity_25 (u - v) t0 s0 = aevalIdentity_25 u t0 s0 - aevalIdentity_25 v t0 s0 := by simp [aevalIdentity_25]

theorem aevalIdentityIdentity_89 (u v : K[X][X]) (t0 s0 : K) : aevalIdentity_25 (u * v) t0 s0 = aevalIdentity_25 u t0 s0 * aevalIdentity_25 v t0 s0 := by simp [aevalIdentity_25]

theorem aevalIdentityIdentity_81 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : aevalIdentity_25 (u ^ n) t0 s0 = aevalIdentity_25 u t0 s0 ^ n := by simp [aevalIdentity_25]

theorem aevalIdentityEqEval (h : K[X]) (t0 s0 : K) : aevalIdentity_25 (C h) t0 s0 = h.eval t0 := by simp [aevalIdentity_25]

theorem mvPolynomialEqAevalIdentity_4 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (submoduleExpSym a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvPolynomialInProof_77 K F) =
      ξ (0, 0) ^ e * aevalIdentity_25 (mvPolynomialAeval_18 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have hptImpl : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ submoduleExpSym a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [submoduleExpSym, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [aevalIdentityEqMvPolynomial_5, mvPolynomialInProof_77, MvPolynomial.eval_rename, hptImpl, mvPolynomialIdentity_278 hF]

theorem mvPolynomialEqEval_19 {d : ℕ} {r : subringInProof_4 K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvPolynomialAeval_8 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have hptImpl : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [mvPolynomialInProof_77, MvPolynomial.eval_rename, MvPolynomial.eval_rename, evalEqMvPolynomial_3, hptImpl, mvPolynomialIdentity_278 hr]

end

end Arithmetic.D
