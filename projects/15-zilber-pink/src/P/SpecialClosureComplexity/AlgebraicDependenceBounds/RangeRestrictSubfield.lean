import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubfieldIntermediateFieldCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ProveClosedDistanceConstraints

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.X
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

section
variable {a b : ℝ} {n m : ℕ}
def ExpCastNonnegCondition (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem ExpCastNonnegCondition.subringLinearMap (h : (n : ℝ) ≤ a) : ExpCastNonnegCondition a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem ExpCastNonnegCondition.le (h : ExpCastNonnegCondition a n) (l : m ≤ n) : ExpCastNonnegCondition a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem ExpCastNonnegCondition.mul (h : ExpCastNonnegCondition a n) (h' : ExpCastNonnegCondition b m) : ExpCastNonnegCondition (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem ExpCastNonnegCondition.pow (h : ExpCastNonnegCondition a n) (u : (m : ℝ) ≤ b) : ExpCastNonnegCondition (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem ExpCastNonnegCondition.add (h : ExpCastNonnegCondition a n) (h' : ExpCastNonnegCondition b m) : ExpCastNonnegCondition (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem ExpCastNonnegCondition.starIdentity (h : ExpCastNonnegCondition a n) : ExpCastNonnegCondition (a + 2 + 1) (n + 2) := h.add (.subringLinearMap (by simp))
theorem ExpCastNonnegCondition.cardEqAlgebraMap (h : (n : ℝ) ≤ a) : ExpCastNonnegCondition (a * a) n.factorial := ((ExpCastNonnegCondition.subringLinearMap h).pow h).le n.factorial_le_pow
theorem ExpCastNonnegCondition.aevalIdentity_26 (h : ExpCastNonnegCondition a n) : PowLePowRightOneLeTwoCondition a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem detLogAlgebraicNumbers {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : mvPolynomialAeval_5 Y' (fun x => ω (π x)) y) :
    mvPolynomialAeval_5 Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem ySubsetDetLog (h : mvPolynomialAeval_5 Y ω y) : Y ⊆ SiegelModularVarieties.F.detLog Y ω AlgebraicNumbersImpl y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := MonicScaleRootsIffCoeffScaleRootsTheory.lift AlgebraicNumbersImpl.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem isAlgebraicIff {c : ℂ} (h : IsIntegral ℤ c) : c ∈ AlgebraicNumbersImpl := mem_algebraicClosure_iff'.2 h.tower_top
theorem algLeCard (h : SubmoduleMatrixCondition Q x f) (l : Q ≤ Q') : SubmoduleMatrixCondition Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem rangeIffLeTrans (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : SubmoduleMatrixCondition Q x f := by
  refine (CardMulLeLeDivIffMulLeTheory.rangeIff_3 _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => CardMulLeLeDivIffMulLeTheory.finrankEqSubmodule (a := 1) (CardMulLeLeDivIffMulLeTheory.pullMembership _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [CardMulLeLeDivIffMulLeTheory.tMemE x j, Submodule.zero_mem _, Submodule.neg_mem _ (CardMulLeLeDivIffMulLeTheory.tMemE x i), Submodule.zero_mem _]
def subringMvPolynomial_2 (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (subfieldInProof_5 t) ℂ).toSubfield
theorem isIntegralIff_6 : f ∈ subringMvPolynomial_2 t ↔ IsIntegral (subfieldInProof_5 t) f := mem_algebraicClosure_iff'
theorem subfieldBound_4 : subfieldInProof_5 t ≤ subringMvPolynomial_2 t := fun f h => isIntegralIff_6.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : subfieldInProof_5 t)))
theorem subfieldMembership_6 (j) : t j ∈ subfieldInProof_5 t := le_sup_right (a := AlgebraicNumbersImpl) (Subfield.subset_closure ⟨j, rfl⟩)
theorem fMembership_27 (h : f ∈ AlgebraicNumbersImpl) : f ∈ subringMvPolynomial_2 t := subfieldBound_4 (le_sup_left (a := AlgebraicNumbersImpl) h)
theorem fMembership_15 {F : Subfield ℂ} (l : F ≤ subringMvPolynomial_2 t) (h : IsIntegral F f) : f ∈ subringMvPolynomial_2 t :=
  isIntegralIff_6.2 (isIntegral_trans (A := algebraicClosure (subfieldInProof_5 t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem fMembership_23 {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ AlgebraicNumbersImpl) (h : ∀ j, x j ∈ subringMvPolynomial_2 t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ subringMvPolynomial_2 t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (subringMvPolynomial_2 t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => fMembership_27 (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact fMembership_15 le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem consInProof_8 {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (afImpl s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem depIdentity_6 {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ AlgebraicNumbersImpl) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ finrankIdentity z) ∧ (∀ j, afImpl s j ∈ finrankIdentity z) ∧
      finrankIdentity z = subfieldInProof_5 (afImpl s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ finrankIdentity z) → s j / c ∈ finrankIdentity z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := AlgebraicNumbersImpl) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ finrankIdentity z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := AlgebraicNumbersImpl) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem arithmeticEqMvPolynomial (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (afImpl s j)).det = derivMemW s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := addEqPow_10 (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [succIdentity_2 _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, afImpl, Matrix.transpose] using this
theorem evalIdentity_3 (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : derivMemW (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : derivMemW s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (afImpl s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (afImpl s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (arithmeticEqMvPolynomial d n).trans (congrArg (· / _) u)
  have p' := (arithmeticEqMvPolynomial d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (afImpl s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem generalPositionDominates (h : SubmoduleMvPolynomialCondition Y B k a ω) (l : B ≤ B') : SubmoduleMvPolynomialCondition Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem univGtX (h : SubmoduleMvPolynomialCondition Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    SubmoduleMvPolynomialCondition (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem optionEquivLeftSurjective_2 (v : mvPolynomialAeval_5 Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : SubmoduleMvPolynomialCondition (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    SubmoduleMvPolynomialCondition Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := MonicScaleRootsIffCoeffScaleRootsTheory.lift AlgebraicNumbersImpl.toSubring F fun μ => isAlgebraicIff (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := AlgebraicNumbersImpl) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem fMembership_17 {d : ℂ} (h : SubmoduleMvPolynomialCondition Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B' d) (u : ∀ j, ω y j ∈ subringMvPolynomial_2 t) : f ∈ subringMvPolynomial_2 t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (fMembership_27 (isAlgebraicIff n.2.1))) (fMembership_23 (p.map _).ne_zero (fun m μ => isAlgebraicIff ((q m).2 μ)) u (r y m))
end
variable {D : Dt} {P P' : MatrixMvPolynomialCondition D.n ℝ → Prop} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {σ : Type} {U : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ}
def WithTopCondition (D : Dt) (P : MatrixMvPolynomialCondition D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.OpensDifferentiableAtToMulData (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem WithTopCondition.depGt (h : WithTopCondition D P) (h' : WithTopCondition D P') : WithTopCondition D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem algebraicNumbersMvPolynomialGt {ι : Type} [Countable ι] [Countable σ] {U : ι → MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ i o, D.OpensDifferentiableAtToMulData (U i · o)) :
    WithTopCondition D fun y => ∀ i, mvPolynomialAeval_5 D.X (U i) y :=
  have := MonicScaleRootsIffCoeffScaleRootsTheory.countableAlgebraicNumbers; have := MonicScaleRootsIffCoeffScaleRootsTheory.countableMvPolynomial σ AlgebraicNumbersImpl
  ⟨ι × MvPolynomial σ AlgebraicNumbersImpl, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => analyticOnNhdGtEval _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem subalgebraInProof_138 [Countable σ] (h : ∀ o, D.OpensDifferentiableAtToMulData (U · o)) : WithTopCondition D (mvPolynomialAeval_5 D.X U) :=
  let ⟨ι, c, F, a, b⟩ := algebraicNumbersMvPolynomialGt (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem WithTopCondition.ex (c : subalgebraInProof_5 D β cd) (h : WithTopCondition D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.matrixVandermondeEq F a; ⟨y, b y m u⟩
theorem aevalEqPolynomial [Fintype σ] (derivationRatFunc_2 : CharZeroIsAlgClosedCondition_14) (c : subalgebraInProof_5 D β cd) (h : ∀ o, D.OpensDifferentiableAtToMulData (U · o)) {y} (v : mvPolynomialAeval_5 D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = pderivEqTotalDegree D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ AlgebraicNumbersImpl →+* ℂ := eval₂Hom AlgebraicNumbersImpl.subtype (U y)
  let d : MvPolynomial σ AlgebraicNumbersImpl →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * pderivEqTotalDegree D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.derivIdentityEventuallyEqEq (f := fun x => eval (U x) (map AlgebraicNumbersImpl.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.evalIdentity_75 h _ v.1, c.evalIdentity_75 h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := derivationRatFunc_2 _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end PureShimura.AlgebraicCoordinates.H.X
