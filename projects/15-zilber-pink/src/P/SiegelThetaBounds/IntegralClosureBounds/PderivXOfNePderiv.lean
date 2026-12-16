import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds

section
variable {τ : Type} {f g : MvPolynomial τ ℤ} {D D' Y Y' : ℕ}
def subringInProof_41 (f : MvPolynomial τ ℤ) (D Y : ℕ) : Prop := submoduleInProof_10 f D (2 ^ Y)
lemma subringInProof_41.mono (h : subringInProof_41 f D Y) (h1 : D ≤ D') (h2 : Y ≤ Y') : subringInProof_41 f D' Y' :=
  submoduleInProof_10.mono h h1 (pow_le_pow_right₀ (by norm_num) h2)
lemma subringInProof_41.mul (h : subringInProof_41 f D Y) (h' : subringInProof_41 g D' Y') : subringInProof_41 (f * g) (D + D') (Y + Y') := by
  rw [subringInProof_41, pow_add]; exact submoduleInProof_10.mul h h'
lemma subringInProof_41.intermediateFieldGt (h : subringInProof_41 f D Y) (h' : subringInProof_41 g D Y) : subringInProof_41 (f - g) D (Y + 1) := by
  rw [subringInProof_41, pow_succ, mul_two]; exact submoduleInProof_10.intermediateFieldGt h h'
lemma subringInProof_41.aevalEqPolynomial (H : subIff) (h : subringInProof_41 f D Y) (i : τ) : subringInProof_41 (pderiv i f) D (D + Y) := by
  rw [subringInProof_41, pow_add]; exact (H τ f D _ i).1 h
lemma subringInProof_41.existsArithmeticAbelianHeights (i : τ) : subringInProof_41 (X i : MvPolynomial τ ℤ) 1 0 := by simpa [subringInProof_41] using submoduleInProof_10.X i
lemma subringInProof_41.contDiffAtEqFderiv_2 {n : ℕ} (h : n ≤ Y) : subringInProof_41 (C (n : ℤ) : MvPolynomial τ ℤ) 0 Y := (submoduleInProof_10.C _).mono le_rfl (by
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast h.trans Nat.lt_two_pow_self.le)
lemma subringInProof_41.pow (i : τ) (k : ℕ) : subringInProof_41 (X i ^ k : MvPolynomial τ ℤ) k 0 := by simpa [subringInProof_41] using (submoduleInProof_10.X i).pow k

def intermediateFieldInProof (a b : τ) (P g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  pderiv a P * (X b * pderiv b g) - X b * pderiv b P * pderiv a g
def mvPolynomialInProof_2 (a b : τ) (P : MvPolynomial τ ℤ) (m e k : ℕ) (g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  C (e : ℤ) * (pderiv a P * intermediateFieldInProof a b P g - C (m : ℤ) * intermediateFieldInProof a b P (pderiv a P) * g) -
    C (k : ℤ) * (pderiv a P * pderiv a P * g)
lemma subringInProof_41.polynomialMvPolynomial (H : subIff) (a b : τ) {P : MvPolynomial τ ℤ} {s : ℕ} (hP : subringInProof_41 P s s) (h : subringInProof_41 g D Y) :
    subringInProof_41 (intermediateFieldInProof a b P g) (s + 1 + D) (2 * s + D + Y + 1) :=
  (((hP.aevalEqPolynomial H a).mul ((subringInProof_41.existsArithmeticAbelianHeights b).mul (h.aevalEqPolynomial H b))).mono (by omega) (by omega)).intermediateFieldGt
    ((((subringInProof_41.existsArithmeticAbelianHeights b).mul (hP.aevalEqPolynomial H b)).mul (h.aevalEqPolynomial H a)).mono (by omega) (by omega))
lemma subringInProof_41.mulEqDiagonal (H : subIff) (a b : τ) {P : MvPolynomial τ ℤ} {s m e k : ℕ} (hP : subringInProof_41 P s s) (s1 : 1 ≤ s) (hm : m ≤ 2 * s)
    (he : e ≤ s) (hk : k ≤ s) (h : subringInProof_41 g D Y) : subringInProof_41 (mvPolynomialInProof_2 a b P m e k g) (D + 3 * s) (Y + D + 11 * s) := by
  have d := hP.aevalEqPolynomial H a
  have h1 : subringInProof_41 (pderiv a P * intermediateFieldInProof a b P g - C (m : ℤ) * intermediateFieldInProof a b P (pderiv a P) * g) (D + 3 * s) (7 * s + D + Y + 1 + 1) :=
    ((d.mul (subringInProof_41.polynomialMvPolynomial H a b hP h)).mono (by omega) (by omega)).intermediateFieldGt
      ((((subringInProof_41.contDiffAtEqFderiv_2 hm).mul (subringInProof_41.polynomialMvPolynomial H a b hP d)).mul h).mono (by omega) (by omega))
  have h2 : subringInProof_41 (mvPolynomialInProof_2 a b P m e k g) (D + 3 * s) (8 * s + D + Y + 2 + 1) :=
    (((subringInProof_41.contDiffAtEqFderiv_2 he).mul h1).mono (by omega) (by omega)).intermediateFieldGt
      (((subringInProof_41.contDiffAtEqFderiv_2 hk).mul ((d.mul d).mul h)).mono (by omega) (by omega))
  exact h2.mono le_rfl (by omega)

variable {L : Type} [Field L] (δ : Derivation ℤ L L) (x : τ → L) {a b : τ}
lemma differentialEqAevalAeval (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) (g : MvPolynomial τ ℤ) :
    δ (aeval x g) = aeval x (pderiv a g) * δ (x a) + x b * aeval x (pderiv b g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C n => rw [algHom_C, Derivation.map_algebraMap, pderiv_C, pderiv_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp]
    by_cases h1 : i = a
    · subst h1
      rw [pderiv_X_self, pderiv_X_of_ne hab, map_one, map_zero]; ring
    · by_cases h2 : i = b
      · subst h2
        rw [pderiv_X_self, pderiv_X_of_ne h1, map_one, map_zero, hb]; ring
      · rw [pderiv_X_of_ne h1, pderiv_X_of_ne h2, map_zero, h0 i h1 h2]; ring
lemma polynomialIdentity_2 (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) {P : MvPolynomial τ ℤ}
    (hP : aeval x P = 0) (m e k : ℕ) {y : L} (hy : aeval x (pderiv a P) ^ m * y = aeval x g) :
    aeval x (pderiv a P) ^ (m + 2) * (e * δ y - k * y) = aeval x (mvPolynomialInProof_2 a b P m e k g) := by
  have c := differentialEqAevalAeval δ x hab hb h0
  have c0 := c P
  rw [hP, map_zero] at c0
  have polynomialMvPolynomial : ∀ g, aeval x (intermediateFieldInProof a b P g) = aeval x (pderiv a P) * δ (aeval x g) := fun g => by
    simp only [intermediateFieldInProof, map_sub, map_mul, aeval_X, c g]
    linear_combination (aeval x (pderiv a g)) * c0
  simp only [mvPolynomialInProof_2, map_sub, map_mul, polynomialMvPolynomial, algHom_C, map_natCast]
  generalize aeval x (pderiv a P) = d at hy ⊢
  have finrankEqSubmodule : d * δ (d ^ m) = m * d ^ m * δ d := by
    clear hy
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination d * ih
  rw [← hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (-(e : L) * d * y) * finrankEqSubmodule
end

def polynomialMvPolynomial_6 {σ : Type} : Polynomial (MvPolynomial σ ℤ) →+* MvPolynomial (Option σ) ℤ :=
  Polynomial.eval₂RingHom (rename some : MvPolynomial σ ℤ →ₐ[ℤ] _).toRingHom (X none)
lemma polynomialEqRename {σ : Type} (n : ℕ) (f : MvPolynomial σ ℤ) : polynomialMvPolynomial_6 (Polynomial.monomial n f) = rename some f * X none ^ n := by
  simp [polynomialMvPolynomial_6]
lemma pderivEqPolynomial_5 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) : pderiv none (polynomialMvPolynomial_6 p) = polynomialMvPolynomial_6 (Polynomial.derivative p) := by
  classical
  have z : ∀ f : MvPolynomial σ ℤ, pderiv none (rename some f) = 0 := fun f => by
    induction f using MvPolynomial.induction_on with
    | C n => rw [rename_C, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne (by simp), smul_zero, smul_zero, add_zero]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n f =>
    rw [Polynomial.derivative_monomial, polynomialEqRename, polynomialEqRename, Derivation.leibniz, z, Derivation.leibniz_pow, pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
lemma aevalEqEval_20 {σ L : Type} [Field L] (T : σ → L) (u : L) (p : Polynomial (MvPolynomial σ ℤ)) :
    aeval (fun o : Option σ => o.elim u T) (polynomialMvPolynomial_6 p) = (p.map (mvPolynomialInProof_8 T)).eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n f =>
    rw [polynomialEqRename, Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow, aeval_X, aeval_rename]; rfl

theorem mulLeMulRightMulLeMul (H : subIff) (withReducibleInProof_9 : H3Impl) : CharZeroIsAlgClosedCondition_63 := by
  refine ⟨18, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ logLeSubmodule hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := withReducibleInProof_9 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul logLeSubmodule logLeSubmodule)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ logLeSubmodule
  have hP : subringInProof_41 (polynomialMvPolynomial_6 p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (submoduleInProof_10.mprInProof _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have k1Impl := Finset.mem_range.1 hk
      have c : subringInProof_41 (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [polynomialEqRename]
      exact (c.mul (subringInProof_41.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (polynomialMvPolynomial_6 p) = 0 := by rw [aevalEqEval_20, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (polynomialMvPolynomial_6 p)) = aevalDistinct T u := by
    rw [pderivEqPolynomial_5, aevalEqEval_20, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, aevalDistinct]
  have key : ∃ g, subringInProof_41 g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      aevalDistinct T u ^ (2 * Λ.card) * DDImpl δ Λ (aeval x q) = aeval x g := by
    have ssImpl : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, subringInProof_41.mono hq (by simp; omega) (by simp; omega), by simp [DDImpl]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (subringInProof_41.mulEqDiagonal H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← polynomialIdentity_2 δ x (a := none) (b := some i₀) (y := DDImpl δ Λ (aeval x q)) (by simp) h1 (fun i n1 n2Impl => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => n2Impl (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [DDImpl, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [DDImpl]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have powBoundInProof_10 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left logLeSubmodule 6)
  have b1Impl : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have b2Impl : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (HsImpl.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (HsImpl.existsArithmeticAbelianHeights i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

end SiegelModularVarieties.hPowIdentity_8
