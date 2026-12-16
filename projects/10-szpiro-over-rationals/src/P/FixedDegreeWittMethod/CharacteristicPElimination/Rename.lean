module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.MvPolynomialSubfield

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

namespace TotalDegreeMonomialLeInlInjectiveTheory
variable {α β σ φ ι : Type} {κ : ℕ}

theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem arithmeticBound (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  unfold intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def CoeffSubmoduleDepCondition (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace CoeffSubmoduleDepCondition
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : CoeffSubmoduleDepCondition B F) (hB : B ≤ B') : CoeffSubmoduleDepCondition B' F := fun a => (h a).trans hB

theorem add (h : CoeffSubmoduleDepCondition B F) (h' : CoeffSubmoduleDepCondition B' G) : CoeffSubmoduleDepCondition (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem intermediateFieldGt (h : CoeffSubmoduleDepCondition B F) (h' : CoeffSubmoduleDepCondition B' G) : CoeffSubmoduleDepCondition (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem monomialInProof_16 (b : ι →₀ ℕ) : CoeffSubmoduleDepCondition 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem coeffMulXAbsNonneg (h : CoeffSubmoduleDepCondition B F) (l : ι) : CoeffSubmoduleDepCondition B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : CoeffSubmoduleDepCondition B F) : CoeffSubmoduleDepCondition B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem expInProof_111 {k Q : ℕ} {J : ℝ} (h : CharZeroCondition k (2 * Q + 1) J F) : CoeffSubmoduleDepCondition (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : intLogHeight (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem castNonnegDivNonneg {k Q : ℕ} {J : ℝ} (hJImpl : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : CoeffSubmoduleDepCondition (3 * Real.exp (J / (2 * Q + 1))) F) :
    CharZeroCondition k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : intLogHeight (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end CoeffSubmoduleDepCondition

theorem injectiveInProof_228 : Function.Injective (toLexIdentity (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem mulIdentityDen_2 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E mulIdentity_70 Q : ℕ} {J : ℝ} (hJImpl : 4 * Q ≤ J)
    (hden : CharZeroCondition k (2 * Q + 1) J den) (hnum : ∀ l, CharZeroCondition k (2 * Q + 1) J (num l)) (hDetNeZero : k + E + κ + 2 ≤ mulIdentity_70) (i : subalgebraInProof_9 β σ κ) :
    CharZeroCondition mulIdentity_70 Q J (valueEqZero_46 κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) hJImpl) (by positivity))
  have mvPolynomialBound_4 : ∀ l : SubalgebraCarrier α β σ κ, CoeffSubmoduleDepCondition 1 (X l) := fun l => CoeffSubmoduleDepCondition.monomialInProof_16 _
  have dX : ∀ l : SubalgebraCarrier α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have continuousGtFderiv := (CoeffSubmoduleDepCondition.expInProof_111 hden).rename (injectiveInProof_228 (β := β) (σ := σ) (κ := κ))
  have derivationInProof_6 := (totalDegree_rename_le (toLexIdentity β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine CoeffSubmoduleDepCondition.castNonnegDivNonneg hJImpl ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((continuousGtFderiv.coeffMulXAbsNonneg _).intermediateFieldGt ((CoeffSubmoduleDepCondition.expInProof_111 (hnum w)).rename injectiveInProof_228)).mono (by linarith))
    · exact (Nat.add_le_add derivationInProof_6 (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [valueEqZero_46]
    split_ifs
    · exact CoeffSubmoduleDepCondition.castNonnegDivNonneg hJImpl ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (derivationInProof_6.trans (by omega))))
        (((mvPolynomialBound_4 _).intermediateFieldGt continuousGtFderiv).mono (by linarith))
    · refine CoeffSubmoduleDepCondition.castNonnegDivNonneg hJImpl ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((mvPolynomialBound_4 _).intermediateFieldGt ((CoeffSubmoduleDepCondition.monomialInProof_16 0).add ((CoeffSubmoduleDepCondition.monomialInProof_16 _).coeffMulXAbsNonneg _))).mono (by linarith)
  · refine CoeffSubmoduleDepCondition.castNonnegDivNonneg hJImpl ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [valueEqZero_46, mul_comm (X (sumIffAeval b)), rename_monomial]
      exact ((mvPolynomialBound_4 _).intermediateFieldGt (((CoeffSubmoduleDepCondition.monomialInProof_16 _).coeffMulXAbsNonneg _).add ((mvPolynomialBound_4 _).coeffMulXAbsNonneg _))).mono (by linarith)

def valuationBound_9 (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : DegreeMvPolynomialCarrier σ κ → ℤ) (w y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ) : SubalgebraCarrier α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def toNNRealIdentity (τ : α ⊕ β → ℝ) (c c' : ℝ) : SubalgebraCarrier α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem powLeMulIdentity {k κ E k' m C a mulIdentity_70 : ℕ} (hk : 0 < k) (h : arithmeticSubmoduleMatrix_24 k κ E k' m C a ≤ mulIdentity_70) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ mulIdentity_70 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ mulIdentity_70 ∧
      4 * m ≤ mulIdentity_70 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ mulIdentity_70 ∧ a ≤ mulIdentity_70 ∧ k + E + κ + 2 ≤ mulIdentity_70 := by
  rw [arithmeticSubmoduleMatrix_24] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem evalEqZero_192 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : DegreeMvPolynomialCarrier σ κ → ℤ} {w y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : subalgebraInProof_9 β σ κ) :
    eval (valuationBound_9 z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (valueEqZero_46 κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [valueEqZero_46, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [valueEqZero_46]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [valueEqZero_46, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem valuationBoundLeMul {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : DegreeMvPolynomialCarrier σ κ → ℤ} {w y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, intLogHeight (c j) ≤ x * J) (ht : ∀ b, intLogHeight (t b) ≤ x * J)
    (hw : ∀ b i, intLogHeight (w b i) ≤ x * J) (hy : ∀ b i, intLogHeight (y b i) ≤ x' * J) (hx : x' ≤ x) (l : SubalgebraCarrier α β σ κ) :
    intLogHeight (valuationBound_9 z c t w y l) ≤ toNNRealIdentity τ x x' l * J ∧ toNNRealIdentity τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem mulIdentityBound_2 [Fintype φ] (z : ι → ℤ) (lv : ι) (lieSubalgebraLieSpan : φ → ι) {mulIdentity_70 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (hJImpl : 4 * Q ≤ J)
    (h1 : 1 ≤ mulIdentity_70) (ha : a ≤ mulIdentity_70) (hvImpl : 0 < z lv ∧ intLogHeight (z lv) ≤ mulIdentity_70 * J) (hu : ∀ f, 0 < z (lieSubalgebraLieSpan f) ∧ intLogHeight (z (lieSubalgebraLieSpan f)) ≤ mulIdentity_70 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (lieSubalgebraLieSpan f)) (z (lieSubalgebraLieSpan f'))) (hγ : ∀ j, 0 ≤ γ j)
    (g0Impl : γ 0 + 1 / mulIdentity_70 ≤ intLogHeight (z lv) / J) (g1 : γ 1 + 1 / mulIdentity_70 ≤ a * ∑ f, intLogHeight (z (lieSubalgebraLieSpan f)) / J) (g2 : γ 2 + 1 / mulIdentity_70 ≤ intLogHeight (z lv) / J) :
    ∀ j < 3, (∀ f, CharZeroCondition mulIdentity_70 Q J (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f) ∧ maximalIdealEqLog 1 (fun _ => a) j f ≤ mulIdentity_70 ∧
        0 < eval z (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f) ∧ intLogHeight (eval z (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f)) ≤ mulIdentity_70 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f))
        (eval z (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / mulIdentity_70 ≤ ∑ f, (maximalIdealEqLog 1 (fun _ => a) j f : ℕ) * (intLogHeight (eval z (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f)) / J) := by
  have J0Impl : 0 ≤ J := le_trans (by positivity) hJImpl
  have hMulIdentityIdentity_11 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → CharZeroCondition mulIdentity_70 Q J (monomial b 1) := fun b hb =>
    CoeffSubmoduleDepCondition.castNonnegDivNonneg hJImpl (hb.trans h1) ((CoeffSubmoduleDepCondition.monomialInProof_16 b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have hMulIdentityIdentity_7 : CharZeroCondition mulIdentity_70 Q J (1 : MvPolynomial ι ℤ) := hMulIdentityIdentity_11 0 (by simp)
  have hMulIdentityEqTotalDegreeX : ∀ l, CharZeroCondition mulIdentity_70 Q J (X l : MvPolynomial ι ℤ) := fun l => hMulIdentityIdentity_11 _ (totalDegree_X l).le
  have hDen_2 : intLogHeight 1 = 0 := by simp [intLogHeight]
  have hMulIdentityIdentity_13 : (0 : ℝ) ≤ mulIdentity_70 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [maximalIdealEqLog, hMulIdentityIdentity_7, hMulIdentityEqTotalDegreeX, h1, hvImpl, hDen_2, hMulIdentityIdentity_13]
  · rintro (_ | f) (_ | f') h <;> simp_all [maximalIdealEqLog, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, maximalIdealEqLog, hDen_2] using g0Impl
  · rintro (_ | f) <;> simp [maximalIdealEqLog, hMulIdentityIdentity_7, hMulIdentityEqTotalDegreeX, h1, ha, hu, hDen_2, hMulIdentityIdentity_13]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [maximalIdealEqLog, isCoprime_one_left]
    · simp [maximalIdealEqLog, isCoprime_one_right]
    · simp only [maximalIdealEqLog, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, maximalIdealEqLog, hDen_2, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [maximalIdealEqLog, hMulIdentityIdentity_7, hMulIdentityEqTotalDegreeX, h1, hvImpl, hDen_2, hMulIdentityIdentity_13]
  · rintro (_ | f) (_ | f') h <;> simp_all [maximalIdealEqLog, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, maximalIdealEqLog, hDen_2] using g2

open HomSuccSubOneTheory

theorem grpOverEqPow {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (lieSubalgebraLieSpan : φ → ι) (a : ℕ) :
    (fun j f => grpOver p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _)
      (maximalIdealEqLog (X lv) (fun f => X (lieSubalgebraLieSpan f)) j f)) ^ maximalIdealEqLog 1 (fun _ => a) j f) =
      maximalIdealEqLog (mvPolynomialSubfield p n _ (X lv)) fun f => mvPolynomialSubfield p n _ (X (lieSubalgebraLieSpan f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [maximalIdealEqLog, grpOverIdentity_25]

theorem subfieldInProof_121 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : ResidueGeometry.PrimeFieldClosure p) ≠ 0) : aevalIdentityInl p (ResidueGeometry.PrimeFieldClosure p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := denInlGt hn (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) den
  have h₂ := mvPolynomialIdentity_7 (Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (wittVector_63 p n (ResidueGeometry.PrimeFieldClosure p)), h₁]
  exact congrArg _ h₂

theorem valueEqZero_190 [Fintype (DegreeMvPolynomialCarrier σ κ)] [DecidableEq (DegreeMvPolynomialCarrier σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ} (hdetImpl : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : DegreeMvPolynomialCarrier σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : DegreeMvPolynomialCarrier σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact hdetImpl
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (hEqCoeff_2 hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end TotalDegreeMonomialLeInlInjectiveTheory
open TotalDegreeMonomialLeInlInjectiveTheory HomSuccSubOneTheory

theorem mulIdentityDen : MulIdentityCardCondition := by
  intro hT h3 hB containsSpecialLinearLog hVal α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ mulIdentity_70 mulIdentity_1577 AevalIdentitySubmoduleSystem _ _ hn hk hm hAlg hCompInProof_8 placeCarrier_2 hDetNeZero
    J z den num e u τ γ M hJImpl he hz hden hnum hd0Impl hrel hu hcop hγ hsum hM hMJ hP
  by_contra hno
  obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg⟩ := powLeMulIdentity hk hDetNeZero
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg ofNatCond_2
  push_cast at hJImpl
  have p1 : (0 : ℝ) ≤ mulIdentity_1577 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have p3Impl : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have primrecGtPair : (0 : ℝ) ≤ AevalIdentitySubmoduleSystem := Nat.cast_nonneg _
  have LamAlgebraicNumbersCondition : 1 ≤ J := by linarith only [hJImpl, p1, p2, p3Impl, primrecGtPair]
  have hjj_2 : 4 * AevalIdentitySubmoduleSystem ≤ J := by linarith only [hJImpl, p1, p2, p3Impl, primrecGtPair]
  have J0Impl : 0 < J := one_pos.trans_le LamAlgebraicNumbersCondition
  have mvPolynomialInProof : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hMulIdentityEqCastLe : (k : ℝ) ≤ mulIdentity_70 := Nat.cast_le.2 (by omega)
  have aevalIdentity_14 : ∀ l, intLogHeight (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 J0Impl.le)
  have submoduleExpIdentity_5 : intLogHeight (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := hVal α den (z ∘ .inl) k J (k * J) hden.1 J0Impl.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (valueNonneg_15 _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => aevalIdentity_14 _
    linarith only [this, hJImpl, p1, p2, primrecGtPair]
  obtain ⟨a', v0, hDen_11, hDen_8, hDen_16⟩ := containsSpecialLinearLog _ E ((k * k' + κ * k + 2) * J) hd0Impl (by positivity)
  have q1Impl : (0 : ℝ) ≤ k * k' * J := by positivity
  have q2Impl : (0 : ℝ) ≤ κ * k * J := by positivity
  have q3Impl : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, hdetImpl, hDetIdentity_7, heightLeFinrank⟩ := hCompInProof_8 J (fun s => z (.inl (e s))) _ (by linarith only [hJImpl, p1, p3Impl, primrecGtPair])
    (fun s => aevalIdentity_14 _) v0 (by linarith only [hDen_11, q1Impl]) hno
  have hDenBound := evalEqZero_192 hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 hDen_11 hDen_8 hDetIdentity_7 heightLeFinrank hDenBound
  have vS : intLogHeight v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [hDen_8, LamAlgebraicNumbersCondition, mul_le_mul_of_nonneg_left submoduleExpIdentity_5 (Nat.cast_nonneg (α := ℝ) E)]
  have MonotoneCharZeroCondition : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ mulIdentity_70 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) J0Impl.le
  have elimInr_13 : intLogHeight v ≤ mulIdentity_70 * J := vS.trans MonotoneCharZeroCondition
  have modularFormDiscriminant_2 : (k ^ 2 + 2 : ℝ) * J ≤ mulIdentity_70 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ mulIdentity_70)) J0Impl.le
  have modelInProof : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have matrixIdentity_263 : k * k' + 2 ≤ intLogHeight v / J := (le_div_iff₀ J0Impl).2 (by linarith only [hDen_11, q2Impl])
  have hMulIdentityEqDivLeIff : intLogHeight v / J ≤ mulIdentity_70 := (div_le_iff₀ J0Impl).2 elimInr_13
  have hHkIdentity_2 : (0 : ℝ) ≤ k * k' := by positivity
  have hMulIdentityEqOneDivLeOneDivOfLe : 1 / (mulIdentity_70 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast c3Impl)
  have singleIdentity : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, hMatrixBound_11⟩ : ∃ x, x = intLogHeight v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [hMatrixBound_11, matrixIdentity_263, hHkIdentity_2, modelInProof]
  have hSpanEqSubsetSpan : intLogHeight v - J / (4 * m) = γ₂ * J := by
    rw [hMatrixBound_11]
    field_simp
  obtain ⟨G, EvalEvalCondition, submonoidInProof, G2, subgroupInProof_3⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := placeCarrier_2 J (valuationBound_9 z ![eval (z ∘ .inl) den, a', v] t' w y) (valueEqZero_46 κ den num e E)
    (maximalIdealEqLog (X (matrixInProof_26 2)) fun f => X (toLexIdentity β σ κ (u f))) (maximalIdealEqLog 1 fun _ => a) (toNNRealIdentity τ mulIdentity_70 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [hJImpl, p2, p3Impl, primrecGtPair])
    (valuationBoundLeMul (fun l => ⟨(hz l).1, (hz l).2.2.trans hMulIdentityEqCastLe⟩)
      (Fin.forall_fin_succ.2 ⟨submoduleExpIdentity_5.trans modularFormDiscriminant_2, Fin.forall_fin_two.2 ⟨hDen_16.trans (by linarith only [MonotoneCharZeroCondition, q3Impl, LamAlgebraicNumbersCondition]), elimInr_13⟩⟩)
      (fun b => (heightLeFinrank b b).2.1.trans elimInr_13) (fun b i => (heightLeFinrank b i).2.2.trans elimInr_13) (fun b i => (heightLeFinrank b i).1.trans_eq hSpanEqSubsetSpan)
      (by linarith only [hMatrixBound_11, hMulIdentityEqDivLeIff, m0]))
    (fun i => ⟨mulIdentityDen_2 e hjj_2 hden hnum dvdRflAlg i, hDenBound i⟩)
    (mulIdentityBound_2 _ _ _ hjj_2 (by omega) ofNatCond_2 ⟨v0, elimInr_13⟩ (fun f => ⟨hu f, (aevalIdentity_14 _).trans (mul_le_mul_of_nonneg_right hMulIdentityEqCastLe J0Impl.le)⟩) hcop subgroupInProof_3
      (show _ ≤ intLogHeight v / J by linarith only [EvalEvalCondition, matrixIdentity_263, hMulIdentityEqOneDivLeOneDivOfLe, modelInProof])
      (show _ ≤ a * ∑ f, intLogHeight (z (.inl (u f))) / J by
        linarith only [submonoidInProof, singleIdentity, hMulIdentityEqOneDivLeOneDivOfLe, modelInProof, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ intLogHeight v / J by linarith only [G2, hMatrixBound_11, hMulIdentityEqOneDivLeOneDivOfLe]))
    (mul_ne_zero (mul_ne_zero hM hd0Impl) hdetImpl)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ mulIdentity_70 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) J0Impl.le
      linarith only [this, hMJ, submoduleExpIdentity_5, hDetIdentity_7, arithmeticBound (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        arithmeticBound M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have hSubfieldDistinct_4 : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : ResidueGeometry.PrimeFieldClosure p) ≠ 0 := fun x hx h =>
    hPDvdM (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, hPMemSubmoduleDep, hinImpl⟩ := hP p (by omega) fun h => hPDvdM ((h.mul_right _).mul_right _)
  have hTotalDegreeIdentity_17 : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (hTotalDegreeIdentity_17 hden.1) (fun l => hTotalDegreeIdentity_17 (hnum l).1)
    (subfieldInProof_121 hn (hSubfieldDistinct_4 _ ((dvd_mul_left _ _).mul_right _))) hinImpl
  obtain ⟨h, h0, hh, mvPolynomialInProof_1019⟩ := hNeIsHomogeneous_4 hT h3 hB hn hk hden.1 out (τ := toNNRealIdentity τ mulIdentity_70 γ₂) (γ := G)
    (fun l => (hz l).2) hγ hPMemSubmoduleDep EvalEvalCondition submonoidInProof (subgroupInProof_3 2) (fun _ _ => G2.ge) ofNatCond
  rw [grpOverEqPow] at hF
  refine h0 (valueEqZero_190 hh (hSubfieldDistinct_4 _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (mvPolynomialInProof_1019 b)
  simp only [map_sum, map_smul, subfieldIdentity_29, coeffIdentity_9 hn, wittVector_2, map_intCast, smul_eq_mul] at this
  exact this

theorem cardSuccPos : ArithmeticSubmoduleMatrixCondition_23 := by
  intro h3 hB containsSpecialLinearLog hVal hCompInProof_8 placeCarrier_2 hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := hCompInProof_8 hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨mulIdentity_70, hDetNeZero⟩ : ∃ mulIdentity_70, mulIdentity_70 = arithmeticSubmoduleMatrix_24 k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (SubalgebraCarrier α β σ κ) +
    Fintype.card (subalgebraInProof_9 β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : mulIdentity_70 ≤ 4 * mulIdentity_70 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := placeCarrier_2 (SubalgebraCarrier α β σ κ) (subalgebraInProof_9 β σ κ) (Option φ) n 3 (4 * mulIdentity_70 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 => ?_⟩
  obtain ⟨H, H0, ValuationMatrixCondition, HsImpl, expSym_6⟩ := mulIdentityDen hT h3 hB containsSpecialLinearLog hVal α β σ φ n k t κ E k' (m + 1) J₁ C₁ mulIdentity_70 J₀ Q hn hk m.succ_pos hA hS
    (oneLeCastCastNonneg_2 (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131
  exact ⟨H, H0, ValuationMatrixCondition, ⟨HsImpl.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (valueNonneg_15 _)).trans (HsImpl.2 b)⟩, expSym_6⟩

end Arithmetic.WittVectorMethod.IntegerPointTransfer
