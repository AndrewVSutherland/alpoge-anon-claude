module
public import P.ThetaNullHeights.SymmetricForms.DetRowAlternatingUpdateEqIff
public import P.ThetaNullHeights.SymmetricForms.Below

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_18

open Matrix MvPolynomial

abbrev ArithmeticHyperbolicCarrier (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def univInProof_19 : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def polyInProof (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def natDegreeIdentity (e e' : E) : MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F :=
  ∑ j, ∑ b ∈ univInProof_19 t₀ t₁, (Matrix.of fun s t => polyInProof H B t₀ t₁ j b e e' t s).det

def expBound {T : Type} [CommRing T] (x : ArithmeticHyperbolicCarrier g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem expBoundIdentity {T T' submoduleInProof_4 : Type} [CommRing T] [CommRing T'] [FunLike submoduleInProof_4 T T'] [RingHomClass submoduleInProof_4 T T'] (φ : submoduleInProof_4)
    (x : ArithmeticHyperbolicCarrier g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (expBound t₀ t₁ x j b e e' t p) = expBound t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold expBound; split_ifs <;> simp

def evalIdentity_2 (ε : ArithmeticHyperbolicCarrier g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ univInProof_19 t₀ t₁, ∑ q : τ → E × E,
    (∏ t, expBound t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def mvPolynomialInProof_225 : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (addLeCard B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem sumIdentity_717 {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def mvPolynomialInProof_50 (ε : ArithmeticHyperbolicCarrier g τ → κ) (v : ArithmeticHyperbolicCarrier g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem aevalEqExpBound_2 (ε : ArithmeticHyperbolicCarrier g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (mvPolynomialInProof_50 H ε) (polyInProof H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, expBound t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : ArithmeticHyperbolicCarrier g τ) (u : E), aeval (mvPolynomialInProof_50 H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mvPolynomialInProof_50, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have distBound_4 : ∀ a a' : ArithmeticHyperbolicCarrier g τ, aeval (mvPolynomialInProof_50 H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mvPolynomialInProof_50]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [sumIdentity_717]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold polyInProof expBound
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact distBound_4 _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact distBound_4 _ _

theorem aevalEqPow (ε : ArithmeticHyperbolicCarrier g τ → κ) (e e' : E) :
    aeval (mvPolynomialInProof_50 H ε) (natDegreeIdentity H B t₀ t₁ e e') = mvPolynomialInProof_225 H B (evalIdentity_2 t₀ t₁ ε e e') := by
  classical
  unfold natDegreeIdentity evalIdentity_2
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (mvPolynomialInProof_50 H ε)).mapMatrix (Matrix.of fun s t => polyInProof H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, expBound t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, aevalEqExpBound_2]
  rw [hM]
  refine (matrixGtDet_3 (fun t p => expBound t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [expBoundIdentity]
    simp [mvPolynomialInProof_225]
  · have hvImpl : mvPolynomialInProof_225 (κ := κ) H B (X (Sum.inr q)) = C (addLeCard B H q) := by simp [mvPolynomialInProof_225]
    rw [hvImpl, addLeCard, RingHom.map_det]
    rfl

theorem evalIdentity_220 (p : ArithmeticHyperbolicCarrier g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (polyInProof H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold polyInProof
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def arithmeticAbelianHeights_325 (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem polyIsHomogeneous (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (polyInProof H B t₀ t₁ j b e e' t s).IsHomogeneous (arithmeticAbelianHeights_325 t₀ t₁ b t) := by
  have lin : ∀ (a : ArithmeticHyperbolicCarrier g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have distBound_4 : ∀ (a a' : ArithmeticHyperbolicCarrier g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold polyInProof arithmeticAbelianHeights_325
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact distBound_4 _ _

theorem sumEqCard_21 {b : Bool} (hb : b ∈ univInProof_19 t₀ t₁) :
    ∑ t, arithmeticAbelianHeights_325 t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show arithmeticAbelianHeights_325 t₀ t₁ false t = 2 by
      simp [arithmeticAbelianHeights_325, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, arithmeticAbelianHeights_325]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [univInProof_19, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show arithmeticAbelianHeights_325 t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [arithmeticAbelianHeights_325, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [arithmeticAbelianHeights_325, h₁₀];      omega

theorem isHomogeneousCard (e e' : E) : (natDegreeIdentity H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← sumEqCard_21 t₀ t₁ hb]
    exact detIsHomogeneous_2 _ _ fun s t => polyIsHomogeneous H B t₀ t₁ j b e e' t s

theorem sumAlgEquivEvalIdentity (ε : ArithmeticHyperbolicCarrier g τ → κ) (e e' : E) :
    CoeffIsHomogeneousCondition 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (evalIdentity_2 t₀ t₁ ε e e')) := by
  classical
  unfold evalIdentity_2
  simp only [map_sum, map_mul, map_prod, expBoundIdentity, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine CoeffIsHomogeneousCondition.mprInProof _ _ fun j _ => CoeffIsHomogeneousCondition.mprInProof _ _ fun b _ =>
    CoeffIsHomogeneousCondition.mprInProof _ _ fun q _ => ?_
  have hw : ∀ t, CoeffIsHomogeneousCondition 0 (expBound t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold expBound
    split_ifs
    all_goals first
      | exact CoeffIsHomogeneousCondition.ackMembership
      | exact CoeffIsHomogeneousCondition.aevalIff 0
      | exact CoeffIsHomogeneousCondition.X _
      | simpa using (CoeffIsHomogeneousCondition.X _).mul (CoeffIsHomogeneousCondition.X _)
  have := (CoeffIsHomogeneousCondition.inlMemInr Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (CoeffIsHomogeneousCondition.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem sumIdentity_304 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (hvalImpl : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (periodPair : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    natDegreeIdentity H B t₀ t₁ e e' = ∑ i, C (c e i) * natDegreeIdentity H B t₀ t₁ (I₀ i) e' := by
  unfold natDegreeIdentity
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine detIdentity_35 t₀ _ (fun i => Matrix.of fun s t => polyInProof H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [polyInProof, ht]) (fun s => ?_)
  cases b
  · simp [polyInProof, hvalImpl e s e', map_sum]
  · simp only [polyInProof, Matrix.of_apply, if_true, periodPair e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem sumIdentity_403 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (hvalImpl : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (periodPair : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    natDegreeIdentity H B t₀ t₁ e e' = ∑ i, C (c e' i) * natDegreeIdentity H B t₀ t₁ e (I₀ i) := by
  unfold natDegreeIdentity
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine detIdentity_35 t₀ _ (fun i => Matrix.of fun s t => polyInProof H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [polyInProof, ht]) (fun s => ?_)
    simp [polyInProof, hvalImpl e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [univInProof_19, h] at hb
    refine detIdentity_35            t₁ _ (fun i => Matrix.of fun s t => polyInProof H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [polyInProof, ht]) (fun s => ?_)
    simp only [polyInProof, Matrix.of_apply, if_true, h₁₀, if_false, periodPair e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_18
