module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

open Classical in
def adjoinEqTop (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem oneIdentity_2 (h : p) : adjoinEqTop p = 1 := if_pos h
theorem valueEqZero_9 (h : ¬p) : adjoinEqTop p = 0 := if_neg h
@[simp] theorem oneIdentity_4 : adjoinEqTop True = 1 := oneIdentity_2 trivial
@[simp] theorem valueEqZero_75 : adjoinEqTop False = 0 := valueEqZero_9 not_false
theorem propextExactsEq (h : p ↔ q) : adjoinEqTop p = adjoinEqTop q := congrArg adjoinEqTop (propext h)
theorem exactsOneIdentityEq [Decidable p] : adjoinEqTop p = if p then 1 else 0 := by
  by_cases h : p <;> simp [adjoinEqTop, h]
theorem equivalenceInProof (h : adjoinEqTop p ≠ 0) : p := Classical.byContradiction fun hp => h (valueEqZero_9 hp)

theorem submoduleEqMul : adjoinEqTop (p ∧ q) = adjoinEqTop p * adjoinEqTop q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [adjoinEqTop, hp, hq]

theorem prodIdentity {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, adjoinEqTop (r i) = adjoinEqTop (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [adjoinEqTop, prod_ite_zero, h]

theorem sumIdentity_95 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, adjoinEqTop (i = a) * g i = g a := by
  classical
  simp [adjoinEqTop]

theorem sumIdentity_97 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, adjoinEqTop (a = i) * g i = g a := by
  classical
  simp [adjoinEqTop]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def mvPowerSeriesDvdDiagonal (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.mprInProof {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, adjoinEqTop (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sumIdentity_95]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.mprInProof (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.locInProof_11 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.locInProof_2 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = adjoinEqTop (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.mprInProof G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sumIdentity_95 (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.locInProof_19 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = adjoinEqTop (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * adjoinEqTop (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← submoduleEqMul, fun y => propextExactsEq (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sumIdentity_95 _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem mulSumSumComm [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    IsRationalTensorRestriction (mvPowerSeriesDvdDiagonal c' f') (mvPowerSeriesDvdDiagonal c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [applyTensorMaps, mvPowerSeriesDvdDiagonal, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem mulIdentity_84 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorKroneckerProduct (mvPowerSeriesDvdDiagonal c f) (mvPowerSeriesDvdDiagonal c' f') =
      mvPowerSeriesDvdDiagonal (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [tensorKroneckerProduct, mvPowerSeriesDvdDiagonal, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem integralEqProd {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    integralInProof (fun i => mvPowerSeriesDvdDiagonal (fun _ => 1) (f i)) =
      mvPowerSeriesDvdDiagonal (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [integralInProof, mvPowerSeriesDvdDiagonal, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem rangeIdentity_20 (F : Flat) (y : P → EuclideanPlane) (S : Finset P) :
    F.g (fun v : S => y v) = sinInProof (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [TensorValuation.g, F.const, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (valueNonneg_37 Bornology.isBounded_empty)
        ((eqEmptyOrNonemptyValueNonnegLe (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (valueEqZero_55 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.vleftIdentity, vleftEqRange]
    congr 1; ext; simp

def famBox_2 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun _ : A => 1) fun p l x => adjoinEqTop (p ∈ S → x = l)

omit [DecidableEq P] in
theorem matrixEqFamBox {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ famBox_2 A S = c • equalityTensor S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [famBox_2, mvPowerSeriesDvdDiagonal, equalityTensor]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [famBox_2, mvPowerSeriesDvdDiagonal, one_mul, prodIdentity, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => valueEqZero_9 fun h => hl (h u hu).symm]
    exact (propextExactsEq ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans exactsOneIdentityEq

theorem famBoxNeZero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : famBox_2 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := matrixEqFamBox (A := A) S
  rw [h]; exact smul_ne_zero hc (neIffArbitrary _)

theorem polynomialEqLog_3 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlane) :
    F.val (labelledTensor (famBox_2 A S) y) = sinInProof (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := matrixEqFamBox (A := A) S
  rw [h, F.smul hc, F.logCard_2, rangeIdentity_20]

omit [Fintype P] [DecidableEq P] in
def DistCondition_5 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem equivalenceDistCondition {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (DistCondition_5 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem equivalenceGt {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section inlGt
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def inlGt : (P → ∀ n, L n) → ℚ := mvPowerSeriesDvdDiagonal (fun _ : ∀ n, L n => 1) fun p l x => adjoinEqTop (DistCondition_5 S p x l)

omit [DecidableEq P] in
theorem inlGtEqIntegral : inlGt L S = integralInProof (X := fun n (_ : P) => L n) fun n => famBox_2 (L n) (S n) := by
  refine Eq.trans ?_ (integralEqProd fun n p (l x : L n) => adjoinEqTop (p ∈ S n → x = l)).symm
  simp only [inlGt, DistCondition_5, prodIdentity]

variable [∀ n, Nonempty (L n)]

theorem inlGtNeZero : inlGt L S ≠ 0 := by
  rw [inlGtEqIntegral]; exact integralNeZero fun n => famBoxNeZero (S n)

theorem polynomialEqLog (F : Flat) (y : P → EuclideanPlane) :
    F.val (labelledTensor (inlGt L S) y) = ∑ n, sinInProof (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [inlGtEqIntegral, F.integralInProof]
  · exact sum_congr rfl fun n _ => polynomialEqLog_3 F (S n) y
  · exact fun n => famBoxNeZero (S n)

end inlGt

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
