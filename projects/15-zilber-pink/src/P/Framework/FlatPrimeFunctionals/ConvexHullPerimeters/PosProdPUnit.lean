module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeMulSingle

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

def algebraMapEqIsUnit {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sumEqInl_3 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (algebraMapEqIsUnit y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = algebraMapEqIsUnit y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [algebraMapEqIsUnit, h1]

def flat (T : FamImpl B Z W V X) (x : ∀ p, setoidMembership X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def polynomialInProof_51 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, setoidMembership X (fun _ : Unit => Λ) p → setoidMembership Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem valueNonnegPolynomialLe (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : FamImpl B Z W V X} {T : FamImpl B Z W V Y}
    (h : ∀ z w, PolynomialCoeffCondition A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : PolynomialCoeffCondition (polynomialInProof_51 ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [sumEqInl_3 (fun p => polynomialInProof_51 _ A p (x p)) (x (.inr ())) (by simp [polynomialInProof_51])
      (fun b hb => by simp [polynomialInProof_51, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := PolynomialCoeffCondition.sumIdentity_141 (polynomialInProof_51 ((B → Z) × (B → W)) A) e (.inl v₀)
  refine aLeB_14 D hG.le fun n => ?_
  obtain ⟨L, hL1Impl, hL2⟩ := hD n
  have hL := fun j => hL1Impl j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [polynomialInProof_51]; congr
  let R : Fin (D * n + 1) → FamImpl B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => applyTensorMaps (fun v => L j (.inl v)) (T.finrankEqSubmodule n z w)
  have hR : S.finrankEqSubmodule n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (algebraMapEqIsUnit x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sumEqInl_3 (E := fun p => Fin n → setoidMembership Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [algebraMapEqIsUnit]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← TensorFamilyValuation.pow ψ S y n, ← TensorFamilyValuation.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (valueNonneg_3 ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      infinitePlaceLeLogHeight ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : TensorValuation P}

theorem famEqAdd_2 (hF : ψ.StrictDerivationCondition F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : FamImpl B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorKroneckerProduct (T z w) U : FamImpl B Z W V _) y = ψ.val T y + F.val (labelledTensor U y) := by
  refine (supportMonomialEqStep ψ (T := T.kroneckerMapEqTrace (FamImpl.famInProof_6 B U)) (y := y) ?_ ?_).trans ?_
  · exact ZXCondition.zXConditionY (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact ZXCondition.zXConditionY (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (famIff.2 hU)]
    exact congrArg _ (hF U y)

def univInProof_29 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem univInProof_21 (m : ℕ) [NeZero m] (b b' : B) : (univInProof_29 m b b').Nonempty := by
  unfold univInProof_29
  split_ifs <;> simp

theorem labEqPos (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (lab (fun _ : A => b) (univInProof_29 m b)) pos = ψ.I b pos * Real.log m := by
  rw [labEqNode ψ _ pos (univInProof_21 m b),
    Fintype.sum_eq_single b fun b' hb => by simp [univInProof_29, hb],
    show univInProof_29 m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact posIdentity ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem elimLePos_2 (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : FamImpl B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => lab (fun _ : A => b) (univInProof_29 m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 (labNeZero (fun _ : A => b) (univInProof_21 m b))
    exact iffNeIffZeroApply.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := recGtIdentity m S (by simp [S]) none hq fun _ => id
  have h1 := valueNonnegPolynomialLe ψ hG (S := fun z w => recGt S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v hvImpl => by
      simp only [T', lab] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd hvImpl hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := valueNonnegLe ψ (y' := yo) (y := yo) (S := fun z w =>
      tensorKroneckerProduct (lab (fun _ : Option A => b) (univInProof_29 m b) z w) (equalityTensor (A := Fin m) S))
    (ZXCondition.zXConditionY (T := fun z w => recGt S none (fun _ => id) (T' z w)) (.refl _) id
    (ProdCoeSortCondition_2.keyMvPolynomial (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w matrixLog => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [tensorKroneckerProduct, recGt, T', lab, equalityTensor, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (mulIdentity_268 ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := valueNonnegLe ψ (y' := yo) (y := pos)
    (ZXCondition.zXConditionY (S := T') (T := lab (fun _ : A => b) (univInProof_29 m b)) (.refl _) id
    (ProdCoeSortCondition_2.keyMvPolynomial (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [famEqAdd_2 ψ hF hT' (neIffArbitrary _), F.logCard_2, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.leAntisymmLogEq (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [famEqAdd_2 ψ hF (labNeZero _ (univInProof_21 m b)) (neIffArbitrary _),
    labEqPos, F.logCard_2,
    Fintype.card_fin, F.leAntisymmLogEq (y' := pos) (by ext; simp [S, yo])] at h2
  rw [labEqPos] at h3
  linarith

theorem elimLePos (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (aLeB_15 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := elimLePos_2 ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.valueNonneg_17 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.valueNonneg_14 _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨BtImpl, -, hBt⟩ := comapIdentityIdentity_12 (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have i1Impl := valueNonnegLe ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => comapIdentity_2 none (H z w)) (ZXCondition.zXConditionY (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have i2Impl := valueNonnegLe ψ (ZXCondition.zXCondition_2 (y := yo) (S := fun z w => comapIdentity_2 none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have i3Impl := valueNonnegLe ψ (S := fun z w => comapIdentity_2 (some v) (H z w)) (ZXCondition.zXConditionY (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => comapIdentity_2 (some v) (H z w) : FamImpl B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 hT
    exact iffNeIffZeroApply.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, comapIdentity_2] using hx⟩
  rw [famEqAdd_2 ψ hF hS (neIffArbitrary _), F.logCard_4] at i2Impl
  exact i1Impl.trans (i2Impl.trans (add_le_add i3Impl le_rfl))

theorem logBound_48 (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem posBound_2 (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold FamNodeData.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using logBound_48 ψ hF (FamImpl.famInProof_18 b A) pos pos'

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
