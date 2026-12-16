module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound2

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def elimPos (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem hqEq {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem elimPos_6 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : IsRationalTensorRestriction S (elimPos w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, applyTensorMaps, elimPos, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact hqEq (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem existsExistsNeZeroOfSumNeZeroIteEq {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : elimPos w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold elimPos at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem elimPosNeZero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    elimPos w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [elimPos, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem polynomialBound_34 {Q : Type} (F : TensorValuation Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (labelledTensor (elimPos w f') y') ≤ F.val (labelledTensor (elimPos w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (labelledTensor (elimPos w f') (y ∘ π)) ≤ F.val (labelledTensor (elimPos w f) y) := by
    rw [← F.push' π]
    refine F.finrankBound (elimPos_6 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [ArithmeticProofFramework.push, elimPos]
      exact sum_congr rfl fun x _ => hqEq
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.logBound_48 (elimPos w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (existsExistsNeZeroOfSumNeZeroIteEq hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.valueEqZero_35]

scoped instance instQuotient (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def submoduleCard_2 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def polynomialElimPos (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (labelledTensor (elimPos w fun p => Quotient.mk (κ p)) y)

def setoidInProof_8 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def integralIdentity (y : P → EuclideanPlane) (S : Finset P) : ℝ := sinInProof (y '' S)

theorem submoduleCardBound {s s' : Setoid Ω} (h : s ≤ s') : submoduleCard_2 s' ≤ submoduleCard_2 s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold submoduleCard_2
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem setoidIdentity_8 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    setoidInProof_8 κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem setoidIdentity_3 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    setoidInProof_8 κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem setoidBound_3 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    setoidInProof_8 κ N σ p ≤ κ p := by
  unfold setoidInProof_8
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem sLeSetoid {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ setoidInProof_8 κ N σ p := by
  unfold setoidInProof_8
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem setoidIdentity_12 (κ : P → Setoid Ω) (σ : Setoid Ω) : setoidInProof_8 κ ∅ σ = κ :=
  funext fun p => setoidIdentity_3 κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem setoidIdentity_15 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    setoidInProof_8 κ (insert q N) σ = setoidInProof_8 (setoidInProof_8 κ N σ) {q} σ := by
  funext p
  unfold setoidInProof_8
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem vleftEqIntegralIdentity (y : P → EuclideanPlane) (S : Finset P) : (Vleft fun v : S => y v) = integralIdentity y S := by
  rw [vleftEqRange, integralIdentity, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem integralIdentityLeVleft {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    integralIdentity y S ≤ Vleft y' := by
  rw [← vleftEqIntegralIdentity]
  exact vleftBound _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem vleftLeIntegralIdentity {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    Vleft y' ≤ integralIdentity y S := by
  rw [← vleftEqIntegralIdentity]
  refine vleftBound _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem polynomialBoundImpLe [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : polynomialElimPos G w y' κ' ≤ polynomialElimPos G w y κ := by
  refine polynomialBound_34 G.toTensorValuation w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem inrLe [Nonempty P] (y : P → EuclideanPlane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    polynomialElimPos G w y κ' ≤ polynomialElimPos G w y κ :=
  polynomialBoundImpLe G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem polynomialEqSetoid [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlane) :
    G.val (labelledTensor (elimPos w f) y) = polynomialElimPos G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (polynomialBound_34 G.toTensorValuation w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (polynomialBound_34 G.toTensorValuation w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem valueNonpos_9 (y : P → EuclideanPlane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    polynomialElimPos G w y κ ≤ 0 := by
  refine (polynomialBoundImpLe G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.const _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
