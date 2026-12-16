module
public import P.Framework.DyadicCycleBound.SumProductFormulas.EncodeBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CompUnusedVariablesTheory_2
open LevelReduction

section vars
variable (Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 : Type)
abbrev elimInProof_2 := Q × R ⊕ Q × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (R ⊕ X) ⊕ Q × lab_2 × submoduleInProof_38 ⊕ B × Jb × submoduleInProof_38
abbrev elimInr := Q × X ⊕ elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38
variable {Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38}
def submoduleZMod_9 (q : Q) : R ⊕ X → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def elimInr_13 (q : Q) (t : Bool ⊕ submoduleSubmonoidEnd) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inl (q, t)))
def elimInr_63 (b : B) (t : Bool ⊕ submoduleSubmonoidEnd) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inl (b, t))))
def elimInr_38 (b : B) (i : R ⊕ X) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inl (b, i)))))
def elimInr_29 (q : Q) (i : lab_2 × submoduleInProof_38) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def elimInr_56 (b : B) (i : Jb × submoduleInProof_38) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def fractionRingAlgebraMap {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : zMod T → ι → F) (j : zMod T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 N : Type} {T : ℕ}

def elimExtend (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma elimExtend_2 [Val] (e : R ↪ N) : (elimExtend (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [elimExtend, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [elimExtend] using congrFun h (.inr i)
lemma elimExtendGt [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    CompCondition fun z : ι → F => elimExtend e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact extendGt e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def matrixAckMembership (e : R ↪ N) (z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    (Q ⊕ B) × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ N ⊕ X) ⊕ (Q × lab_2 ⊕ B × Jb) × submoduleInProof_38 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (elimInr_13 q t)) (elimExtend e fun i => z (submoduleZMod_9 q i)) p.2)
      fun b => Sum.elim (fun t => z (elimInr_63 b t)) (elimExtend e fun i => z (elimInr_38 b i)) p.2)
    fun p => p.1.elim (fun q => z (elimInr_29 q.1 (q.2, p.2))) fun b => z (elimInr_56 b.1 (b.2, p.2))
lemma elimInr_40 [Val] (e : R ↪ N) (k) : CompCondition fun z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => matrixAckMembership e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_13 q (.inl true)⟩
    exact elimExtendGt e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_63 b (.inl true)⟩
    exact elimExtendGt e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype lab_2] [Fintype Jb] [Fintype submoduleInProof_38]

def submoduleInProof_132 {lab_2 : Type} [Fintype lab_2] (E : (submoduleInProof_38 → F) → submoduleInProof_3) (w : lab_2 × submoduleInProof_38 → F) : submoduleInProof_3 := ∏ j, E fun i => w (j, i)

lemma bothEqElimInr (e : R ↪ N) (E : (submoduleInProof_38 → F) → submoduleInProof_3) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    both submoduleInProof_93 (submoduleInProof_98 E) (fun g => matrixAckMembership e (z g)) =
      adjoinEqTop (ElimInlCondition_2 (fractionRingAlgebraMap elimInr_13 z) (fractionRingAlgebraMap elimInr_63 z) (fun j => elimExtend e (fractionRingAlgebraMap submoduleZMod_9 z j)) fun j => elimExtend e (fractionRingAlgebraMap elimInr_38 z j)) *
        ((∏ j, submoduleInProof_132 E (fractionRingAlgebraMap elimInr_29 z j)) * ∏ j, submoduleInProof_132 E (fractionRingAlgebraMap elimInr_56 z j)) := by
  unfold both submoduleInProof_93 submoduleInProof_98
  rw [inlIdentity_3]
  congr 1
  · apply propextExactsEq
    rw [iffImp (ι := Unit) (fun _ => (Equiv.prodSumDistrib (zMod T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold ElimInlCondition_2
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [submoduleInProof_132, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def submoduleMembership_2 (cd : ℕ → submoduleSubmonoidEnd → F) (lab : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ lab_2 × submoduleInProof_38 → F) → submoduleInProof_3)
    (R₁ : ((R ⊕ X) ⊕ Jb × submoduleInProof_38 → F) → submoduleInProof_3) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (fun r => fractionRingAlgebraMap submoduleZMod_9 z q (.inl r)) j ≤ σ) *
    inlGt cd R₀ R₁ (fun q => ¬ ValuationCondition σ₁ lab fun r => fractionRingAlgebraMap submoduleZMod_9 z q (.inl r)) (fractionRingAlgebraMap submoduleZMod_9 z) (fractionRingAlgebraMap elimInr_13 z) (fractionRingAlgebraMap elimInr_63 z) (fractionRingAlgebraMap elimInr_38 z)
      (fractionRingAlgebraMap elimInr_29 z) (fractionRingAlgebraMap elimInr_56 z)

variable {cd : ℕ → submoduleSubmonoidEnd → F} {lab : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ lab_2 × submoduleInProof_38 → F) → submoduleInProof_3}
  {R₁ : ((R ⊕ X) ⊕ Jb × submoduleInProof_38 → F) → submoduleInProof_3}

lemma submoduleMembershipLab (h₀ : ∀ x, SignTypeExactsCondition (R₀ x)) (h₁ : ∀ x, SignTypeExactsCondition (R₁ x)) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    SignTypeExactsCondition (submoduleMembership_2 cd lab σ σ₁ R₀ R₁ z) := by
  unfold submoduleMembership_2 inlGt submoduleInProof_46 submoduleInProof_175
  refine SignTypeExactsCondition.mul (SignTypeExactsCondition.adjoinEqTop _) (SignTypeExactsCondition.mul (SignTypeExactsCondition.adjoinEqTop _) (SignTypeExactsCondition.mul (SignTypeExactsCondition.inlMemInr fun j => ?_) (SignTypeExactsCondition.inlMemInr fun j => ?_)))
  · exact SignTypeExactsCondition.mul (SignTypeExactsCondition.adjoinEqTop _) (SignTypeExactsCondition.computableGt_2 (SignTypeExactsCondition.adjoinEqTop _) (h₀ _))
  · exact SignTypeExactsCondition.computableGt_2 (h₁ _) (SignTypeExactsCondition.adjoinEqTop _)

lemma stepEqIio_2 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [elimGt_4]
  exact sumEquivEquivGt (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : zMod T × Q → R → F) (c : zMod T × Q → Bool ⊕ submoduleSubmonoidEnd → F) (c' : zMod T × B → Bool ⊕ submoduleSubmonoidEnd → F)
    (y : zMod T × B → R ⊕ X → F) (w : zMod T × Q → lab_2 × submoduleInProof_38 → F) (w' : zMod T × B → Jb × submoduleInProof_38 → F) :
    zMod T → elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sumIdentity_442 (Φ : (zMod T → elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) → submoduleInProof_3) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [stepEqIio_2]; refine sum_congr rfl fun κ _ => ?_
  rw [stepEqIio_2]; refine sum_congr rfl fun c _ => ?_
  rw [stepEqIio_2]; refine sum_congr rfl fun c' _ => ?_
  rw [stepEqIio_2]; refine sum_congr rfl fun y _ => ?_
  rw [stepEqIio_2]; refine sum_congr rfl fun w _ => ?_
  exact sumEquivEquivGt _

theorem labGt_5 (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (zMod T × B))
    (hcd : ∀ a < card (zMod T × B), ∀ b < card (zMod T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (submoduleInProof_38 → F) → submoduleInProof_3} (hE : E 0 = 1) {V : (R → F) → (X → F) → submoduleInProof_3}
    (h₀ : ∀ κ, ValuationCondition σ₁ lab κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * submoduleInProof_132 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * submoduleInProof_132 E w) (x : zMod T → Q × X → F) :
    ∑ u : zMod T → elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F, submoduleMembership_2 cd lab σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both submoduleInProof_93 (submoduleInProof_98 E) (fun g => matrixAckMembership e (Sum.elim (x g) (u g))) =
      ∑ κ : zMod T × Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], submoduleInProof_132 (submoduleInProof_38 := submoduleInProof_38) (lab_2 := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sumIdentity_442]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : zMod T × Q → Bool ⊕ submoduleSubmonoidEnd → F) (c' : zMod T × B → Bool ⊕ submoduleSubmonoidEnd → F) (y : zMod T × B → R ⊕ X → F)
      (w : zMod T × Q → lab_2 × submoduleInProof_38 → F) (w' : zMod T × B → Jb × submoduleInProof_38 → F), fractionRingAlgebraMap submoduleZMod_9 (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) * ∑ c, ∑ c' : zMod T × B → Bool ⊕ submoduleSubmonoidEnd → F, ∑ y, ∑ w, ∑ w',
    inlGt cd R₀ R₁ (fun q => ¬ ValuationCondition σ₁ lab (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (adjoinEqTop (ElimInlCondition_2 c c' (fun j => elimExtend e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => elimExtend e (y j)) *
        ((∏ j, submoduleInProof_132 E (w j)) * ∏ j, submoduleInProof_132 E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [bothEqElimInr, submoduleMembership_2, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ
    · rw [inlGtEqElim (distBoundLeN hl hσ hB) hcd R₀ R₁ (hw lab_2) (hw Jb) (elimExtend_2 e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [valueEqZero_9 hB, zero_mul]

theorem cardSubmoduleMembership {w x s₀ s₁ : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : submoduleSubmonoidEnd ≃ Fin w)
    (h₀ : SubmoduleValCondition s₀ R₀) (h₁ : SubmoduleValCondition s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ArgCondition (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (lab_2 × submoduleInProof_38) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleInProof_38)))))) (x * T ^ 2)
      (submoduleMembership_2 (T := T) (Q := Q) (B := B) (encodeBound_2 e) lab σ σ₁ R₀ R₁) := by
  subst hw
  have cbImpl : card (zMod T) = 2 ^ T := by simp
  have hAevalGt_2 : card submoduleSubmonoidEnd = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hQLeB : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), CompCondition fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := StarCastGtCondition.subringLinearMap (I := Unit) (labGt_3 (σ := σ) hl hR (κ := fun (v : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) q r => v (submoduleZMod_9 q (.inl r)))
    fun q r => lit _)
  have hc : ArgCondition (x * T ^ 4) (x * T ^ 2) fun z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F =>
      adjoinEqTop (ElimCondInlCondition (encodeBound_2 e) (fractionRingAlgebraMap elimInr_13 z) (fractionRingAlgebraMap elimInr_63 z)) := by
    refine (StarCastGtCondition.subInProof_9 (I := Unit) (κ := Q × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (Bool ⊕ submoduleSubmonoidEnd)) hT
      (f := fun _ y => adjoinEqTop (ElimCondInlCondition (encodeBound_2 e) (fun (j : zMod T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : zMod T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).supportEqAlgebraMap (Sum.elim (fun p => elimInr_13 p.1 p.2) fun p => elimInr_63 p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @submoduleInProof_14.mono Val.aevalEqZero_2 _ _ _ _ _ (@oneGt Val.aevalEqZero_2 _ _) le_rfl fun y =>
          (oneIdentity_2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (zMod T × (Q × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (Bool ⊕ submoduleSubmonoidEnd))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @submoduleInProof_27 Val.aevalEqZero_2 _ _ _ _ (@elimGt_8 Val.aevalEqZero_2 _ (zMod T × Q) (zMod T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, cbImpl, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, cbImpl, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, cbImpl]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hAevalGt_2]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, submoduleInProof_14 (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (lab_2 × submoduleInProof_38) + 10 * s₀))
      fun v : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => adjoinEqTop (v (elimInr_13 q (.inl true)) = 1 ↔ ¬ ValuationCondition σ₁ lab fun r => v (submoduleZMod_9 q (.inl r))) *
        submoduleInProof_46 R₀ (v (elimInr_13 q (.inl true))) (fun i => v (submoduleZMod_9 q i)) fun i => v (elimInr_29 q i) := by
    intro q
    have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_13 q (.inl true)⟩
    have hAevalIdentity_18 : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact submoduleInProof_14.mul (submoduleGtValuationCondition (σ := σ₁) hl hAevalIdentity_18 (κ := fun v r => v (submoduleZMod_9 q (.inl r))) (fun r => lit _) (lit (elimInr_13 q (.inl true))))
      (submoduleGt_21 h₀ (lit (elimInr_13 q (.inl true))) (fun i => lit (submoduleZMod_9 q i)) fun i => lit (elimInr_29 q i))
  have hbq : ∀ b : B, submoduleInProof_14 (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleInProof_38)))
      fun v : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => submoduleInProof_175 R₁ (v (elimInr_63 b (.inl true))) (fun i => v (elimInr_38 b i)) fun i => v (elimInr_56 b i) := by
    intro b
    have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_63 b (.inl true)⟩
    exact submoduleGt_32 h₁ (lit (elimInr_63 b (.inl true))) (fun i => lit (elimInr_38 b i)) fun i => lit (elimInr_56 b i)
  have hf := StarCastGtCondition.detLog (I := Unit) (T := T) (submoduleInProof_14.mul (submoduleGtProd hq) (submoduleGtProd hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [submoduleMembership_2, inlGt, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end CompUnusedVariablesTheory_2

end
end ArithmeticProofFramework.DyadicCycleBound
