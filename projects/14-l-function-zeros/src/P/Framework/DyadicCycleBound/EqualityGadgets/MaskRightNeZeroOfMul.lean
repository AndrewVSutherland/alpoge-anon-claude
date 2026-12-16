module
public import P.Framework.DyadicCycleBound.EqualityGadgets.MaskedFourVertexModel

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

namespace mvPowerSeries_6

def zMod_7 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def normLeC : Fin 4 → Bool := ![false, false, true, true]
lemma condEqS : ∀ s, condInProof_2 (zMod_7 s) (normLeC s) = s := by
  decide
lemma condEqB : ∀ v b, normLeC (condInProof_2 v b) = b := by
  decide

section maskInProof_2
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def ArithmeticAbelianHeightsCondition_4 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = submoduleGtAct (m none · = 1) d k) ∧ ∀ b j, u b j = submoduleGtAct (m (some b) · = 1) d (ε b j)

lemma condIdentity_6 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (adjoinEqTop (∀ v, ArithmeticAbelianHeightsCondition_4 ε m (d v) L fun b => u (condInProof_2 v b)) : submoduleInProof_3) =
      adjoinEqTop (MaskCondition m d) := by
  rw [← Fintype.sum_prod_type']
  refine sumIdentity_19 (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, ArithmeticAbelianHeightsCondition_4 ε m (d v) p.1 fun b => p.2 (condInProof_2 v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' hvImpl
    · exact (iffValTransLe (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change condInProof_2 v b = condInProof_2 v' b at hvImpl
      refine (iffValTransLe (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [hvImpl] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => submoduleGtAct (m none · = 1) (d 0) k,
      fun s j => submoduleGtAct (m (some (normLeC s)) · = 1) (d (zMod_7 s)) (ε (normLeC s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (iffValTransLe (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := condEqS (condInProof_2 v b)
      simp only [condEqB] at hs ⊢
      exact (iffValTransLe (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (zMod_7 s)).2 (normLeC s) j
      simpa only [condEqS] using this

lemma condInProof_6 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → submoduleInProof_3) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 ε m d L fun b => u (condInProof_2 v b)) * T v d =
      ∑ d : Fin 4 → J → F, adjoinEqTop (MaskCondition m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (adjoinEqTop (ArithmeticAbelianHeightsCondition_4 ε m d L fun b => u (condInProof_2 v b)) : submoduleInProof_3) * T v d =
        ∑ d : Fin 4 → J → F, adjoinEqTop (∀ v, ArithmeticAbelianHeightsCondition_4 ε m (d v) L fun b => u (condInProof_2 v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sumIdentity_8]
    simp only [Finset.prod_mul_distrib, prodIdentity]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← condIdentity_6 ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end maskInProof_2

def surjectiveIffValuation (x w : ℕ) (b : Bool) : addSubgroupInProof x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma addIdentity_389 {x w : ℕ} (j : addSubgroupInProof x w) : (surjectiveIffValuation x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma addIdentity_456 {x w : ℕ} (j : addSubgroupInProof x w) : (surjectiveIffValuation x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def MvPolynomialSubringCondition (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma MvPolynomialSubringCondition.toPIdentity {w c c' P : ℕ} (h : MvPolynomialSubringCondition w c P) (h' : MvPolynomialSubringCondition w c' P) : c = c' := by
  have key : ∀ {a b}, MvPolynomialSubringCondition w a P → MvPolynomialSubringCondition w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma submoduleEqOne_5 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (adjoinEqTop (MvPolynomialSubringCondition w c P) : submoduleInProof_3) = 1 := by
  rw [sumIdentity_19 (p := True) (fun _ _ => trivial), oneIdentity_4]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : MvPolynomialSubringCondition w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.toPIdentity hc)⟩

namespace MaskedFourVertexModel
variable {E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] [Fintype subalgebraInProof_5] (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y)
  {x w N : ℕ} (i : ℕ) (Q : intermediateFieldInProof_6 → ℕ → Prop) (q : Bl × subalgebraInProof_5 ⊕ Fin N ↪ Fin w)

def filterLocal (c : ℕ) (v : Fin 4) (cd : Bl → subalgebraInProof_5 → F) (L : Fin N → F) (y : Bl → Y → F) (u : Bool → addSubgroupInProof (x + 1) w → F) :
    submoduleInProof_3 := adjoinEqTop (S.IsAlgebraicSubringCondition Q cd ∧ MvPolynomialSubringCondition w c (wt (S.maskSubmodule cd (some false)))) *
  ∑ d : Bl × E → F, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 (surjectiveIffValuation (x + 1) w) (S.maskSubmodule cd) d L u) * S.trdegEqCardinal i v cd y d

def ring (e : Bl × Y → addSubgroupInProof x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.filterLocal i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : Bl × Y → addSubgroupInProof x w}
lemma cIdentity_7 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → MvPolynomialSubringCondition w c (wt (S.maskSubmodule (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).toPIdentity hc)

lemma inrEqZero_2 (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prodIdentityIndep (left_ne_zero_of_mul hd)).2 b j).trans (valueEqZero_265 ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [addIdentity_389]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [addIdentity_456]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma elimIdentity_36 (hw : 0 < w)
    (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → subalgebraInProof_5 → F, S.IsAlgebraicSubringCondition Q cd → wt (S.maskSubmodule cd none) ≤ N) (X : Fin 4 × addSubgroupInProof x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condInProof_2 v p.1) p.2)) =
    S.matrixNeNatAbs i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → addSubgroupInProof (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condInProof_2 v p.1) p.2)) =
        adjoinEqTop (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (adjoinEqTop (S.IsAlgebraicSubringCondition Q (fun b k => θ (q (.inl (b, k)))) ∧
              MvPolynomialSubringCondition w c (wt (S.maskSubmodule (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 (surjectiveIffValuation (x + 1) w)
              (S.maskSubmodule fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (condInProof_2 v b)) *
                S.trdegEqCardinal i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [MaskedFourVertexModel.ring, MaskedFourVertexModel.filterLocal, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, prodIdentity, forall_const]
  have key : ∀ cd : Bl → subalgebraInProof_5 → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      adjoinEqTop (S.IsAlgebraicSubringCondition Q cd ∧ MvPolynomialSubringCondition w c (wt (S.maskSubmodule cd (some false)))) *
        ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 (surjectiveIffValuation (x + 1) w) (S.maskSubmodule cd) d L
          fun b => u (condInProof_2 v b)) * S.trdegEqCardinal i v cd (fun b r => X (v, e (b, r))) d =
      adjoinEqTop (S.IsAlgebraicSubringCondition Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.IsAlgebraicSubringCondition Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.maskSubmodule cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [oneIdentity_2 hA, one_mul, termMaskSubmodule, ← condInProof_6 (surjectiveIffValuation (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [submoduleEqOne_5 hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, valueEqZero_75, zero_mul, Finset.sum_const_zero]
  rw [MaskedFourVertexModel.matrixNeNatAbs, ← (Equiv.curry Bl subalgebraInProof_5 F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => rangeIdentity_6 (K := submoduleInProof_3) (0 : F) q q.injective fun a =>
    adjoinEqTop (S.IsAlgebraicSubringCondition Q (fun b k => a (.inl (b, k))) ∧ MvPolynomialSubringCondition w c (wt (S.maskSubmodule (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 (surjectiveIffValuation (x + 1) w) (S.maskSubmodule fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (condInProof_2 v b)) *
          S.trdegEqCardinal i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, inlEqSum]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma submoduleCard_12 [V : Val] (hS : S.IntermediateFieldValMaskMaskData V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    submoduleInProof_14 (10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), CompCondition fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := submoduleGt (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w)
      submoduleGt_2 l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := submoduleGt_3
    (submoduleGt_22 hS (cd := fun (y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (submoduleGtElim (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (submoduleGt_17 (a := fun (z : (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w) ⊕ Bl × E → F) p => z (.inr p))
        (fun p => lit _) (MvPolynomialSubringCondition w c)))
  have p3Impl := submoduleGtElim (hS.mask none)
    (cd := fun (z : (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w) ⊕ Bl × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (submoduleGtOut (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have primrecGtPair := submoduleGt (J := Bool) fun b => submoduleGtElim (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w) ⊕ Bl × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (submoduleGtOut (surjectiveIffValuation (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have primrecGt := submoduleGt_34 hS
    (cd := fun (z : (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w) ⊕ Bl × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine submoduleInProof_14.mono (p1.mul (p2.mul (submoduleCard ((submoduleGt_3 p3Impl primrecGtPair).mul primrecGt)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 p3Impl primrecGtPair primrecGt
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have a4Impl := Nat.mul_le_mul_left (card intermediateFieldInProof_6 + 1) (h1.trans a3)
  have ackBound_2 : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have ackBound_3 := Nat.zero_le (card intermediateFieldInProof_6 * Z * T)
  linarith
end MaskedFourVertexModel
end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
