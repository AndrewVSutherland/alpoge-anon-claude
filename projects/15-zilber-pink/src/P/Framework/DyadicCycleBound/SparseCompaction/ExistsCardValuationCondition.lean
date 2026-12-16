module
public import P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import P.Framework.DyadicCycleBound.SparseCompaction.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

lemma cardGt_7 {T s : ℕ} {ι B : Type} [Fintype B] {p : (zMod T → ι ⊕ B → F) → Prop} {q : (zMod T → ι → F) → Prop}
    (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (f : (zMod T → ι → F) → zMod T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : subalgebraInProof_7 (card B + s) fun x => adjoinEqTop (q x) :=
  submoduleArg (elimGt_2 h) le_rfl fun x => (submoduleSubmoduleGt_5.sumEqCountP (f x) (e x)).symm

lemma mulGt_15 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3}
    {P : (zMod T → ι → F) → Prop} (U : (zMod T → ι → F) → zMod T → A → F) (hA : card A ≤ a)
    (hL : ArgCondition s 0 fun x : zMod T → ι ⊕ A → F =>
      adjoinEqTop (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, CompCondition (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    SubmoduleCardCondition_4 s 0 a (fun x => adjoinEqTop (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => SignTypeExactsCondition.adjoinEqTop _, hr, fun x => ?_⟩
  show adjoinEqTop (P x) * f x = ∑ u, adjoinEqTop (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sumIdentity_4]
    simp [adjoinEqTop, e x hP]
  · simp [hP, adjoinEqTop]

lemma powBoundInProof_700 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have LieSubmoduleCondition : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul LieSubmoduleCondition (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have e3Impl : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 e3Impl)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

lemma existsCardValuationCondition : ∃ c, ∀ (T W a j k κ : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card submoduleSubmonoidEnd + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (ValuationCondition : (zMod T × Q × J → F) → Prop)
      (Z : (zMod T → Q × J × snocLast submoduleSubmonoidEnd Kv → F) → zMod T → Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → ValuationCondition S) ∧
      (∀ x, ValuationCondition (fun p => x p.1 (p.2.1, p.2.2, arithmeticActionImpl)) → submoduleInProof_87 (Z x) =
        ∏ g, ∏ q, if MvPolynomialSubringCondition a κ (wt fun i => x g (q, i, arithmeticActionImpl)) then PrImpl fun p => x g (q, p) else 1) ∧
      subalgebraInProof_7 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
        fun x : zMod T → Q × J × snocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv → F =>
          adjoinEqTop (ValuationCondition (fun p => x p.1 (.inl (p.2.1, p.2.2, arithmeticActionImpl))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := submoduleIdentity_79
  obtain ⟨d, hd⟩ := valuationConditionGt
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hak a0 hκ hW1Impl hW2Impl hT => ?_⟩
  obtain ⟨J₁, _, Y, y1Impl, y2, hRLeY⟩ := hc a j k κ J submoduleSubmonoidEnd Kv hJImpl hak a0 hκ
  obtain ⟨Q₁, _, TwoFamGenSymData, ν, d1, d2, d3, mulLePow⟩ := hd T W j κ Q (J₁ × snocLast submoduleSubmonoidEnd Kv) hQ hκ hW1Impl hW2Impl
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have ddImpl : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (zMod T → Q × J × snocLast submoduleSubmonoidEnd Kv → F) → zMod T × Q → F :=
    fun x p => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x p.1 (p.2, i, arithmeticActionImpl)))
  let Z : (zMod T → Q × J × snocLast submoduleSubmonoidEnd Kv → F) → zMod T → Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv → F :=
    fun x g p => existsMatrixFull (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => TwoFamGenSymData fun p => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ ddImpl))
  · exact y1Impl.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (zMod T) = 2 ^ T := by simp
    have hN : Fintype.card (zMod T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := powLeMul_4 (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : PrImpl (0 : J₁ × snocLast submoduleSubmonoidEnd Kv → F) = 1 := oneIdentity_42 fun i => by simp
    have key := prodIdentity_26 (P := zMod T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) PrImpl h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : MvPolynomialSubringCondition a κ (wt fun i => x g (q, i, arithmeticActionImpl))
    · simp [fl, adjoinEqTop, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, adjoinEqTop, hc']
  ·
    let finrankIdentity_2 : Q ⊕ (Q ⊕ Q₁) × (J₁ × snocLast submoduleSubmonoidEnd Kv) →
        (Q × J × snocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv) ⊕ Q × (Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : subalgebraInProof_7 (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card submoduleSubmonoidEnd + Fintype.card Kv + k + 1)))
        fun y : zMod T → (Q × J × snocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv) ⊕ Q × (Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv) → F =>
          ∏ g, adjoinEqTop (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => y g (.inl (.inl (q, i, arithmeticActionImpl))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      submoduleArgProdGt.loc (submoduleGt (J := Q) fun q => submoduleGt_5 hRLeY (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × snocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv) ⊕ Q × (Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : subalgebraInProof_7 (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × snocLast submoduleSubmonoidEnd Kv) + T + 1))
        fun y : zMod T → (Q × J × snocLast submoduleSubmonoidEnd Kv ⊕ Q₁ × J₁ × snocLast submoduleSubmonoidEnd Kv) ⊕ Q × (Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv) → F =>
          adjoinEqTop (TwoFamGenSymData (fun p => y p.1 (finrankIdentity_2 (.inl p.2))) ∧ ∀ g q m, y g (finrankIdentity_2 (.inr (.inr q, m))) =
            existsMatrixFull (fun p => y p.1 (finrankIdentity_2 (.inl p.2))) (ν fun p => y p.1 (finrankIdentity_2 (.inl p.2)))
              (fun p => y p.1 (finrankIdentity_2 (.inr (.inl p.2, m)))) (g, q)) :=
      submoduleArgProdGt.comp mulLePow (f := fun w o => w (finrankIdentity_2 o)) fun o => ⟨finrankIdentity_2 o, id, fun _ => rfl⟩
    have h := submoduleArg (submoduleArgProdGt.mul hA hD) le_rfl fun y => by rw [← submoduleEqProd, ← submoduleEqMul]
    refine submoduleArgProdGt.mono (cardGt_7 h (fun x g rNeEval => Sum.elim
      (fun _ => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x g (.inl (rNeEval.1, i, arithmeticActionImpl))))) (Y fun i => x g (.inl (rNeEval.1, i))) rNeEval.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, hZImpl⟩ => ?_⟩) ?_
    · have hb : b = fun g rNeEval => Sum.elim
          (fun _ => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x g (.inl (rNeEval.1, i, arithmeticActionImpl))))) (Y fun i => x g (.inl (rNeEval.1, i))) rNeEval.2 := by
        funext g rNeEval
        exact congrFun (hA' g rNeEval.1) rNeEval.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun hZImpl g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        y1Impl.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := powBoundInProof_700 (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
