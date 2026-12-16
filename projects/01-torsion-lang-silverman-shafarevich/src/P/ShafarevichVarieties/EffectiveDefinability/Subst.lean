import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveDefinability.FinrankIdentity

set_option autoImplicit false
namespace EffectiveDefinability.PrimrecEncTheory
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.subalgebraInProof_5.subalgebraEnd_2

theorem addIdentity_38 (t u : ℕ → ℂ) (n : ℕ) : normLeBoundedContinuousFunction t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [normLeBoundedContinuousFunction, a, b, ite_false]
variable {Γ : EncArrTopEncData} {P Q : Γ.α → Prop}
theorem impNot (h : MatrixPderivGtNotAndCases Γ P) (e : ∀ a, Q a ↔ P a) : MatrixPderivGtNotAndCases Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem notNotCongrGt (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem andAndCongrGt (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] (T : PrimrecPrimrecRelCondition Γ ι)
include T
theorem notAndGt (P : ∀ a, ι a → Prop) (h : MatrixPderivGtNotAndCases (Γ.ixImpl ι) fun z => P z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.logHeightBound _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp primrecGtUnpair_5 primrecGtUnpair_4)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem allNotGt (P : ∀ a, (ι a → ℂ) → Prop) (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => P z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.logHeightBound _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp primrecGtUnpair_5 primrecGtUnpair_4)))
    (Γ.L.not _ (Γ.L.supportEqAlgebraMap _ id _ Γ.L.add Primrec.id primrecGtUnpair_6)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, addIdentity_38, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← extendIff (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : MatrixPderivGtNotAndCases ((Γ.comapIffValuation_3 ι).ixImpl fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.supportEqAlgebraMap _ id _ g Primrec.id (primrecFinrankIdentity hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show normLeBoundedContinuousFunction (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = normLeBoundedContinuousFunction (Γ.arr a) (Function.extend cd y 0) (finrankIdentity_2 b ((Γ.enc a).pair (cd i)) j)
    rw [finrankIdentity_2, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [normLeBoundedContinuousFunction, h1, ite_true]
    · rw [addIdentity_38, inj.extend_apply]
      simp only [normLeBoundedContinuousFunction, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [addIdentity_38, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [normLeBoundedContinuousFunction, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := notAndGt (Γ := Γ.comapIffValuation_3 ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact impNot (allNotGt T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (notNotCongrGt (andAndCongrGt s (notNotCongrGt h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem natInProof : EffectiveDefinability.subalgebraInProof_5.SubalgebraCondition_3 := ⟨fun _ _ _ h => ⟨notNotCongrGt h, andAndCongrGt h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨notAndGt T, fun P h => ⟨allNotGt T P h, subst T P h⟩⟩⟩
end EffectiveDefinability.PrimrecEncTheory
