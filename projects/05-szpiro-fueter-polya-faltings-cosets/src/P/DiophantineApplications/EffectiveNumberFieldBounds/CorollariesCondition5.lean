module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition2
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition3
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ComputableCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module AbcStatement Arithmetic.V.EffectiveForm

def CorollariesCondition_518 (G : ℕ → ℕ) : Prop := IdealMvPolynomialCondition_43 G fun g d => G (g + d)

def NumberFieldInjOnCondition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ CharZeroTrdegCondition.logHeightFinrank_4 (DefsAppendTheory.separableInProof_3 A e x) + G g

def LiftCondition_208 : Prop := ∀ G G', Lift G G' → UnivGcdCondition_4 → NumberFieldInjOnCondition_3 G'

def LiftCondition_228 : Prop :=
  ∀ G G', Lift G G' → UnivGcdCondition_4 → NumberFieldHeightOneSpectrum_12 → NumberFieldFinrankCondition_213 G → NumberFieldInjOnCondition_3 G →
    CorollariesCondition_518 G → NumberFieldCardCondition_14 G'

def CorollariesCondition_293 : Prop := ∃ g S p, IsAnchoredDistanceSet g S p

theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, h₀, hb, hvImpl⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hvImpl⟩

theorem impExceptional {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IdealMvPolynomialCondition_43 B C)
    {G : ℕ → ℕ} (hG : ∀ b, boxSumStep (fun e _ d _ => B e + C e d) b ≤ G b) : CorollariesCondition_518 G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => exceptionalInProof h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((leCsInfLe (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((leCsInfLe (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem rangeGtAdd (liftInProof_42 : NumberFieldCondition_16) (liftInProof_40 : NumberFieldHeightOneSpectrum_12)
    (liftCondition_218 : LiftCondition_103) (liftCondition_219 : LiftCondition_101)
    (liftCondition_243 : LiftCondition_203) (liftInProof_41 : UnivGcdCondition_4)
    (liftCondition_222 : LiftCondition_208) (liftCondition_234 : LiftCondition_228)
    (liftCondition_247 : LiftCondition_177)
    (liftCondition_228 : LiftCondition_131) (liftCondition_238 : LiftCondition_195)
    (liftCondition_230 : LiftCondition_169)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IdealMvPolynomialCondition_43 B C) :
    InjectiveExceptionalCondition (rangeInProof_9 fun e _ d _ => B e + C e d) := by
  have hG := valuationCondition_10 fun e _ d _ => B e + C e d
  have l₀ := liftInProof_14 hG (by norm_num : 0 < 1)
  have l₁ := liftInProof_14 hG (by norm_num : 1 < 2)
  have l₂ := liftInProof_14 hG (by norm_num : 2 < 3)
  have a₂ := liftCondition_234 _ _ l₁ liftInProof_41 liftInProof_40 (liftCondition_218 _ _ l₀)
    (liftCondition_222 _ _ l₀ liftInProof_41)
    (impExceptional h (eBound_2 hG 1))
  exact liftCondition_230 _ _ (liftInProof_14 hG (by norm_num : 3 < 12)) liftInProof_42
    (liftCondition_228 _ _ l₂ a₂ (liftCondition_247 _ _ l₁ liftInProof_40))
    (liftCondition_238 _ _ l₂ liftInProof_42 (liftCondition_219 _ _ l₁)
      (liftCondition_243 _ _ l₁))

end Corollaries.EffectiveNumberFieldBounds
