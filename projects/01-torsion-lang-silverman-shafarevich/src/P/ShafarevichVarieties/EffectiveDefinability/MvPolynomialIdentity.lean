import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated
import P.ShafarevichVarieties.EffectiveDefinability.IsConstructiblePrimeSpectrum
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.IsConstructibleBiInterTheory
open MvPolynomial PrimeSpectrum Topology Set
def mvPolynomialIdentity_6 {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem mvPolynomialIdentity_624 {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (ilImpl (fun i => C (X i)) (mvPolynomialIdentity_6 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (ilImpl e (mvPolynomialIdentity_6 y)) := by
  rw [wittVectorIdentity_46]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, ilImpl, mvPolynomialIdentity_6]
  split_ifs
  · rw [eval₂Hom_C, depEqCoeff]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem isIntegralToSubring (φ : subringInProof_4) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.IsSaturatedImpl K n e ↔ mvPolynomialEqAeval (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, isConstructibleMemAsIdeal (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, depEqCoeff, depEqCoeff, depEqCoeff, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, isConstructibleMemAsIdeal (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, depEqCoeff, depEqCoeff, depEqCoeff, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, isConstructibleMemAsIdeal (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, depEqCoeff, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := sEqMvPolynomial hs
    obtain ⟨m, hm⟩ := mvPolynomialEqZero T
    refine ⟨_, isConstructibleComap_2 (isConstructibleComap (ev (ilImpl (fun i => C (X i)) (mvPolynomialIdentity_6 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨mvPolynomialEqAeval (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, comapIdentity_27, mvPolynomialIdentity_624]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [ilImpl, mvPolynomialIdentity_6, this, dite_true]
      · rw [comapIdentity_27]
        exact congrArg mvPolynomialEqAeval (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, y1Impl, y2⟩ := detLogIff (ev e) q hq h2
      exact ⟨mvPolynomialIdentity_6 y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (mvPolynomialIdentity_624 e y) p).symm.trans (y1Impl _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (mvPolynomialIdentity_624 e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | supportEqAlgebraMap f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, isConstructibleComap (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, comapIdentity_27, wittVectorIdentity_46, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => depEqCoeff e _]

theorem ofRealIdentity_5 : EffectiveDefinability.MvPolynomialIsAlgClosedCondition := fun φ n => by
  obtain ⟨s, hs, h⟩ := isIntegralToSubring φ n
  obtain ⟨T, rfl⟩ := sEqMvPolynomial hs
  exact ⟨T, h⟩
end EffectiveDefinability.IsConstructibleBiInterTheory
