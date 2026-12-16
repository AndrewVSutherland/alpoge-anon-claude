module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.PowerSeriesIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem specialisesInProof_13 {G : ℕ → ℕ} (hG : ValuationCondition G) (argumentInProof_3 : MvPolynomialCardCondition_14 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (Xb : ι → E) (hspec : MvPolynomialAevalCondition_3 E W Xb)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval Xb h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, Xb (b j) = σ (Xb (a j))) : Specialises (W ∘ a) (W ∘ b) := by
  let B : FieldCharZeroCharZeroQuotData := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine argumentInProof_3 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (Xb ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval Xb (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (Xb ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (Xb ∘ b) h = 0 := by
    have e : (Xb ∘ b) = fun j => σ.toIntAlgHom ((Xb ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.powLeSize (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem logBound_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (argumentInProof_3 : MvPolynomialCardCondition_14 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (Xb : ι → E) (hspec : MvPolynomialAevalCondition_3 E W Xb)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval Xb h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, Xb (b j) = σ (Xb (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  existsAevalMvPolynomial (W ∘ a) (W ∘ b)
    (specialisesInProof_13 hG argumentInProof_3 W T' hind m hsize hcard hκ Xb hspec hrel σ a b hab)
    (specialisesInProof_13 hG argumentInProof_3 W T' hind m hsize hcard hκ Xb hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end Corollaries.LogCotangent.GPointConditionCondition_3
