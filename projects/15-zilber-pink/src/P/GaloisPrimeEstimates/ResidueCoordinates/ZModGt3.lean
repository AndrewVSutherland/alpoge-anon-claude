module

public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity4
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.SubLeftInjBijectiveIffInjectiveAndTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem vIdentity_41 {h N : ℕ} [NeZero h] [NeZero N] {v v' : expIdentity D (h ^ 2)} {y y' : expIdentity D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := MulModMulRightOfPredOrTheory.aEqB_18 (MulModMulRightOfPredOrTheory.indicatorIdentityLtPow (ZMod.val_lt (v j)) (y j).val_lt)
      (MulModMulRightOfPredOrTheory.indicatorIdentityLtPow (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := MulModMulRightOfPredOrTheory.fEqG_7 hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q hLogBound_2 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem zModGt_21 (X : MixedSampleSpace → ∀ α, expIdentity D (q α)) (Rx : MixedSampleSpace → ∀ α, Γ α)
    (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)) (V₀ : MixedSampleSpace → ∀ _ : ι, expIdentity D (h ^ 2)) (H : MixedSampleSpace → ∀ _ : ι, expIdentity D h)
    (Lt : MixedSampleSpace → ∀ α, expIdentity D (n α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_37 (fun _ => h) n V₀ Y₀ ω α)) := by
  let eisensteinSeriesUpperHalfPlane : ∀ α, expIdentity D (h ^ 2) → expIdentity D (n α) → expIdentity D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, expIdentity D (q α)) × (∀ α, Γ α)) × (((∀ α, expIdentity D (hLogBound_2 α)) × ((∀ _ : ι, expIdentity D (h ^ 2)) ×
      ((∀ _ : ι, expIdentity D h) × (∀ α, expIdentity D (n α))))) × (∀ α, expIdentity D (n α))) →
      (∀ α, expIdentity D (q α) × expIdentity D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, expIdentity D (hLogBound_2 α)) ×
        ((∀ _ : ι, expIdentity D h) × (∀ α, expIdentity D (n α))))) := fun p =>
    (fun α => (p.1.1 α, eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hh2Impl, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ morGt α = morGtHh α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := vIdentity_41 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hvv : morGt = morGtHh := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu hh2Impl hl hx hvv hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

theorem zModGt_20 (b : Module.Basis D ℤ O) (π : O) (X : MixedSampleSpace → ∀ α, expIdentity D (q α)) (Rx : MixedSampleSpace → ∀ α, Γ α)
    (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)) (V₀ : MixedSampleSpace → ∀ _ : ι, expIdentity D (h ^ 2)) (H : MixedSampleSpace → ∀ _ : ι, expIdentity D h)
    (Lt : MixedSampleSpace → ∀ α, expIdentity D (n α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) :
    IsUniformLocal (fun ω α => (submoduleZMod_42 b q hLogBound_2 (fun _ => h) n (fun _ => π) X U (submoduleZMod_37 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - expIdentity_2 b (hLogBound_2 α) (π * lieLeNorm b (submoduleZMod_37 (fun _ => h) n V₀ Y₀ ω α)),
      submoduleZMod_37 (fun _ => h) n V₀ Y₀ ω α)) := by
  let eisensteinSeriesUpperHalfPlane : ∀ α, expIdentity D (h ^ 2) → expIdentity D (n α) → expIdentity D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, expIdentity D (q α)) × (∀ α, Γ α)) × (((∀ α, expIdentity D (hLogBound_2 α)) × ((∀ _ : ι, expIdentity D (h ^ 2)) ×
      ((∀ _ : ι, expIdentity D h) × (∀ α, expIdentity D (n α))))) × (∀ α, expIdentity D (n α))) →
      (∀ α, expIdentity D (q α) × expIdentity D (hLogBound_2 α) × expIdentity D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, expIdentity D h) × (∀ α, expIdentity D (n α)))) := fun p =>
    (fun α => (p.1.1 α + expIdentity_2 b (q α) (π * lieLeNorm b (eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α))) -
        expIdentity_2 b (q α) (lieLeNorm b (p.2.1.1 α)),
      p.2.1.1 α - expIdentity_2 b (hLogBound_2 α) (π * lieLeNorm b (eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α))),
      eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hh2Impl, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ morGt α = morGtHh α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, toFunFinsupp, mvPolynomialInProof_12⟩ := e
        obtain ⟨e1, e2⟩ := vIdentity_41 mvPolynomialInProof_12
        rw [e1, e2] at eZ toFunFinsupp
        have euImpl := sub_left_inj.1 toFunFinsupp
        rw [euImpl] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), euImpl, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have hvv : morGt = morGtHh := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr hh2Impl hl hx hu hvv hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

end ZeroFreeHalfPlane.Field.SubLeftInjBijectiveIffInjectiveAndTheory
