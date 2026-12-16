module

public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity4

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.SubLeftInjBijectiveIffInjectiveAndTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q hLogBound_2 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem aIdentity_165 {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem addLtMul_6 {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem aEqB_86 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem aIdentity_196 {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := aEqB_86 (lt_of_lt_of_le (addLtMul_6 a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (addLtMul_6 a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := aIdentity_165 hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem expIdentityGt_9 (X : MixedSampleSpace → ∀ α, expIdentity D (q α)) (Rx : MixedSampleSpace → ∀ α, Γ α)
    (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)) (V₀ : MixedSampleSpace → ∀ _ : ι, expIdentity D (h ^ 2)) (H : MixedSampleSpace → ∀ _ : ι, expIdentity D h)
    (Lt : MixedSampleSpace → ∀ α, expIdentity D (n α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_46 (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, expIdentity D (q α)) × (∀ α, Γ α)) × (((∀ α, expIdentity D (hLogBound_2 α)) × ((∀ _ : ι, expIdentity D (h ^ 2)) ×
      ((∀ _ : ι, expIdentity D h) × (∀ α, expIdentity D (n α))))) × (∀ α, expIdentity D (n α))) →
      (∀ α, expIdentity D (q α) × expIdentity D (h * n α)) × ((∀ α, Γ α) × ((∀ α, expIdentity D (hLogBound_2 α)) ×
        ((∀ _ : ι, expIdentity D (h ^ 2)) × (∀ α, expIdentity D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hvv, hy⟩ := he
      subst hr hu hvv hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have mulEqAdd : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          aIdentity_196 le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (mulEqAdd j).1, funext fun j => (mulEqAdd j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have permInProof_12 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx permInProof_12 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

theorem zModGt_35 {U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)} {V₀ : MixedSampleSpace → ∀ _ : ι, expIdentity D (h ^ 2)}
    {H : MixedSampleSpace → ∀ _ : ι, expIdentity D h} {Lt : MixedSampleSpace → ∀ α, expIdentity D (n α)} (hG : IsUniformLocal (pairVariables U (pairVariables V₀ (pairVariables H Lt)))) :
    IsUniformLocal fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, expIdentity D (hLogBound_2 α)) × ((∀ _ : ι, expIdentity D (h ^ 2)) × ((∀ _ : ι, expIdentity D h) ×
      (∀ α, expIdentity D (n α))))) → (∀ α, expIdentity D (n α * h ^ 2)) × ((∀ α, expIdentity D (hLogBound_2 α)) × (∀ _ : ι, expIdentity D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, permInProof_12⟩ := he
      subst hu permInProof_12
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := aIdentity_196 (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hG (Equiv.ofBijective f hf))

end ZeroFreeHalfPlane.Field.SubLeftInjBijectiveIffInjectiveAndTheory
