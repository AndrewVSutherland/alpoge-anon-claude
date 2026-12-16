module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ReflCat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def topIdentity (E : Finset ℝ) : Finset (MoveCarrier E) := {.inl false, .inl true}

def algebraMapIdentity (E : Finset ℝ) : Finset (MoveCarrier E) := univ.erase (.inl true)

theorem inlMemTopIdentity : .inl false ∈ topIdentity E := by simp [topIdentity]

theorem inlMembership_2 : .inl false ∈ algebraMapIdentity E := by simp [algebraMapIdentity]

theorem topIdentityIff {q : Option (κ × E)} : inlInr_44 q ∈ topIdentity E ↔ q = none := by
  cases q <;> simp [topIdentity, inlInr_44]

theorem inlInrIff {q : Option (κ × E)} : inlInr_44 q ∈ algebraMapIdentity E ↔ q ≠ none := by
  cases q <;> simp [algebraMapIdentity, inlInr_44]

namespace RealDepData
variable (C : RealDepData ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : SetoidCarrier_2 κ E Ω} {R' : SetoidCarrier_2 κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem matrixDepBound_4 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.matrixDep_2 R' fun i => β i + C.φ.g (topIdentity E) * Real.log lo) ≤
      C.matrixDep_2 R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : setoidCarrier R univ (Fin m) q (e a) (e b)) : setoidCarrier R' (topIdentity E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := iffSetoidCarrierInlInr.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := topIdentityIff.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (topIdentityIff.2 rfl))
  have h := C.matrixDepBound_2 e inj key β
  rwa [C.matrixDepIdentity_3 _ inlMemTopIdentity, C.matrixDepIdentity_3 _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem matrixDepBound [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.matrixDep_2 R fun i => β i + C.φ.g (topIdentity E) * Real.log m) ≤
      C.matrixDep_2 R' fun i => β i + C.φ.g (algebraMapIdentity E) * Real.log m + C.φ.g (topIdentity E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨dimInProof_29⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, dimInProof_29, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : setoidCarrier (setoidCarrier R' (topIdentity E) (Fin hi)) (algebraMapIdentity E) (Fin m) q (e a) (e b)) :
      setoidCarrier R (topIdentity E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := iffSetoidCarrierInlInr.1 h
    obtain ⟨h1, h2⟩ := iffSetoidCarrierInlInr.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (topIdentityIff.2 rfl))
      · exact h3 (inlInrIff.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (topIdentityIff.2 rfl))
  have h := C.matrixDepBound_2 e inj key β
  rwa [C.matrixDepIdentity_3 _ inlMemTopIdentity, C.matrixDepIdentity_3 _ inlMembership_2, C.matrixDepIdentity_3 _ inlMemTopIdentity, Fintype.card_fin,
    Fintype.card_fin] at h

end RealDepData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
