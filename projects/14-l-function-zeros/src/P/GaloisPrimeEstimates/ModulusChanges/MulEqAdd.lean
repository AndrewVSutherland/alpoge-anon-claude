module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

namespace ModModOfDvdValNatCastTheory

theorem equivOfBijective_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ}
    (hf : Function.Bijective f) : IsUniformLocal (f ∘ E) := by
  refine ⟨h.1.comp f, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 c
  have hfunImpl : (fun ω => (f ∘ E) ω = f a) = (fun ω => E ω = a) :=
    funext fun ω => propext hf.1.eq_iff
  rw [hfunImpl, h.2 a, Fintype.card_of_bijective hf]

theorem aEqB_26 {a b k : ℕ} (h1 : a % k = b % k) (h2 : a / k = b / k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

theorem zModValNatCastEq {a b n : ℕ} (h : (a : ZMod n) = (b : ZMod n)) : a % n = b % n := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

theorem nStrictBound_3 {a k n : ℕ} (hk : 0 < k) (h : a < k * n) : a / k < n :=
  (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact h)

theorem aEqAdd_4 (m0 M a : ℕ) :
    a = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) * (m0 * M) + a % m0) := by
  have h1 := Nat.div_add_mod a (m0 * M)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) = q at h1 ⊢
  generalize a % (m0 * M) = r at h1 h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h1
  subst h2
  ring

theorem mulEqAdd_41 (m0 M v₁ a : ℕ) :
    a % (m0 * M * v₁) = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) % v₁ * (m0 * M) + a % m0) := by
  have h0 := Nat.mod_mul (x := a) (a := m0 * M) (b := v₁)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  rw [h0]
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) % v₁ = q
  generalize a % (m0 * M) = r at h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h2
  ring

end ModModOfDvdValNatCastTheory

end ZeroFreeHalfPlane.Field
