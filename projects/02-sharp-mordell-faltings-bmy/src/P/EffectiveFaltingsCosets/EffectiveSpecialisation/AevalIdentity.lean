module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

theorem aevalIdentity_48 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (specialise θ q) := by
  unfold specialise
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

theorem aevalIdentity_37 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval x (specialise θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  have h : ((fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) ∘ some) = x := rfl
  rw [aevalIdentity_48 θ q (fun o => o.elim (algebraMap k L θ) x) rfl, h]

end Corollaries.GeneratedCotangent
