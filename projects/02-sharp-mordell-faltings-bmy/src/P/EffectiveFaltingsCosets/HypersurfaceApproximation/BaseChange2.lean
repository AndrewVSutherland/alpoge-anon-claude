module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.AmpleCotangent

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aevalIdentity_253 (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def LogForms.baseChangeImpl (f : k →+* k') (ω : LogForms ρ) : LogForms fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← aevalIdentity_253 f hf]; exact hx i) hint b hb l hl
  radial L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.radial L x (fun i => by rw [← aevalIdentity_253 f hf]; exact hx i) hint a b hb
    simpa only [logValue, aevalIdentity_253 f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : Tangent ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, aevalIdentity_253 f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [logValue, aevalIdentity_253 f hf] using h

theorem LogForms.baseChangeEqValue (f : k →+* k') (ω : LogForms ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.baseChangeImpl f).value a o x D = ω.value a o x D := by
  simp only [LogForms.value, LogForms.baseChangeImpl, aevalIdentity_253 f hf]

theorem LogForms.baseChangeIff (f : k →+* k') (ω : LogForms ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.baseChangeImpl f).AevalCondition o x ↔ ω.AevalCondition o x := by
  simp only [LogForms.AevalCondition, LogForms.baseChangeImpl, aevalIdentity_253 f hf]

end Corollaries.LogCotangent
