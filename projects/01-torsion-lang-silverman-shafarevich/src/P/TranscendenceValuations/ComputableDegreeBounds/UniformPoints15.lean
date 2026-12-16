import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.AndCongrRightMapEqZero

set_option autoImplicit false
namespace UniformPoints.GrwDenNzTheory
open Filter SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank

theorem prodIdentity_3 {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    IsOpenIsConnectedCondition E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ IsOpenIsConnectedCondition E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have j0Impl : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ arithmeticEqMvPolynomial u v ≠ 0 := fun u v => by rw [evalInProof, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      factorialBound (arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (factorialBound (arithmeticEqMvPolynomial u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [evalInProof, ← map_pow, ← map_div₀, ← factorialBoundIdentity, map_one]
  constructor
  · rintro ⟨a1, a2, a3, a4Impl, h1, h2, h3, v', h4, h5⟩
    choose v hvImpl using fun j a i => existsElimIdentityMapDiv φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (hvImpl j a)
    exact ⟨a1, a2, a3, a4Impl, (adjoinIffSubmodule φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(j0Impl _ _).1 (h4 j).1, fun i => (pNeNatDegree φ).1 ((h4 j).2 i)⟩,
      (evalEqFderiv φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, a4Impl, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, a4Impl, (adjoinIffSubmodule φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(j0Impl _ _).2 (h4 j).1, fun i => (pNeNatDegree φ).2 ((h4 j).2 i)⟩,
      (evalEqFderiv φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem uniformPoints_16 (grw : UniformPoints.ValAlgCondition) : UniformPoints.AddSubgroupPreCondition := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := algebraMapIdentity_47 φ (y := pre e n) q
    choose τ hτ using fun i => algebraMapIdentity_47 φ (y := pre e n) (h i).1
    choose u hu using fun j i => algebraMapIdentity_47 φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((prodIdentity_3 φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), IsOpenIsConnectedCondition (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, ValCondition n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (isHomogeneousEqEval φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n q1Impl q2Impl q3Impl
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (prodIdentity_3 φ τ u f).2 l, q1Impl, fun i => ⟨q2Impl i, q3Impl i⟩⟩

end UniformPoints.GrwDenNzTheory
