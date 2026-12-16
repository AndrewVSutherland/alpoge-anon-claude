module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module

theorem finrankEqM_2 {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (sumApply : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hspanImpl : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [hspanImpl v v.2, hspanImpl w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, sumApply]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ} {Z : IsAlgClosedCharZeroCondition_2 k r}

namespace IsAlgClosedCharZeroCondition_2

theorem finrankEqM {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (logHeightLeNum : ∀ I, Z.matrixIdentity_3 ω I₀ I = (Matrix.of fun i p => Z.natDegreeIdentity ω (I i) (δ p)).det)
    (hvalImpl : ∀ a p, Z.natDegreeIdentity ω a (δ p) = Z.matrixIdentity_3 ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0)
    (sumApply : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hspanImpl : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I)) with hM
  set N := submoduleInProof_265 (fun p => δ p) fun aMembership : Fin ω.g × Fin Z.n =>
    Z.natDegreeIdentity ω aMembership.1 (δ aMembership.2) with hN
  have logHeightLeFinrank : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← derivationIdentity_21 y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, derivationIdentity_21, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, derivationIdentity_21]
    rw [matrixIdentityIff (δ := ⇑δ) logHeightLeNum hvalImpl X, hN, submoduleIffSum, Prod.forall]
    simp only [logHeightLeFinrank X]
  have hmapImpl : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, hmapImpl]
  exact finrankEqM_2 N e σ (fun s => submoduleIffSum.2 fun aMembership => he s aMembership.1 aMembership.2)
    sumApply fun u hu => hspanImpl u fun a q => submoduleIffSum.1 hu (a, q)

end IsAlgClosedCharZeroCondition_2

end Corollaries.GeneratedCotangent
