import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialAevalIdentity

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MvPolynomial Corollaries.LogCotangent GroundAbelianVarietyCondition_2

variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

namespace GroundAbelianVarietyCondition

theorem powEqZero_35 (c : A.Charts m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.polynomialMvPolynomial_11 k g = 0) (j : Fin m) : ∃ N, c.polynomialMvPolynomial_11 j (X k ^ N * p) = 0 := by
  let f := c.ratio j k
  let φ := algebraMap Γ(A.X.left, c.domain j) (Localization.Away f)
  obtain ⟨P, hP, hvImpl⟩ := c.mvPolynomialIdentity_10 (e := φ.comp (c.const j)) φ rfl
  have hk : ⊤ ≤ P.left ⁻¹ᵁ c.domain k := by
    rw [c.domainIffIsUnit hP k, hvImpl]
    exact IsLocalization.Away.algebraMap_isUnit f
  let y : Fin m → Localization.Away f := fun i => value P.left _ (c.ratio k i)
  have hy : (fun i => value P.left _ (c.ratio j i)) = fun i => value P.left _ (c.ratio j k) * y i :=
    funext fun i => c.ratio_mul _ P.left k j i hk hP
  have h0 : φ (c.polynomialMvPolynomial_11 j p) = 0 := by
    letI := (φ.comp (c.const j)).toAlgebra
    have hyk : y k = 1 := c.valueEqOne_2 hk
    have hg0 : eval₂ (φ.comp (c.const j)) y g = 0 := by
      rw [← c.valueEqEval_3 P hk, hg, valueIdentity_7 hk, map_zero]
    rw [← hvImpl, c.valueEqEval_3 P hP, hy, mvPolynomialIdentity_27 _ hp]
    change _ * aeval y p = 0
    rw [hpg _ y hyk, aeval_def]
    exact mul_eq_zero_of_right _ hg0
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h0
  refine ⟨N, ?_⟩
  rw [map_mul, map_pow]
  simpa [AbelianVariety.Charts.polynomialMvPolynomial_11, f] using hN

theorem powEqZero_47 (c : A.Charts m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.polynomialMvPolynomial_11 k g = 0) : ∃ N, ∀ j, c.polynomialMvPolynomial_11 j (X k ^ N * p) = 0 := by
  choose N hN using powEqZero_35 c hp hpg hg
  refine ⟨Finset.univ.sup N, fun j => ?_⟩
  rw [← pow_sub_mul_pow _ (Finset.le_sup (Finset.mem_univ j)), _root_.mul_assoc, map_mul, hN j, mul_zero]

end GroundAbelianVarietyCondition

open GroundAbelianVarietyCondition

theorem mvPolynomialNeAeval_3 (c : A.Charts (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous ρ ∧ (∀ i k, c.polynomialMvPolynomial_11 k (ρ i) = 0) ∧
      ∀ k q, c.polynomialMvPolynomial_11 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0 := by
  classical
  choose s hs using fun k => IsNoetherian.noetherian (RingHom.ker (c.polynomialMvPolynomial_11 k))
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma s
  have hkerImpl : ∀ a ∈ S, c.polynomialMvPolynomial_11 a.1 a.2 = 0 := fun a ha => by
    rw [← RingHom.mem_ker, ← hs a.1]
    exact Submodule.subset_span (Finset.mem_sigma.1 ha).2
  choose hom hhom using fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    aevalIdentity_35 a.2 a.1 a.2.totalDegree le_rfl
  have hN : ∀ a : S, ∃ N, ∀ j, c.polynomialMvPolynomial_11 j (X a.1.1 ^ N * hom a.1) = 0 := fun a =>
    powEqZero_47 c (hhom a.1).1 (hhom a.1).2 (hkerImpl a.1 a.2)
  choose N hN using hN
  let e := S.equivFin
  refine ⟨S.card, fun i => X (e.symm i).1.1 ^ N (e.symm i) * hom (e.symm i).1,
    fun i => ⟨_, ((isHomogeneous_X K _).pow _).mul (hhom _).1⟩, fun i k => hN _ k, ?_⟩
  intro k q hq R _ _ x hx hρ
  have hq' : q ∈ Submodule.span (MvPolynomial (Fin (r + 1)) K) (s k : Set (MvPolynomial (Fin (r + 1)) K)) := by
    rw [hs k]
    exact hq
  refine Submodule.span_induction (fun g hg => ?_) (map_zero _) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun a _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hq'
  have hmem : (⟨k, g⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, hg⟩
  have := hρ (e ⟨_, hmem⟩)
  simp only [Equiv.symm_apply_apply, map_mul, map_pow, aeval_X, hx, one_pow, one_mul] at this
  rwa [(hhom _).2 R x hx] at this

end AbelianSetting
