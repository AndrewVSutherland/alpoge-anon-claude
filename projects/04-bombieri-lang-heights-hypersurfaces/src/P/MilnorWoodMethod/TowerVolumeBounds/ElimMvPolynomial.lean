import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Set

namespace Arithmetic.MilnorWood.Core

open Hyperbolic (Space)
open CoversAndRothBounds (MvPolynomialAevalCondition MvPolynomialAevalCondition.val)

private lemma mvPolynomialIdentity_490 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : MvPolynomialAevalCondition R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => MvPolynomialAevalCondition.val (u l) φ) P = MvPolynomialAevalCondition.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, MvPolynomialAevalCondition.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [MvPolynomialAevalCondition.val, hu l, w]
  have hP : MvPolynomialAevalCondition.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [MvPolynomialAevalCondition.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma continuousGt_2 {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (MvPolynomialAevalCondition.val s : MvPolynomialAevalCondition R → ℂ) := by
  have h : Continuous fun φ : MvPolynomialAevalCondition R => fun t : K => MvPolynomialAevalCondition.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma modelGen {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (Arithmetic.V.SchemeSetting.Model ℂ K) := by
  classical
  let v : Fin n → K := fun j => if u j = 0 then 1 else u j
  refine ⟨⟨n, Fin.cons 1 v, rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun j => ?_) b
    simp only [Fin.cons_succ, v]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · refine eq_top_iff.2 (hu ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    by_cases h : u j = 0
    · rw [h]
      exact zero_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨j.succ, by simp [v, h]⟩

theorem elimMvPolynomial_4 : CoreCondition_11 := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, htrImpl, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.expansionInProof ℂ K 1).1) ![u i] htrImpl
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.cardBoundBGt ℂ K (Option (Fin n)) 1 ![u i] D w (modelGen u hadj) htrImpl hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨MvPolynomialAevalCondition R, inferInstance, U, fun φ l => MvPolynomialAevalCondition.val (u l) φ, i, hU.dimKer,
    continuous_pi fun l => continuousGt_2 (u l), fun l => hU.detIdentityZeroLeOne _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := mvPolynomialIdentity_490 u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [MvPolynomialAevalCondition.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := mvPolynomialIdentity_490 u hu Q φ
    rw [he]
    simp only [MvPolynomialAevalCondition.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end Arithmetic.MilnorWood.Core
