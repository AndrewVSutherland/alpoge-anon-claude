import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace isNoetherianNoetherian_2

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def mvPolynomialInProof_36 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem mvPolynomialEqCoeff_11 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (mvPolynomialInProof_36 ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [mvPolynomialInProof_36, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem mvPolynomialIdentity_615 (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    mvPolynomialInProof_36 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, mvPolynomialInProof_36 ψ (f i) := by
  ext d
  simp only [mvPolynomialEqCoeff_11, coeff_sum, map_sum]

theorem mvPolynomialIdentity_589 (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    mvPolynomialInProof_36 ψ (P * g) = mvPolynomialInProof_36 ψ P * g := by
  ext d
  rw [mvPolynomialEqCoeff_11, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mvPolynomialEqCoeff_11, hψ _ _ (hg _)]

end isNoetherianNoetherian_2

theorem isNoetherianNoetherian_2 : RangeAlgebraMapCondition_2 := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have hmapImpl : MvPolynomial.map (algebraMap F L) G' = isNoetherianNoetherian_2.mvPolynomialInProof_36 ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, isNoetherianNoetherian_2.mvPolynomialEqCoeff_11, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [hmapImpl, ← hc, isNoetherianNoetherian_2.mvPolynomialIdentity_615, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hcoImpl : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, isNoetherianNoetherian_2.mvPolynomialIdentity_589 ψ _ hψ _ _ hcoImpl, map_mul, hg0, mul_zero]

end Arithmetic.GeneralTypeModels
