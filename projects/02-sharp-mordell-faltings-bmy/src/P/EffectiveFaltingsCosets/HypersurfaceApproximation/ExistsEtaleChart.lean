module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AevalEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

namespace CharZeroMvPolynomialCondition

theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalIdentity_21 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end CharZeroMvPolynomialCondition

namespace LogForms
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem Point.Specialises.trans {P : ω.Point K} {p : ω.Point L} {p' : ω.Point L'} (h : P.Specialises E p)
    (h' : p.Specialises E p') : P.Specialises E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem Point.specialisesInProof [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.Point K} {p : ω.Point L} (z : Fin (r + 1) → R) (hP : P.SrcCompatAevalIffTgtData fun l => i (z l))
    (hp : p.SrcCompatAevalIffTgtData fun l => φ (z l)) : P.Specialises E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.existsAlgebraMapRange (Point.repInProof P)
  rw [hrep, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, CharZeroMvPolynomialCondition.aevalIdentity_21] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, hFibreIdentity⟩ := hp.existsAlgebraMapRange (Point.repInProof p)
  rw [hFibreIdentity, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, CharZeroMvPolynomialCondition.aevalIdentity_21, h1, map_zero,
    mul_zero]

theorem Point.Specialises.exists_etaleChart (hρ : Homogeneous ρ) {P : ω.Point K} {p : ω.Point L}
    (h : P.Specialises E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.SrcCompatAevalIffTgtData ξ ∧ p.SrcCompatAevalIffTgtData x ∧
      ω.AevalCondition b ξ ∧ ω.AevalCondition b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := Point.existsPointSmul hρ p
  have hValueNeZero_17 : P.1.rep b ≠ 0 := h.lamNeZero (Point.repInProof P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ((P.1.rep b)⁻¹ • P.1.rep) := (Point.repInProof P).smul (inv_ne_zero hValueNeZero_17)
  have hValueNeZero_22 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [hValueNeZero_17]
  refine ⟨b, _, x, homogeneousInProof_2, hpx, ⟨hx.1, hValueNeZero_22, homogeneousInProof_2.aevalIffEval hρ⟩, hx, ?_⟩
  exact (Point.aevalEqZero_5 homogeneousInProof_2 hpx hValueNeZero_22 hx.2.1).1 h

theorem Point.Specialises.specialisesInProof_2 {P : ω.Point K} {p : ω.Point L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.Specialises E p) (hP : P.SrcCompatAevalIffTgtData ξ) (hp : p.SrcCompatAevalIffTgtData x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.Specialises E P := by
  rw [Point.aevalEqZero_5 hp hP hx hξ]
  exact fun q hq => CharZeroMvPolynomialCondition.aevalEqZero_20 ξ x ((Point.aevalEqZero_5 hP hp hξ hx).1 h) ht q hq

end LogForms
end Corollaries.LogCotangent
