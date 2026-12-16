module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueIdentity2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace GCondition_10

theorem rangeIdentity_23 (S : UltrafilterTendstoTendstoCharZero) (hC : AddSubgroupPointCondition) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o ζ) (Φ : S.ω.DerivDerivationVolumeMinorData o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hValueNeZero_28 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.AevalCondition b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, hZImpl⟩ := UltrafilterTendstoTendstoCharZero.generatesEqUniv hC S hgen
  let Ω := AlgebraicClosure L
  let hMap_297 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := hMap_297.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (hMap_297.commutes c).symm
  obtain ⟨D₁, hPowBound_73⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨hHconv_4, hDerivationGtWittVector⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.k L Ω) x p
  have icc_27 : S.ω.AevalCondition b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := valueIdentity_19 S hgen Φ hb hValueNeZero_28 d hd hZImpl _ icc_27 hHconv_4 l
  apply (algebraMap L Ω).injective
  rw [← hPowBound_73, ← hDerivationGtWittVector, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [LogForms.value, map_mul, map_sum, hc, hDerivationGtWittVector, hPowBound_73]

end GCondition_10

theorem gCondition_5 : GCondition_10 := by
  intro hC hpreimageSub k _ _ r ι ρ hρ ω G hspImpl hclImpl K _ _ o ζ hgen b hb
  classical
  by_cases hValueNeZero_28 : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := LogForms.Point.existsPoint (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [hValueNeZero_28])
    obtain ⟨u, -, hxu⟩ := (LogForms.Point.repInProof P).existsAlgebraMapRange hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := hpreimageSub k r ι ρ hρ ω G hspImpl hclImpl K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, hlam⟩ := GCondition_10.lamIdentity_24 Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, hlam]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact GCondition_10.rangeIdentity_23
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hspImpl, closed := hclImpl,
      E := AlgebraicClosure k } hC hgen Φ hb hValueNeZero_28 _ hd x hx D l

end Corollaries.LogCotangent
