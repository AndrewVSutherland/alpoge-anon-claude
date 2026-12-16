import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.SiegelThetaBounds.ThetaMapImages.WithReducibleLtAckRight
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H ValInvImpTheory MvPolynomial IdealMvPolynomialCondition_6
open SiegelModularVarieties.IntegralClosureBounds.hMap_9 (matrixInProof_99 matrixInProof_265 matrixMvPolynomial_2 matrixInProof_46)
open scoped IntermediateField

theorem forAllDataDetIdentity : ContainsSpecialLinearCondition_13 := fun D K R factorialBoundIdentity hr cl ⟨isOfFinOrderInProof_8, a₀, z₀, m, hm, c, hc, smImpl⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, a4Impl, -⟩ := PureShimuraBounds.K.ForAllDataInProof.detIdentity_2 R {z | IsAlgebraicSubringCondition R z} factorialBoundIdentity fun _ h => h
  have m0 : ℚ⟮isOfFinOrderInProof_8⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have tendstoGtAtTop : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have b1Impl : b ≤ A 1 R := hb.le
  rw [← hb] at a4Impl
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, IsAlgebraicSubringCondition R z → SiegelModularVarieties.IntegralClosureBounds.hMap_9.matrixInProof_9 g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : IsAlgebraicSubringCondition R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, q1Impl, q2Impl, rfl⟩ := a4Impl z h
    have q3Impl := fun i => (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral b _ (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (q2Impl i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (q3Impl i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨matrixMonomial (fun i k => matrixInProof_99 (matrixMvPolynomial_9 ?_)
      (matrixInProof_46 (matrixInProof_265 (matrixMvPolynomial_2 _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (q3Impl i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le q1Impl), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, coeffGtLePow a1 (monotoneIterateOfIdLeLtAckRightLe (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (smImpl Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      overSpec := fun σ x x' u e => Λ.overSpec σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ isOfFinOrderInProof_8))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear a4Impl a3 a1 a2 m0 smImpl hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine matrixInProof_46 (matrixMonomial (X := (R + 1) ^ K.r 3) (fun ν n => matrixInProof_99 (hg _ ((p1 P k').2 ν)).1 (submoduleMemCard _ fun i _ => matrixInProof_46
      (matrixInProof_265 (matrixMvPolynomial_2 _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.LeOrderSmulMonomialOneEqTheory.degreeIff.2 (dg ν n)).trans N.LeOrderSmulMonomialOneEqTheory.cardEqNcard).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end PureShimuraBounds.H
