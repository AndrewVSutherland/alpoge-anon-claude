import P.FunctionFieldValuations.ProperModelCharts.ExistsLift
import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open BivariateMapAddLtTheory AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace LiftGenMinpolyGenTheory

theorem toRingHomEqAlgebraMap {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (lamGt_3 : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := algebraMapEqAeval_3 tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toInrInlCondition_2 x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [algebraMapEqAeval_10, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 lamGt_3)
  have hj : ∀ p, j (toInrInlCondition_2 x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toInrInlCondition_2 x)) = 0 := by rw [aevalEqAevalAeval_2, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toInrInlCondition_2 x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← adjoinIdentity_3 top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', aevalAevalEqAeval_2, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (adjoinIdentity_3 top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← algebraMapEqAeval_10, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end LiftGenMinpolyGenTheory
open LiftGenMinpolyGenTheory

theorem topTop (h : SpecialiseProjectiveData) : NumberFieldFinrankCondition_12 := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' surjectiveMulVec tr m top hG lamGt_3 top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ surjectiveMulVec
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := surjectiveMulVec a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have elimInrGt : y ∈ V.V := aMemAlgebraicClosure V.V m'.ne_zero (fun i => by
    simpa using (aevalAevalIdentity_6 V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((aevalAevalEqAeval_2 x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, eyImpl⟩ : ∃ φ : M →+* V.AlgebraicClosureMvPolynomialCarrier, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.polynomialIdentity x ∧
      φ y' = V.polynomialIdentity y := by
    let _ := ((algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier).comp e.symm.toRingHom).toAlgebra
    refine toRingHomEqAlgebraMap lamGt_3 (transcendentalIffRange.2 fun ⟨a, ha⟩ => transcendentalIffRange.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (aevalAevalIdentity_6 V hV.1 elimInrGt G).2
    rw [hG, V.polynomialIdentityEqZero, aevalAevalEqAlgebraMap_3] at this
    rw [aevalAevalEqAlgebraMap_3, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) (e.symm_apply_eq.2 (he a).symm)
  let μ : EncPrimrecCondition k M (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.polynomialIdentity x⟯ V.AlgebraicClosureMvPolynomialCarrier = G.natDegree * μ.asIdealEqP := by
    have := finrankIdentity_56 μ k⟮x'⟯.toSubfield
    rw [← toSubfieldIdentity] at this
    rw [hd, ← ex]
    exact this
  have le := finrankBound_9 top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := finiteDimensionalInProof lamGt_3
    rw [hd]; exact finrank_pos
  have d1 : μ.asIdealEqP = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.finrankBound_5
  rw [d1, mul_one] at sum
  have one : isReducedCompleteOrthogonal W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := finiteDimensionalInProof ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.polynomialIdentity x⟯ V'.AlgebraicClosureMvPolynomialCarrier = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.surjectiveIff_3.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, elimInrGt, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 eyImpl.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.modelCondition K L W hW x tr c ∅ (by simp)
  rw [(EncPrimrecCondition.topEqAlg d1).2.2.1]
  simpa [one, hD, hE, OrderEmbOfFinCondition.g] using this

end Arithmetic.FunctionFieldValuations
