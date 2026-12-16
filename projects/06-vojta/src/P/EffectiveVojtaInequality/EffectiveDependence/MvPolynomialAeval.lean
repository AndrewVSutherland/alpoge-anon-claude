module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private lemma optionEquivLeftEqAeval_7 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom x).comp (optionEquivLeft κ ι).toRingEquiv.toRingHom =
      (aeval (fun o : Option ι => o.elim x z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C]
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private lemma aevalInProof_49 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin κ (Set.range z)) x) :
    (aeval (R := κ) z).toRingHom.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let S := Algebra.adjoin κ (Set.range z)
  have hmem : ∀ a : MvPolynomial ι κ, aeval z a ∈ S := by
    intro a
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z]
    exact ⟨a, rfl⟩
  let ψ : MvPolynomial ι κ →+* S := (aeval z).toRingHom.codRestrict S.toSubsemiring hmem
  have hψ : Function.Surjective ψ := by
    rintro ⟨s, hs⟩
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, rfl⟩
  have hlift : p ∈ Polynomial.lifts ψ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hψ _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  refine ⟨q, hqm, ?_⟩
  have hcomp : (algebraMap S K).comp ψ = (aeval z).toRingHom := by
    ext a <;> rfl
  rw [← hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

theorem mvPolynomialAeval_7 : MvPolynomialAlgebraicIndependent_2 := by
  intro κ K ι _ _ _ _ z x g P hz hx hP hdegImpl hPx
  classical
  let A := MvPolynomial ι κ
  let _ : Algebra A K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := hz
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hxA : IsIntegral A x := aevalInProof_49 z x hx
  have hQ : Polynomial.aeval x (optionEquivLeft κ ι P) = 0 := by
    rw [Polynomial.aeval_def]
    exact (optionEquivLeftEqAeval_7 z x P).trans hPx
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hxA hQ
  set m := minpoly A x
  let M := (optionEquivLeft κ ι).symm m
  have monicInProof_38 : optionEquivLeft κ ι M = m := AlgEquiv.apply_symm_apply _ _
  have hPowBound_76 : P = M * (optionEquivLeft κ ι).symm q := by
    rw [← map_mul, ← hq, AlgEquiv.symm_apply_apply]
  have hM0Impl : M ≠ 0 := by
    intro h
    exact hP (by rw [hPowBound_76, h, zero_mul])
  have hq0Impl : (optionEquivLeft κ ι).symm q ≠ 0 := by
    intro h
    exact hP (by rw [hPowBound_76, h, mul_zero])
  have hNatDegreeEqMinpoly : M.totalDegree ≤ g := by
    rw [hPowBound_76, totalDegree_mul_of_isDomain hM0Impl hq0Impl] at hdegImpl
    omega
  refine ⟨m, minpoly.monic hxA, ?_, ?_, minpoly.aeval A x⟩
  · rw [← monicInProof_38, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree M none).trans hNatDegreeEqMinpoly
  · intro k
    rw [← monicInProof_38]
    exact (totalDegree_coeff_optionEquivLeft_le (R := κ) (S₁ := ι) M k).trans hNatDegreeEqMinpoly

end Arithmetic.V.EffectiveForm.SizeCalculus
