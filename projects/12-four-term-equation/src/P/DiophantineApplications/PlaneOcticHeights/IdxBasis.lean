import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace idxBasis

theorem mapSubMapMulGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    planeOctic (fun i => f (u i)) = f (planeOctic u) := by
  simp only [planeOctic, octicQuartic, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem finCasesMapOfNatGt_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    octicParam (f P.1, f P.2) = fun i => f (octicParam P i) := by
  funext i
  fin_cases i <;> simp [octicParam, map_ofNat]

end idxBasis

theorem idxBasis : AbcRelativeFixedDegreeCondition := by
  intro regularCondition_11 birationalInProof_70 F _ _
  obtain ⟨d, hd0Impl, hd⟩ := birationalInProof_70
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have hSubalgebraEndMembership : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero hd0Impl)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have supportInProof_11 : T.Finite := hSubalgebraEndMembership.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((hSubalgebraEndMembership.prod supportInProof_11).image octicParam).subset
    rintro _ ⟨u, ⟨h3, hsum, hPowIdentity_36, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : planeOctic (fun i => f (u i)) = 0 := by
      rw [idxBasis.mapSubMapMulGt, hPowIdentity_36, map_zero]
    obtain ⟨c, hc | ⟨P, hP, hcP⟩⟩ := (regularCondition_11 (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun hcP 3
        simp [h3, octicParam, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at hcP
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have oneLeExpExp : P.1 ∈ R := by
        by_contra hnr
        have hNeInProof : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP hNeInProof
          (fun i => by rw [← congrFun hcP i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (idxBasis.finCasesMapOfNatGt_3 f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun hcP i).symm
      refine ⟨P, ⟨oneLeExpExp, ?_⟩, hcP.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, oneLeExpExp, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end Arithmetic.PlaneOctic
