import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem mulIdentity_1579.mulIdentity_1456 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) (la : DerivationValuationIdentityCondition) (lo : DerivationPlaceCondition) {k F : Type} [Field k]
    [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) {P : PlaceImpl k F} {z z' f : F} (hz : P.valuationIdentity z = 1)
    (hz' : P.valuationIdentity z' = 1) (hf : P.oneLeFinrank 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.aevalEqZero_4 z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.valuationEqWithZero] at hz
  have hValueNeZero_52 : z' ≠ 0 := fun h => by simp [h, P.valuationEqWithZero] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul hValueNeZero_52
  have hu : P.valuationIdentity u = 0 := by
    have := cl.unfoldVAdd k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.algebraMapInProof_11 cl (Or.inr hu.ge))).1
  have h2 : P.oneLeFinrank 1 (f * X.D u * u⁻¹) := by simpa using P.algebraMapInProof_3 cl.unfoldVAdd h1 (P.inrOrderIdentity cl u0 hu)
  have h3 : P.oneLeFinrank 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.algebraMapInProof_3 cl.unfoldVAdd (n := -1) (a := z⁻¹) (Or.inr (by rw [P.orderIdentity cl.unfoldVAdd z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.addNePadicValRat cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h3 (P.leTransInProof zero_le_one h2),
    (P.iffAlgebraMap cl (P.leTransInProof zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem matrixIdentityArrGt_4 : ArithmeticCondition_219 := by
  intro cl matrixIdentity_5 arrGt rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.valuationIdentity (cenImpl M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.rangeBound := fun x hx => by
    rw [finsuppIdentity_20] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).asIdealEqP := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [pushEqSum, finsuppEqSum_20 D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, pushIdentity_11, matrixIdentity_5.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, hvImpl, hrf⟩ := (finrankEqGenus cl matrixIdentity_5 arrGt rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (coeffIff_2 cl).2 fun P => by
      have h := (addIffMul co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.leTransInProof (le_of_eq ?_) h
      rw [Finsupp.add_apply, pushEqImage M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (matrixIdentity_5.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.rangeBound, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = hkjInProof S f (redPar M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [FintFieldAlgRedData.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact mulIdentity_1579.mulIdentity_1456 cl co la lo _ (hf γ).1 (γ.2.evalIdentity_6 cl.ratFunc_3) h
      rw [key β hβ, key _ (S.topMemRangeBound.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (valuationIdentityIffFinsupp cl co hz w).2 hw, fun i => by simpa [EtaleCoordinates.mvPolynomialEqEval_2] using hvImpl i, ?_⟩
  rw [← hrf]
  funext i
  simp [redInProof_2, EtaleCoordinates.ratFuncEqTop]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
