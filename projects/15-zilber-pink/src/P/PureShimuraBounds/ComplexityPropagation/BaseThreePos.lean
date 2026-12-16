import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.RThreePos
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.GaloisActionOnPoints.NodalNatDegreeNodal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory.AndMaxSizeTheory
open PureShimura Matrix PureShimuraBounds.K PureShimuraBounds.ValInvImpTheory IntermediateField
open Z.AndMaxSizeTheory (mvPolynomialEqAeval existsIsUnitFactorial_2 valuationEqOne_3 degreeOfEqMinpoly inrLeCard)
open Module (finrank)
theorem addIdentityForAllData : ContainsSpecialLinearCardCondition_45 := fun κ κ' _ _ R G p q k η B n n' g h c s => addIdentity_4 (j := 1) (k := 2) ▸ ForAllDataInProof.affineHeightImpl κ κ' _ p q k η (factorialBound B) (powIdentity_2 n) (powIdentity_2 n') s
  ((ForAllDataInProof.intermediateFieldInProof_10 (κ → ℂ) (κ' → ℂ) R B (by simpa [contDiffAtEqFderiv, LstSubgroupCondition.ι] using n) (by simpa [contDiffAtEqFderiv, LstSubgroupCondition.ι] using n') _ g () p q h).2 c).1
theorem finrankStrictBound {R r r' : ℕ} (B : ContainsSpecialLinearImpl R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : ElimCardValuationSubringCondition R G) (j) :
    ElimCardValuationSubringCondition (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : mulIdentity (cardGt B) r 0 := ⟨h⟩
  have : mulIdentity (cardGt B) r' 0 := ⟨h'⟩
  have := logDet.subringLinearMap (s := cardGt B) g
  exact addSubmonoidImp B
theorem cardPolynomialIdentity : ContainsSpecialLinearCardCondition_17 := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, fkImpl, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  have totalDegreeEqElim : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', b1Impl, b3Impl, b2Impl, h1, t, t0, b4Impl⟩ := addIdentityForAllData _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (factorialBound B) (powIdentity_2 (by simpa)) (powIdentity_2 (by simpa)) (finrankStrictBound B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (matrixInProof_4 α *ᵥ arithmeticAction γ y + z) i /
      C'.θ 3 (matrixInProof_4 α *ᵥ arithmeticAction γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, b0Impl, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (mvPolynomialEqAeval ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (valuationEqOne_3 ⟨b, b0Impl, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [addIdentity_4] at b3Impl b4Impl
  replace b4Impl := fun i => (mul_assoc t (C'.θ 3 (matrixInProof_4 α *ᵥ y + z) j)⁻¹ (C'.θ 3 (matrixInProof_4 α *ᵥ y + z) i)).symm ▸ b4Impl (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans b1Impl, b3Impl.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (evalGtIdentity B le_rfl (powIdentity_2 totalDegreeEqElim)))))), ⟨mem y hy, b2Impl, b1Impl (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(b4Impl i).1, (b4Impl i).2.1, fun σ => ((b4Impl i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (monotoneIterateOfIdLeLtAckRightLe (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (b4Impl i).1 (b4Impl l).1
theorem baseThreePos_5 (colLeSpan : ContainsSpecialLinearCardCondition) : ContainsSpecialLinearSubalgebra := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((colLeSpan Unit _ (A 1 R) (fun u => ∃ v, MatrixCardCondition D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (factorialBound B) (P.starIdentity (factorialBound B) (k := 0)) (powIdentity_2 (by simpa)) (by
    generalize MatrixCardCondition D.X (C.θ 3) (C.θ 3) = G at g
    have : mulIdentity (cardGt B) (C.r 3) 0 := ⟨r⟩
    have := (logDet.subringLinearMap (s := cardGt B) g).comp
    exact addSubmonoidImp B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, MatrixCardCondition D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | matrixInProof_9 (A 9 (A 1 R)) f}, fun P h => AckLeAckLtAckRightTheory.matrixInProof_46 h.2 (addIdentity_4.trans_le (monotoneIterateOfIdLeLtAckRightLe (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, GaloisActionOnPoints.K.mvPolynomialIdentity_11 a, b x m, mul_zero])
    exact ⟨x, m, valuationEqOne_3 q e⟩
  · obtain ⟨s, s0, q⟩ := existsIsUnitFactorial_2 n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end PureShimuraBounds.MatrixNatCastNatAbsTheory.AndMaxSizeTheory
