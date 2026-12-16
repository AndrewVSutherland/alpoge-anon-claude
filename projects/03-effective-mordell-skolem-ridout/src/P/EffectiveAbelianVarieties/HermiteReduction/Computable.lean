import P.EffectiveAbelianVarieties.HermiteReduction.AlgebraMapIdentity
import P.EffectiveAbelianVarieties.HermiteReduction.ValuePos

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights Module MvPolynomial IntermediateField

open private aevalNeZero_6 from P.EffectiveAbelianVarieties.LevelThetaRelations.KEqAlgebraMap

variable {g M : ℕ}

theorem lKInProof_2 (hM : 0 < M) (h₄ : 4 ∣ M) : MatrixSiegelCondition_56 g M hM (factorialInProof_66 g M) := by
  intro Ω mvPowerSeriesPderiv L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := algebraMapIdentity_134 hM.ne' h₄ hk Ω mvPowerSeriesPderiv L i y hy
  have := isPrimeInProof_8 (M := M) z.i mvPowerSeriesPderiv
  obtain ⟨K', _, _, π, ker⟩ := aevalNeZero_6 (L := L') (idealMvPolynomial_3 L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := subsetAdjoinIdentity_2 ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        idealMvPolynomial_3, idealMvPolynomial_3, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => evalIffNotMem _ mvPowerSeriesPderiv o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (evalIffNotMem _ mvPowerSeriesPderiv o)
  let _ : Algebra (intermediateFieldInProof_4 hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (intermediateFieldInProof_4 hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finiteDimensionalLeFinrank_2 (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldInProof_4 hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => algebraMapIntermediateField hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → CharZeroDerivationRankGermData g M =>
      ∏ j, algebraMap (intermediateFieldInProof_4 hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := sumDistinct_4 z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [factorialInProof_66, ← ht, show Fintype.card (CharZeroDerivationRankGermData g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computableInProof_81 : Computable₂ factorialInProof_66 := by
  have level : Computable fun x : ℕ × ℕ => factorialInProof_122 x.1 x.2 := by
    unfold factorialInProof_122
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (ComputableAlgebraicNumbers.affineHeightIdeal.mul Computable.snd (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.succImpl Computable.fst) base))
  have power := ComputableAlgebraicNumbers.affineHeightIdeal.pow base card
  have product := ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.comp level index) power
  exact product

end ExplicitAbelianVarieties
