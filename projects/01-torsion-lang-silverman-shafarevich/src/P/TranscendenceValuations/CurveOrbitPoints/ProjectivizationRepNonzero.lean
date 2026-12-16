import P.TranscendenceValuations.CurveOrbitPoints.Module
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open FunctionFieldHeights (asIdealEqP PlaceImpl)
theorem star {e : ℕ} (ψ : ProjectiveDynamics.EncPrimrecCondition AlgebraicClosureCarrier 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[AlgebraicClosureCarrier] Φ, (∀ u, asIdealEqP AlgebraicClosureCarrier (φ u) = e * asIdealEqP AlgebraicClosureCarrier u) ∧
    ∃ c ≠ 0, ∀ (G : addSubmonoidInProof AlgebraicClosureCarrier 1) d, G.IsHomogeneous d → φ (aeval sumIffAeval G) = c ^ d * aeval sumIffAeval (bind₁ ψ.F G) := by
  have h := aevalEqMul_3 ψ.hom (toD ψ e0).hYEqZero
  have n : aeval sumIffAeval (ψ.F 1) ≠ 0 := fun z => ψ.bindNeZero e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (gEqZero_5 (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval sumIffAeval (ψ.F 1))⁻¹ • fun i => aeval sumIffAeval (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← FunctionFieldHeights.placeIdentityFinsumCongrEq _ (inv_ne_zero n), hs] at h
  have t : Transcendental AlgebraicClosureCarrier s := FunctionFieldHeights.transcendentalIffAlgebraMap.2 fun c z => by
    rw [z, ht2Impl, algebraMapEqZero_6] at h
    exact (mul_pos (Nat.cast_pos.2 e0) valuePos_85).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[AlgebraicClosureCarrier] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have mvPolynomialInProof : (fun i => φ (sumIffAeval i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ valuePos_85.ne' ((FunctionFieldHeights.toAlgebraFinrankEq φ sumIffAeval).symm.trans (mvPolynomialInProof ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := FunctionFieldHeights.toAlgebraFinrankEq φ ![u, 1]
    rw [k, ht2Impl, ht2Impl, r] at this
    exact_mod_cast this
  · rw [FunctionFieldHeights.aevalIdentity_91, mvPolynomialInProof, ← hs, FunctionFieldHeights.mvPolynomialIdentity_14 g, aeval_bind₁]
theorem aevalLeCard (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → addSubmonoidInProof AlgebraicClosureCarrier 1) (D : ℕ) (T : Finset colIdentityMemValuationSubring),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval sumIffAeval (G i) = 0 → LinearIndependent AlgebraicClosureCarrier (fun i : Fin r => aeval sumIffAeval (G i.succ)) →
    (∀ i (a : colIdentityMemValuationSubring), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, asIdealEqP AlgebraicClosureCarrier (aeval sumIffAeval (G i) / aeval sumIffAeval (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((FunctionFieldHeights.ht AlgebraicClosureCarrier sumIffAeval).natAbs + (FunctionFieldHeights.aevalIdentity_3 AlgebraicClosureCarrier Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => natDegreeNeEval a.rep) (fun _ => 1) fun a _ => isHomogeneousInProof_9 _
  rw [← Finset.card_eq_sum_ones] at hL
  have hLNonneg := mt (gEqZero_5 hL) (Finset.prod_ne_zero_iff.2 fun a _ z => notFinCasesSimpAll (u := 0) a.rep_nonzero (by simp [z, EvalPderivCondition_2]))
  have c := FunctionFieldHeights.cardLeMul_3 hL hLNonneg (FunctionFieldHeights.placeInProof_8 hL hLNonneg).toFinset fun v hvImpl => (FunctionFieldHeights.placeInProof_8 hL hLNonneg).mem_toFinset.1 hvImpl
  have := (FunctionFieldHeights.divNeZeroIffLe (k := AlgebraicClosureCarrier) _ i 0).trans (FunctionFieldHeights.cardBound_188 (fun i => aeval sumIffAeval (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (FunctionFieldHeights.placeInProof_8 hL hLNonneg).toFinset fun v hvImpl => by
      obtain ⟨x, hx⟩ := v.aevalEqMvPolynomial valueNeZero_213
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep AlgebraicClosureCarrier x hx.1
      have k : ∀ i, v.valuationIdentity (aeval sumIffAeval (G i)) = D * v.logUniv_3 sumIffAeval := fun i => by
        have a : ¬ v.WithTopCondition (aeval sumIffAeval (G i)) (D * v.logUniv_3 sumIffAeval + 1) := fun a => hvImpl ((FunctionFieldHeights.placeInProof_8 hL hLNonneg).mem_toFinset.2
          ((hx.aevalIff_9 hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk AlgebraicClosureCarrier x hx.1) (by
            rw [← hu, Units.smul_def, mvPolynomialIdentity_13 (h i), (hx.aevalIff_9 (h i)).1 ((PlaceImpl.aevalIff_9 (h i)).2 a), mul_zero]))
            ((evalIff_10 (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (PlaceImpl.aevalIff_9 (h i)).1 (v.placeAeval sumIffAeval _)
        rw [PlaceImpl.valuationIdentityIff_4, not_or] at a
        have := (v.valuationIff_3 a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos valuePos_85, neg_abs_le (FunctionFieldHeights.aevalIdentity_3 AlgebraicClosureCarrier Φ), abs_nonneg (FunctionFieldHeights.aevalIdentity_3 AlgebraicClosureCarrier Φ), valuePos_85, Nat.cast_nonneg (α := ℤ) T.card]

end ProjectiveDynamics.CurveOrbitUltraproduct.U
