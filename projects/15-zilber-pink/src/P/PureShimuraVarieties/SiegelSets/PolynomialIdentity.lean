import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.ExistsNeZeroInjective
import P.PureShimuraVarieties.SiegelSets.Matrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.ImpHidingTheory
open PureShimura PureShimura.Dt PureShimura.L Matrix Filter Topology
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
variable {D : Dt} {P γ : memPts D.n} {c c' : ℝ} {y : MatrixMvPolynomialCondition D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem polynomialIdentityEqFinrankBound (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (h : D.KillingFormToSubmoduleCondition P c y) : D.KillingFormToSubmoduleCondition (γ * P) c (arithmeticAction γ y) := ⟨TorCondition.aevalMemO a h.1, h.2.imp fun χ w => by
  have i := (idealIdentityIdentity (R := ℝ) γ).1
  have k := (R.mapMatrixInProof a.1).isKillingDistinct i
  have t := (R.mapMatrixInProof a.1).matrixInProof_21 (y := y) i
  convert w using 1
  change (idealIdentity ℝ (γ * P))ᵀ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L (matrixInProof_33 _ *ᵥ y)) * idealIdentity ℝ (γ * P) = (idealIdentity ℝ _)ᵀ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) * idealIdentity ℝ _
  rw [t, idealIdentityIdentity_2]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixInProof_33]
  rw [← mul_assoc (idealIdentity ℝ _⁻¹), (idealIdentityIdentity _).2, one_mul]⟩
theorem mulBoundInProof_14 (h : D.KillingFormToSubmoduleCondition P c y) (l : c' ≤ c) : D.KillingFormToSubmoduleCondition P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem relBound_49 (h : D.KillingFormToSubmoduleCondition P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.KillingFormToSubmoduleCondition P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have caImpl : Continuous (ad D.L ℝ) := (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (idealIdentity ℝ P)ᵀ * D.summableGtExp y * idealIdentity ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((caImpl.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    isOpenMemTarget (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.summableGtExp x).IsSymm := (TorCondition.posDefInProof m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem subringSubsetClosureMem {P : memPts n} (h : subringMvPolynomial a P) : subringMvPolynomial a P⁻¹ := fun i j => (h i j).symm
theorem mulIdentity_132 {P Q : memPts n} (h : subringMvPolynomial a P) (h' : subringMvPolynomial b Q) (l : n * (a * b) ≤ k) : subringMvPolynomial k (P * Q) := fun i j =>
  ⟨existsNeZeroInjective (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    existsNeZeroInjective (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem memPts_4 (h : 1 ≤ a) : subringMvPolynomial a (1 : memPts n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem polynomialIdentity (g : submoduleCompletion F) (isSymmEqFromRows : LieSubgroupCondition F) (leCiSupBddAboveRangeLe : sublatticeSub_2 F) : SubmoduleIsHomogeneousCondition (casesZero F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := ValuationSubringIsTranscendenc.at isSymmEqFromRows g s 0 1
  obtain ⟨-, -, e3Impl, e4⟩ := ValuationSubringIsTranscendenc.at isSymmEqFromRows g s 2 3
  have B1Impl := (ackBoundZeroLe g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (ValInvImpTheory.evalGtIdentity B1Impl (j := 0) (ValInvImpTheory.coeffEqSupport B1Impl (by decide)) le_rfl).trans (powBoundInProof_22 g R)
  have analyticAtInProof : R ≤ F^[2] R := J.ackBound_7 g (a := 0) (by decide) R
  have l2Impl : F^[2] R ≤ casesZero F R := powBoundInProof_31 g le_rfl
  have logLeMul : A 4 (F^[3] R) ≤ casesZero F R := (powBoundInProof_22 (k := 4) g R).trans (powBoundInProof_31 g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := ackBoundZeroLe g s 3
  have leCiSupBddAboveRangeLe := leCiSupBddAboveRangeLe D R _ s (J.sBound_6 g R)
  generalize F^[1] R = r at e1 e2 B1Impl l
  generalize F^[2] R = r' at e3Impl e4 l analyticAtInProof l2Impl
  generalize F^[3] R = b at e3Impl e4 logLeMul B nb
  generalize casesZero F R = x at l2Impl logLeMul leCiSupBddAboveRangeLe ⊢
  have tendstoGtAtTop : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B1Impl)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have b0Impl : 0 < b := lt_of_lt_of_le (by decide) B
  have q1Impl := ValInvImpTheory.evalGtIdentity B (j := 0) le_rfl le_rfl
  have q2Impl := ValInvImpTheory.finrankEqSubmodule B q1Impl (ValInvImpTheory.powIdentity_2 le_rfl)
  have q3Impl : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 nb) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B q1Impl (ValInvImpTheory.ad B (j := 0) le_rfl b0Impl)) q2Impl)).trans logLeMul
  have q4Impl : (b * b) ^ b ≤ x := (ValInvImpTheory.up q2Impl).trans logLeMul
  have auImpl : ∀ {M γ}, γ ∈ D.subMembership M → ArithmeticActionCondition_2 D.L D.y₀ γ := fun h => (((canonicalHeights D _).1 _).1 h).1
  have e1' := fun y m => (e1 y m).imp fun P u => relBound_49 (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 tendstoGtAtTop]; linarith)
  have e2' := mulBoundInProof_14 e2 (one_div_le_one_div_of_le tendstoGtAtTop (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (e4 M m0 m).elim fun f u => existsValuationSubringSubring (Γ := D.subMembership M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    e1' e2' (fun γ h y => ⟨_, fun _ => polynomialIdentityEqFinrankBound (auImpl h)⟩) f u (Z := fun k => subringMvPolynomial ((b * b) ^ k))
    (fun _ => memPts_4 (Nat.pow_pos (Nat.mul_pos b0Impl b0Impl))) fun k Q P P' y w u v => mulIdentity_132 w (e3Impl P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, leCiSupBddAboveRangeLe, fun M m0 m => ⟨(key M m0 (m.trans analyticAtInProof)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ mulIdentity_132 u (subringSubsetClosureMem v) q3Impl⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := e1' y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans analyticAtInProof)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, impCastLe w q4Impl, mulBoundInProof_14 (polynomialIdentityEqFinrankBound (auImpl (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 l2Impl))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans analyticAtInProof)).1 _ _ (polynomialIdentityEqFinrankBound (auImpl (inv_mem h)) e2')
    exact ⟨_, impCastLe (subringSubsetClosureMem w) q4Impl, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨auImpl d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end PureShimuraBounds.SiegelSetBounds.ImpHidingTheory
