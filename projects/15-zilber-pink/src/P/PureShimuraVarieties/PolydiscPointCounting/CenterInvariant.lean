import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraBounds.PolydiscPointCounting.LtAbsMulVecAdd
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.SiegelSubdomainBounds.MumfordTateBounds.UnivPiFinset

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.OfNatLePowThreeTheory
open PureShimura PureShimura.L PureShimura.Dt Matrix Complex Finset
open SiegelModularVarieties (matrixInProof_33)

theorem singleIdentity_6 : LinearMapRangeCondition := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := SiegelModularVarieties.MumfordTateBounds.T.mulBoundInProof_53 (κ := Fin n) SiegelModularVarieties.kroneckerMapInProof (c := 1 / R) (by positivity) (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact SiegelOptimalBounds.integralBoundEqMin g ((SiegelOptimalBounds.Le.add (.subInProof_2 l) (.subInProof_2 l) : SiegelOptimalBounds.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact SiegelOptimalBounds.xBound_4 1 le_rfl)
  have m : ∀ A : FlipCondition n ℤ, matrixInProof_33 (U.det • A) = (U.det : ℝ) • matrixInProof_33 A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : matrixInProof_33 (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : FlipCondition n ℤ, matrixInProof_33 A * matrixInProof_33 B = matrixInProof_33 (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [SiegelOptimalBounds.addIdentity_3] at c
  have a := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.rBound 6 R)
  have y : SiegelOptimalBounds.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (SiegelOptimalBounds.polynomialIdentity_2 g ((SiegelOptimalBounds.Le.subInProof_2 le_rfl).mul (SiegelOptimalBounds.Le.mul .ackBound
    (((a 0).mul (a _)).mul (a _)))).mono).trans (submoduleSubfield_2 g (by unfold ContainsSpecialLinearImpl at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (SiegelOptimalBounds.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : Dt} {x x' y h f : MatrixMvPolynomialCondition D.n ℝ}
theorem comapIdentityIdentity_19 (y w : MatrixMvPolynomialCondition D.n ℝ) : isSaturatedComapDistinct D y (comapIdentity w) = w ⬝ᵥ D.summableGtExp y *ᵥ w := by
  rw [isSaturatedComapDistinct, ← comapIdentityEqOfReal]; simp [comapIdentity, dotProduct]
theorem appLeStep (x : MatrixMvPolynomialCondition D.n ℝ) : ∃ C : ℝ, ∀ v, isSaturatedComapDistinct D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.summableGtExp x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem evalEqZero (m : y ∈ pts D.L) (u w : MatrixMvPolynomialCondition D.n ℝ) : 2 * (w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.summableGtExp y *ᵥ u + w ⬝ᵥ D.summableGtExp y *ᵥ w := by
  have p : 0 ≤ (u + matrixInProof_21 D.L y *ᵥ w) ⬝ᵥ D.summableGtExp y *ᵥ (u + matrixInProof_21 D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.summableGtExp y *ᵥ b = b ⬝ᵥ D.summableGtExp y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.summableGtExp y)ᵀ = D.summableGtExp y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.summableGtExp y *ᵥ v = -(isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, matrixEqOne_6 m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, traceIdentityTraceMulCommEq u, traceIdentityTraceMulCommEq (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → MatrixMvPolynomialCondition D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem addLePow_7 {w : ℂ} (hx : x ∈ D.X) (p : D.subringInProof_7 (w • comapIdentity (r t)) x x') (q : D.subringInProof_7 (w • comapIdentity (r s)) x' y) : D.subringInProof_7 (w • comapIdentity (r u)) x y := by
  obtain ⟨A1, -, BallEncardCondition⟩ := comapIdentityConnectedComponentIn D
  have m : ∀ a, ad D.L ℂ (w • comapIdentity a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [matrixMapSmulEq, comapIdentityEqOfRealHom]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • comapIdentity (r s)) * ad D.L ℂ (w • comapIdentity (r t)) * ad D.L ℂ (w • comapIdentity (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • comapIdentity (r s))) (ad D.L ℂ (w • comapIdentity (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← mulIdentity_3, (hr s t s).1, valueEqZero])) _).smul_left _).smul_right _
  have := (((BallEncardCondition x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • comapIdentity (r s)) * D.e2 (w • comapIdentity (r t)) = D.e2 (w • comapIdentity (r u)) from (addEqMul_5 k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg toFunInvFun_2 (by rw [e, m, m, m, addIdentity_2, map_add, smul_add]))] at this
theorem linearMapAddApply (p : ElimInrCondition_2 (r s)) (q : ElimInrCondition_2 (r t)) : ElimInrCondition_2 (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => addLePow_7 e hr b c
theorem centerInvariant (g0Impl : ClosedConditionSubmoduleCondition_2) (k1Impl : submoduleMatrix_9) (s1 : matrixInProof_59) (p : ElimInrCondition_2 (r s)) (q : ElimInrCondition_2 (r t)) (T : ConstVarSaturationData (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine submoduleLog T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := g0Impl D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := appLeStep D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, constantZeroImpl, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ iteratedTower 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, mvPowerSeriesConstantCoeff_5, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using mvPowerSeriesConstantCoeff_5.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have b1Impl := (k1Impl D b _ G ((pow_three' _).trans (hr s s s).2) p τ mvPowerSeriesConstantCoeff_5.le _ a1.1 y a2).2
  have b2Impl := s1 D R _ h f y τ (le_trans G.smImpl.1 hR.1.1) ⟨G.smImpl.2.1.trans hR.1.1, fun i j k => (G.smImpl.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 mvPowerSeriesConstantCoeff_5.le (fun v => ((k1Impl D b _ G T.1 (linearMapAddApply e hr p q) τ mvPowerSeriesConstantCoeff_5.le _ x0 y (addLePow_7 e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have b3Impl := evalEqZero my ((τ * μ) • r s) w
  rw [comapIdentityIdentity_19] at b1Impl b2Impl
  have b4Impl := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans b2Impl
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at b4Impl
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at b3Impl
  rw [mul_assoc τ, hμ] at b3Impl
  have pointSubmoduleLePow : w ⬝ᵥ D.summableGtExp y *ᵥ w ≤ B * (1 + τ) := b4Impl
  nlinarith [mul_le_mul_of_nonneg_left b1Impl (sq_nonneg μ), mul_nonneg constantZeroImpl mvPowerSeriesConstantCoeff_5.le]
end

theorem matrixInProof_104 {h w : MatrixMvPolynomialCondition D.n ℚ} {l : ℤ} : DetSubmoduleCondition (isAdicCompleteIdeal h) l (isAdicCompleteIdeal w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [DetSubmoduleCondition, matrixIdentityMapNegEq_2, funext_iff, funext_iff]
  simp only [isAdicCompleteIdeal, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem isSl2TripleInProof (g0Impl : ClosedConditionSubmoduleCondition_2) (k1Impl : submoduleMatrix_9) (s1 : matrixInProof_59) : ColIdentityCondition := fun D R a N g s nlImpl p => by
  have q0 : matrixInProof_4 (0 : FlipCondition D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have logBound_4 : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [sumIdentity_2, sum_mul, mul_sum, (nlImpl.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (isAdicCompleteIdeal (∑ j ∈ s, N j)) *ᵥ isAdicCompleteIdeal (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (isAdicCompleteIdeal (∑ j ∈ s, N j)) * ad D.L ℝ (isAdicCompleteIdeal (∑ j ∈ t, N j)) * ad D.L ℝ (isAdicCompleteIdeal (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [matrixIdentityMapNegEq_2, sumIdentity_2, sum_mulVec, mulVec_sum, fun i j => (nlImpl.2.2 i j i).1, sum_const_zero, c0],
      by simp only [matrixIdentity_12, ← mulIdentity_4, logBound_4, q0]⟩
  have psImpl : ∀ t : Finset (Fin a), ElimInrCondition_2 (isAdicCompleteIdeal (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from rfl, smul_zero, e2, valueEqZero]
      simp
    | cons k t m ih =>
      have := linearMapAddApply (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, addIdentity_26]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have grpOverEqSpan : ∀ (u : Finset (Fin a)) h f, SpanBoundArithmeticActionCondition (∑ j ∈ u, N j) h f → ∀ t ⊆ u, DetSubmoduleCondition (isAdicCompleteIdeal h) 2 (isAdicCompleteIdeal (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := centerInvariant (u := u) (s := t) (t := u \ t) (h := isAdicCompleteIdeal h) (f := isAdicCompleteIdeal f) (by rw [← addIdentity_26, add_comm, sum_sdiff m]) hr g0Impl k1Impl s1 (psImpl _) (psImpl _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [matrixIdentityMapNegEq_2, T.2.1], by simpa only [DetSubmoduleCondition, Int.cast_ofNat] using (matrixInProof_104 (l := 2)).2 T.2.2.1,
        by simpa only [DetSubmoduleCondition, Int.cast_neg, Int.cast_ofNat, neg_smul] using (matrixInProof_104 (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [DetSubmoduleCondition, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := vanishingIdealIff g s nlImpl.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.subgroupInProof_24.polynomialIdentity_2 (k := 0) g ⟨_, B.elimEqAdd_3 _ fun j => matrixInProof_186 (nlImpl.2.1 j i), ((SiegelOptimalBounds.Le.subInProof_2 (j := 0) le_rfl).add (.subInProof_2 le_rfl)).pow
      (.subInProof_2 ((card_le_univ _).trans ((Fintype.card_fin a).trans_le nlImpl.1)))⟩) (fun k => (pow_three' _).trans (logBound_4 _ _ _))
    fun k h f T j m => matrixInProof_104.1 (grpOverEqSpan _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using grpOverEqSpan _ _ _ (H k).1 {j} (by simpa using m),
    fun j => matrixInProof_104.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨matrixInProof_104.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end PureShimuraBounds.PolydiscPointCounting.OfNatLePowThreeTheory
