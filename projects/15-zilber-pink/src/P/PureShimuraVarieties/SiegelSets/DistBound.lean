import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.DerivativeEstimates.RaMatrixMul

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.UpMapMulVecTheory
open PureShimura Matrix Complex Filter K PureShimura.L PureShimura.Z.submonoidCondition
open AutomorphicForms (StarCastGtCondition)
variable {D : Dt} {a : D.IsCompactIndLinearIndependentYData} {R b : ℕ}

instance instMaxInProof_2 {s : Sc} {i j k l : ℕ} {α : Type} [LstSubgroupCondition ℝ α] [mulIdentity s a.m k] [mulIdentity s D.n j] [∀ x y, mulIdentity s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : MvPolynomialCarrier_3 ℝ s f i] : valuationSubringInProof ℝ s (fun p => a.subringExt (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem natAbsLeSubgroup (a : D.IsCompactIndLinearIndependentYData) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem uniformPoints_8 (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (h : mvPowerSeries_3 D R) (l : A 300 R ≤ b) (c : SiegelSetBounds.CsImpl R a) : addSubgroupLam R b a := by
  have B := h.1
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl B
  have : Dd (sAImpl B) D 0 := ⟨h⟩
  have : mulIdentity (sAImpl B) a.m 0 := ⟨(natAbsLeSubgroup a).trans h.2.1.1⟩
  have : ∀ x y, mulIdentity (sAImpl B) (a.N x y).natAbs 0 := fun x y => .mulIdentityNatAbs (c.N x y)
  obtain ⟨ρ, realInProof_37, e⟩ := c.K
  have : mulIdentity (sAImpl B) ρ 0 := ⟨realInProof_37⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, p3Impl, primrecGtPair⟩ := c.grImpl
  have : ∀ i, K.CsImpl ℚ (sAImpl B) (π i) 0 := fun i => .sNeMass (p0 i)
  have R1Impl : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (ValInvImpTheory.addIdentity_4.trans_le (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by omega))).trans l
  have sq : ∀ {α : FlipCondition D.n ℚ}, MvPolynomialMatrixCondition ℚ ((sAImpl B).mvPolynomialInProof_3 20) α → subalgebraInProof_3 b α := fun q => powBoundInProof_34 (fun i j => q (i, j, ())) ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans l)
  have iso := primrecGtPair R (Nat.cast_pos.2 R1Impl)
  have k1Impl := top a p1 p3Impl R
  have sα : K.CsImpl ℚ (sAImpl B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 R1Impl).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact integralBound _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso k1Impl sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖matrixInProof_4 α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, StarCastGtCondition D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine asIdealIdentity_2 (ValInvImpTheory.factorialBound B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖matrixInProof_4 α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, StarCastGtCondition D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact mvPolynomialValuationSubring (sAImpl B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, U0Impl, hU⟩ := normLeMul_3 a
    obtain ⟨V, Vleft, hV⟩ := tj cn a
    obtain ⟨W, hW⟩ := isMaximalIffAlgebraMap a (by positivity) k1Impl
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 l2Impl expLeNorm logLeMul x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 R1Impl
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add expLeNorm ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.existsValuationSubringAlgebraMap.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le Vleft (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : ArithmeticActionCondition_2 D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (idealIdentity_28 g) fun j => powIdentity_103 γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z z1Impl => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := asIdealIdentity_2 (ValInvImpTheory.factorialBound B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.subringInProof_7 (a.subringExt z) x y)
      (by simp only [mk]; exact mvPolynomialValuationSubring (sAImpl B) 150) (by
        obtain ⟨η, hValuePos_3, O, -, o, k, -⟩ := matrixInProof_30 D 1 a a.K one_pos a.existsValuationSubringAlgebraMap.1 a.existsValuationSubringAlgebraMap.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z z1Impl
        refine k x (a.existsValuationSubringAlgebraMap.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (z1Impl j)) ((inv_pos.2 hValuePos_3).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ hValuePos_3).1 l]) (b := (sAImpl B).mvPolynomialInProof_3 151) ValInvImpTheory.addIdentity_4.le
    have z2Impl : ∀ j, -1 ≤ ((sAImpl B).mvPolynomialInProof_3 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (z1Impl j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z z2Impl
    exact ⟨y, q, oneLeCastForAllData (ValInvImpTheory.factorialBound B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((sAImpl B).mvPolynomialInProof_3 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.subringInProof_7 (a.subringExt z) x y → ‖y‖ ≤ p.2 ∧ ‖D.castGt (D.e2 (a.subringExt z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.castGt (D.e2 (a.subringExt z)) x‖)
      (by simp only [mk]; exact aMembership_2 (sAImpl B) 200) (algebraicIndependentEqZero cn a E) (fun t t' u _ l k x hx z z1Impl z2Impl => k x hx z z1Impl (z2Impl.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z z2Impl le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := powIdentity_103 1 (a.ind.ne_zero j)
      rwa [show idealIdentity ℝ (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [arithmeticAction, mulVec_mulVec, (idealIdentityIdentity γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.CsImpl ℚ (sAImpl B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(mvPolynomialPolynomial_2 a ν rfl).1, sq (integralBound _ 20)⟩, (mvPolynomialPolynomial_2 a ν rfl).2⟩

theorem distBound_5 (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) : subringConditionYPairCondition (casesZero F) :=
  fun _ R _ h l _ c => uniformPoints_8 cn matrixInProof_30 h ((powBoundInProof_5 g (by decide) R).trans l) c

end PureShimuraBounds.SiegelSetBounds.UpMapMulVecTheory
