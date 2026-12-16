import P.InvariantKernelsAndNorms.WeightFiltrations.PowEqRange
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmoduleSubmoduleSubMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.Count

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G.I
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U Filter Topology
open W (subgroupInProof_4 idealEqLog IsStarProjectionCondition)
open NormedSpace (exp)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof)
open scoped N.endInProof
open H (distBound_5 valuePos_19 canonicalHeightsMulNonneg)
open P (valuationSubringValuation arithmeticActionMembership mvPolynomialEqSum)
open AlgebraicCoordinates.K (subringGtMul subringGtPow subringGtMul_2 sumIdentity_26 subringGtInl subringInProof_38)
variable {D : Dt} {M k : ℕ}
theorem linearIndependentMemSubmodule (boundedDegreePolynomial : SubringBaseCondition) (ir : D.MvPolynomialEvalCondition_6 D.X) (M0 : 0 < M) (M3Impl : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.subringInProof_4 M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨_ | j, j0Impl, hj⟩ := B.full
  · cases j0Impl
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 using fun i => (hj k _).1 (add_one_mul j k ▸ subringGtMul (subringGtPow (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (IsNoetherianRingIsAlgebraicCondition i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (sumIdentity_26 s fun i _ => subringGtMul_2 (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← valuationSubringInProof_4 _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem mvPolynomialCondInr (boundedDegreePolynomial : SubringBaseCondition) (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (nu : PrimrecPrimrecRelCondition_2) (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (isUnitMemMaximalIdeal : CardMatrixConditionCondition) (algebraMapInProof_10 : MatrixConditionLieCondition) (up : FinrankAddSubgroupCondition) (valuationSubringInProof_2 : DetCardCondition) :
    InvariantKernel.SubmoduleSubmoduleSubringCondition := fun n => by
  obtain ⟨c₂, k, mvPolynomialInProof, condInr⟩ := powEqRange withLpEqStar nu mvPolynomialInProof_15 algebraMapInProof_10 (P.addBoundNonnegOfMulNonnegLeft distBound_5 addBound_2) n
  obtain ⟨c₁, isUnitMemMaximalIdeal⟩ := (isUnitMemMaximalIdeal n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 M3Impl => ?_⟩
  obtain ⟨𝒯, -, isUnitMemMaximalIdeal⟩ := isUnitMemMaximalIdeal D X l sp dX l
  obtain ⟨Φ, condInr⟩ := condInr D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have M1Impl : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, existsEqNegOfNatSmul, z1Impl, z2Impl⟩ := linearIndependentMemSubmodule (D := D) boundedDegreePolynomial ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => yMemSubmodule : D.submoduleSubmodule ⊤ D.y₀ = D.X) ▸
    (addBound_3 D ⊤ _ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩).2.2.2.2.2.2.2.1) M1Impl (M3Impl.trans M2) k
  choose A hA using fun (γ : D.subMembership 3) i => z2Impl _ (((P.addBoundIdeal distBound_5 addBound_2 canonicalHeights D).2.2 γ k _ (canonicalHeightsMulNonneg γ.2)).2.1 _ (z1Impl i))
  have j0Impl := fun (γ : D.subMembership 3) y (m : y ∈ D.X) => pow_ne_zero k (valuationSubringValuation distBound_5 (canonicalHeightsMulNonneg γ.2) m).1
  replace hA : ∀ γ : D.subMembership 3, ∀ y ∈ D.X, z (arithmeticAction γ.1 y) = D.castGt (adjoinEqA D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (j0Impl γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.subMembership 3) (B : FlipCondition r ℂ), (∀ y ∈ D.X, z (arithmeticAction γ.1 y) = D.castGt (adjoinEqA D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 existsEqNegOfNatSmul _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (j0Impl γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.subMembership 3, γ.1 ∈ D.subMembership M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (z1Impl i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.subMembership 3 →* (FlipCondition r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.arithmeticActionIdentity_4, hA γ _ (arithmeticActionMembership (canonicalHeightsMulNonneg δ.2) m), hA δ y m, B.castMatrix_2, (valuationSubringValuation distBound_5 (canonicalHeightsMulNonneg δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨M1Impl.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.subMembership 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨canonicalHeightsMulNonneg γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, valuationSubringInProof_2⟩ := valuationSubringInProof_2 r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => subringInProof_38 ⟨?_, fun δ a y m => ?_⟩ M3Impl, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right M1Impl (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (subringGtInl _ fun g _ => sumIdentity_26 _ fun i _ => subringGtMul_2 _ (z1Impl i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have cbImpl : ∀ v : MatrixMvPolynomialCondition r ℂ, ∃ C : ℝ, ∀ b : MatrixMvPolynomialCondition r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 existsEqNegOfNatSmul).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ cbImpl using cbImpl
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := isUnitMemMaximalIdeal y m
  obtain ⟨E, E1Impl, E2, E3⟩ := condInr T M' y x h S (M3Impl.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := z2Impl E E1Impl
  have tendstoGtAtTop : 0 ≤ InvariantKernel.matrixZMod D y x := div_nonneg (mul_pos (valuePos_19 m) (valuePos_19 S.pt.2.1.1)).le (sq_nonneg _)
  have finrankEqProd : ∀ k f, idealEqLog D k f y * √(InvariantKernel.matrixZMod D y x ^ k) = ‖f y‖ * √(cardEqT D y * InvariantKernel.matrixZMod D y x) ^ k := fun k f => by
    have := (valuePos_19 m).le
    rw [idealEqLog, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have k1Impl := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have k2Impl : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ cbImpl _ b fun u a => hb u a ▸ (E3 u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have k3 := (valuationSubringInProof_2 (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [finrankEqProd] at k1Impl E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right k2Impl (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul k1Impl (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left k3 (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end PureShimura.AutomorphicForms.G.I
