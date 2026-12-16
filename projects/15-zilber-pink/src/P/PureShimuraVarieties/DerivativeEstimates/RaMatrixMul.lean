import P.PureShimuraVarieties.DerivativeEstimates.LinearIndependentEqInl
import P.PureShimuraVarieties.DerivativeEstimates.RankMulEqLeftOfIsUnitDetIsUnitDet

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.UpMapMulVecTheory
open PureShimura Matrix Complex Filter Topology Metric PureShimura.L PureShimura.Z.submonoidCondition
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open AutomorphicForms (StarCastGtCondition cardEqT)
variable {D : Dt} (cn : AutomorphicForms.BasisAevalIdentityCondition) (a : D.IsCompactIndLinearIndependentYData)

theorem isMaximalIffAlgebraMap {T : FlipCondition D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (k1Impl : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.valuationLePow
  obtain ⟨U, hU⟩ : ∃ U : MatrixMvPolynomialCondition D.n ℝ →L[ℝ] MatrixMvPolynomialCondition D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have k2Impl : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, k1Impl, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b k2Impl
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, k2Impl, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have e5 := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at e5
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → FlipCondition D.n ℚ} (p1 : ∀ j, π 4 *ᵥ zeroLocusGt (a.N j) = zeroLocusGt (a.N j)) (p3Impl : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    matrixInProof_4 (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, p3Impl, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, p3Impl, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = isAdicCompleteIdeal (zeroLocusGt (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, matrixIdentity_8, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [isAdicCompleteIdeal]

theorem mvPolynomialPolynomial_2 (ν : Fin a.m → ℚ) {α : FlipCondition D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.subsemiringDep D α ∧ ∀ z x y, D.subringInProof_7 (a.subringExt z) x y → D.subringInProof_7 (a.subringExt fun j => z j + ν j) x (matrixInProof_4 α *ᵥ y) := by
  have aMembership : ∀ x : MatrixMvPolynomialCondition D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.subringExt fun j => ν j) := by
    rw [e, map_add, map_add, map_one, Dt.e2, show (a.subringExt fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.sum_apply], ← aMembership, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (matrixInProof_4 α).map ofReal = D.e2 (a.subringExt fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have auImpl := AutomorphicForms.Y.subringExt_2 comapIdentityConnectedComponentIn a fun j => ν j
  have gMemIdeal : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact AutomorphicForms.Y.yIdentity_3 (g := matrixInProof_4 α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => auImpl.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, gMemIdeal⟩, fun z x y h => ⟨gMemIdeal y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, aMembership, aMembership, e1, auImpl.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.subringExt fun j => ν j) * D.ofRealIdentity_2 y = D.ofRealIdentity_2 (matrixInProof_4 α *ᵥ y) * D.e2 (a.subringExt fun j => ν j) := by
    rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, ← AutomorphicForms.Y.ofRealEqComapIdentity_3, e2]; exact auImpl.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (comapIdentityConnectedComponentIn D).2.1, ← AutomorphicForms.Y.ofRealEqComapIdentity_3, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.natDegreeNeEval_2 (matrixInProof_4 α *ᵥ y) * D.e2 (a.subringExt fun j => ν j) = D.e2 (a.subringExt fun j => ν j) * D.natDegreeNeEval_2 y by
      rw [Dt.natDegreeNeEval_2, Dt.natDegreeNeEval_2, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem tj : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y →
    ∀ h, StarCastGtCondition D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, subalgebraInProof_4, hE⟩ := normLeComapIdentity (D := D)
  have cbImpl : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (cbImpl _ AutomorphicForms.P.mvPolynomialEqSum)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h comapInProof_2 hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', aevalMemSubmodule, ra', e, hg⟩ := mulIdentity_64 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [MvPolynomialIsHomogeneousCondition.singleIdentity_3 ra'.1.2 e']
    exact powEqZero e (by rw [AutomorphicForms.Y.castRingHomIdentity_2, ← map_pow, pow_three', (a.mvPolynomialNeAeval j j j).2, map_zero])
  have lamInProof_81 : ad D.L ℂ (comapIdentity (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [comapIdentityEqOfRealHom]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (oneLeFderiv cbImpl lamInProof_81 z (metricStrictBound a t0 hx aevalMemSubmodule ra' e' (by rw [hg]; exact ht) j)) subalgebraInProof_4.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (detMulMulVecMulVec comapInProof_2 aevalMemSubmodule) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := sumLeMul_2 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have k2Impl := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at k2Impl
  linarith [norm_nonneg (h *ᵥ y)]

theorem algebraicIndependentEqZero {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.subringInProof_7 (a.subringExt z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.subringInProof_7 (a.subringExt z) x y →
      ‖y‖ ≤ u ∧ ‖D.castGt (D.e2 (a.subringExt z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.castGt (D.e2 (a.subringExt z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ AutomorphicForms.P.mvPolynomialEqSum).2.2.2.2
  have zeroLocusGt : Continuous fun z => D.e2 (a.subringExt z) := AutomorphicForms.P.continuousInProof_5.comp (by unfold Dt.IsCompactIndLinearIndependentYData.subringExt; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.existsValuationSubringAlgebraMap.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.subringInProof_7 (a.subringExt p.2) p.1 y :=
    fun p m => ⟨a.existsValuationSubringAlgebraMap.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have cjImpl : ∀ G : MatrixMvPolynomialCondition D.n ℂ × (Fin a.m → ℂ) → FlipCondition D.n ℂ, Continuous G →
      ContinuousOn (fun p : MatrixMvPolynomialCondition D.n ℝ × _ => ‖D.castGt (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (AutomorphicForms.P.continuousInProof_5.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((continuousContinuous D).1 _ AutomorphicForms.P.mvPolynomialEqSum).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := cjImpl (fun p => D.e2 (a.subringExt p.2)) (zeroLocusGt.comp continuous_snd)
  have c2 := cjImpl (fun p => D.e2 (-star p.1) * (D.e2 (a.subringExt (-p.2))).map star * D.e2 (a.subringExt p.2))
    (((AutomorphicForms.P.continuousInProof_5.comp continuous_fst.star.neg).matrix_mul ((zeroLocusGt.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (zeroLocusGt.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.subringInProof_7 (a.subringExt z) x y → 0 < ‖D.castGt (D.e2 (a.subringExt z)) x‖ ∧ cardEqT D y * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ 2 =
      ‖D.castGt (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.subringExt (-z))).map star * D.e2 (a.subringExt z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (AutomorphicForms.Y.subringExt_2 comapIdentityConnectedComponentIn a z) x hx y q
    have i : (D.e2 (a.subringExt (-z))).map star * (D.e2 (a.subringExt z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (comapIdentityConnectedComponentIn D).2.1 a (-z) z, neg_add_cancel, show a.subringExt 0 = 0 by simp [Dt.IsCompactIndLinearIndependentYData.subringExt], AutomorphicForms.Y.oneIdentity_12]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z z1Impl z2Impl y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 z2Impl, Set.mem_iInter.2 z1Impl⟩, rfl⟩).trans l
  obtain ⟨k1Impl, k2Impl⟩ := k x (a.existsValuationSubringAlgebraMap.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← k2Impl, mul_div_mul_right _ _ (pow_pos k1Impl 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 k1Impl
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ k1Impl).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end PureShimuraBounds.SiegelSetBounds.UpMapMulVecTheory
