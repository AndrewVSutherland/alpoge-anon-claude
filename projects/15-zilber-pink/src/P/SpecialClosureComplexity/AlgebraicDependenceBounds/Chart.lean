import P.SpecialClosureComplexity.AlgebraicDependenceBounds.UncurryIsWeightedHomogeneous

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.K
open Matrix MvPolynomial W W.LtPowSelfAddOneLeExpTheory A Filter Topology

variable {D : Dt} {M w r Δ Y : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
  {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem linearIndependentMemSubmodule (E : RankMatrixCondition D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ existsFderivContDiff D, ∃ x : MatrixMvPolynomialCondition D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.subringInProof_4 M k (x · i)) ∧ ∀ f, D.subringInProof_4 M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, hJImpl⟩, h1⟩ := sumIdentity_56 (fun (y : D.X) (f : {f // D.subringInProof_4 M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J hJImpl ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : subalgebraInProof_5 D β cd) (E : RankMatrixCondition D M w z Δ)
include c E
theorem subalgebraInProof_5.algebIdentity [Fintype σ] (bs : SubringBaseCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (pr : InvariantKernel.ClosureRangeCondition) (sd : IsOpenDifferentiableOnCondition_4) (S : IsSymmSubCondition M w z wt u ι) (hd : TotalDegreeTopCondition D.X wt u (existsFderivContDiff D) Y)
    (finsuppStrictBound : ∀ o, 0 < wt o) {lam : ℂ} (analyticAtInProof : lam ≠ 0) (G : (Fin (existsFderivContDiff D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (existsFderivContDiff D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * pderivDivisibility D β (sAImpl z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D * (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D * (w * (existsFderivContDiff D + 1) + 1)) * wt o < N)
    (hm : w * (existsFderivContDiff D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (existsFderivContDiff D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ existsFderivContDiff D * (w * (existsFderivContDiff D + 1) + 2) ∧ ∀ A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ ZcImpl D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = sAImpl z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, a4Impl⟩ := c.pderivDivisibilityNeZero E pr sd hy
  have h0 := xMemT_2 E E.pos.2.1 S a1
  let g : (Fin (existsFderivContDiff D + 1) × Fin r → ℂ) → Option (Fin (existsFderivContDiff D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (sAImpl z a.curry y 0) * isHomogeneousMemAlgebraMap ι (a.curry j) - C (sAImpl z a.curry y j) * isHomogeneousMemAlgebraMap ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (valuationSubringInProof_3 (w * (existsFderivContDiff D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.isHomogeneousMemAlgebraMap _).C_mul _).sub ((S.isHomogeneousMemAlgebraMap _).C_mul _)]
  have hk : ∀ o : Option (Fin (existsFderivContDiff D + 1)), valuationSubringInProof_3 (w * (existsFderivContDiff D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have varLocalHeight := fun (j : Fin (existsFderivContDiff D + 1)) (x : Fin r → ℂ) => isHomogeneousInProof_49 (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.aevalEquivEqMinpoly E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (existsFderivContDiff D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.comapIdentity_2 bs totalDegreeIffEval E S (S.isHomogeneousMemAlgebraMap (A 0)) (by simpa only [evalIdentity_69, S.eq] using a3) v1
      (by rw [evalIdentity_69, v3]; exact one_ne_zero)
    have gLePow : ∀ j, l * sAImpl z A x j = (Fin.cons 1 0 : Fin (existsFderivContDiff D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have isDedekindDomainHeightOneSpectrum := mul_ne_zero_iff.1 ((gLePow 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ isDedekindDomainHeightOneSpectrum.1) ?_ ((NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero analyticAtInProof (pow_ne_zero _ (a4Impl x hx (fun j =>
      (mul_eq_zero.1 (gLePow j.succ)).resolve_left isDedekindDomainHeightOneSpectrum.1) isDedekindDomainHeightOneSpectrum.2)))
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := idealMembership_2 hd g _ hg (w * (existsFderivContDiff D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (existsFderivContDiff D + 1) → Fin r, C (pderivDivisibility D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (existsFderivContDiff D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.pderivDivisibilityGt (fun i => (E.isHomogeneousIdentity i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((varLocalHeight 0 (z y)).mul (varLocalHeight j (z x))).sub ((varLocalHeight j (z y)).mul (varLocalHeight 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, evalIdentity_69, S.eq, mul_comm]⟩) N hk A.uncurry (logPos_2 _ _ N (fun o => by
    obtain ⟨n', n2Impl, H', h4, h5, -⟩ := c.aevalEquivEqMinpoly E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := aevalEqZero_2 (Ideal.span (Set.range fun p => polynomialMvPolynomial_6 D.X wt u (g A.uncurry p))) h1 (aevalEqZero_14 _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show polynomialMvPolynomial_6 D.X wt u (C (sAImpl z A y 0) * isHomogeneousMemAlgebraMap ι (A j.succ) - C (sAImpl z A y j.succ) * isHomogeneousMemAlgebraMap ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.finrankEqSubmodule (finsuppStrictBound o) _ _ (aevalEqZero_14 _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul n2Impl (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => q1Impl (by rw [e, map_zero]), q2Impl, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, b1Impl, b2Impl⟩ := comp (hg _) h4 hk (q3Impl _ hB _ h4)
  have h5 := evalEqZero_36 (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (b1Impl p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, b2Impl x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * isHomogeneousMemAlgebraMap ι (B _) - C _ * isHomogeneousMemAlgebraMap ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, evalIdentity_69, evalIdentity_69, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem subalgebraInProof_5.valueNeZero_33 {A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ} (h : AddSubgroupEncardCondition z A) (hy : y ∈ D.X) : sAImpl z A y ≠ 0 := by
  refine fun e => valueNeZero_12 E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.aevalEquivEqMinpoly E (mulOneSubring E) (asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 (mulOneSubring E).isHomogeneousIdentity le_rfl)
    (xMemT_2 E E.pos.2.1 (mulOneSubring E) h) ((mulOneSubring E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.finrankEqSubmodule one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def derivLogDeriv {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem subalgebraInProof_5.algebraMapLeMul (bs : SubringBaseCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (pr : InvariantKernel.ClosureRangeCondition) (sd : IsOpenDifferentiableOnCondition_4) {lam : ℂ} (analyticAtInProof : lam ≠ 0) (y1Impl : Δ * M ^ D.n ^ 2 * w ^ existsFderivContDiff D ≤ Y)
    (y2 : w * (existsFderivContDiff D + 1) + 1 ≤ Y) (hRLeY : r ≤ Y) (maxInProof : Δ * M ^ D.n ^ 2 * (w * (w * (existsFderivContDiff D + 1) + 1) + 1) ^ existsFderivContDiff D ≤ Y)
    (Ξ : Finset (MatrixMvPolynomialCondition D.n ℝ)) (powerSeriesCoeff_13 : ↑Ξ ⊆ D.X) : ∃ A : Fin (existsFderivContDiff D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * derivLogDeriv (existsFderivContDiff D) Y) ∧
      AddSubgroupEncardCondition z (fun j i => A j i) ∧ ∃ n ≤ Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D, ∃ H, subringInProof_17 (w * (existsFderivContDiff D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (valuationSubringInProof_3 (w * (existsFderivContDiff D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * pderivDivisibility D β (sAImpl z fun j i => A j i) y ^ w) (sAImpl z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (sAImpl z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, x2Impl⟩ := linearIndependentMemSubmodule E (w * (w * (existsFderivContDiff D + 1) + 1))
  have S : IsSymmSubCondition M w z (Sum.elim 1 fun _ => w * (existsFderivContDiff D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(mulOneSubring E).isHomogeneousIdentity _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 S.isHomogeneousIdentity y1Impl
  choose a ha using fun A => x2Impl _ (subringGtMul_2 lam (subringGtPow (subringPderivDivisibility_2 pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (existsFderivContDiff D + 1) + 1) (isHomogeneousMemAlgebraMap (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (existsFderivContDiff D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (isHomogeneousMemAlgebraMap .inr (a A)) = lam * pderivDivisibility D β (sAImpl z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (evalIdentity_69 _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D = n₀
  have e1 : derivLogDeriv (existsFderivContDiff D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ existsFderivContDiff D * (Y + 1) := by rw [← hn]; rfl
  have ContainsSpecialLinearPtsCondition : 0 < Y := by omega
  choose! q q0 q1Impl q2Impl using fun y hy => c.algebIdentity E bs totalDegreeIffEval pr sd S hd (fun o => by cases o <;> simp) analyticAtInProof _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) ContainsSpecialLinearPtsCondition
      simpa using add_le_add hRLeY (Nat.mul_le_mul (r1.trans maxInProof) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.existsProj E
  obtain ⟨p, p0, p1, p2⟩ := c.existsMvPolynomialEval_2 E y1Impl h0
  obtain ⟨A, a1, a2⟩ := normLePow _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (powerSeriesCoeff_13 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have singleMembership := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.aevalEquivEqMinpoly E S hd (xMemT_2 E E.pos.2.1 S singleMembership) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), singleMembership, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (q1Impl y (powerSeriesCoeff_13 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (hRLeY.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ContainsSpecialLinearPtsCondition)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := powerSeriesCoeff_13 (Finset.mem_coe.2 hy)
    have gLePow : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = sAImpl z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := q2Impl y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 gLePow v2
    have h5 := c.valueNeZero_33 E singleMembership hy'
    exact h5 (funext fun j => (gLePow j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def pointSubmoduleLePow (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * b4Impl e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * derivLogDeriv e Y * Y) + B)) +
  (L + 2 * derivLogDeriv e Y * Y) + Y * (e + 1) ^ e * Y
theorem subalgebraInProof_5.chartImpl (bs : SubringBaseCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (pr : InvariantKernel.ClosureRangeCondition) (sd : IsOpenDifferentiableOnCondition_4) (evalEqFderiv : SubringCharZeroCondition) {lam : ℂ} {Q : ℕ} {B : ℝ} (constantZeroImpl : 0 ≤ B)
    (hL : submoduleRatFunc D M w z β lam Q B) (y1Impl : Δ * M ^ D.n ^ 2 * w ^ existsFderivContDiff D ≤ Y) (y2 : w * (existsFderivContDiff D + 1) + 1 ≤ Y) (hRLeY : r ≤ Y)
    (maxInProof : Δ * M ^ D.n ^ 2 * (w * (w * (existsFderivContDiff D + 1) + 1) + 1) ^ existsFderivContDiff D ≤ Y) (hQ : Y * (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D * Y) ≤ Q)
    (Ξ : Finset (MatrixMvPolynomialCondition D.n ℝ)) (powerSeriesCoeff_13 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : pointSubmoduleLePow (existsFderivContDiff D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, EtaleCoordinates D z Ξ B' s 𝔇 ∧ (∃ h, submoduleInProof_53 D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B' d ∧
      SubmoduleMvPolynomialCondition D.X B' (w * (existsFderivContDiff D + 1) + 1) (fun y => d * (lam * pderivDivisibility D β s y ^ w)) s := by
  classical
  obtain ⟨-, analyticAtInProof, S, s1, s2⟩ := hL
  obtain ⟨A, a1, singleMembership, n, n1, H, h1, h2, h3⟩ := c.algebraMapLeMul E bs totalDegreeIffEval pr sd analyticAtInProof y1Impl y2 hRLeY maxInProof (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset AutomorphicForms.P.mvPolynomialEqSum powerSeriesCoeff_13)
  have finsuppStrictBound := E.pos.2.2.2.1
  have intermediateFieldSubsetAdjoin_3 : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have hMap_4 : (1 : ℝ) ≤ Y := by exact_mod_cast finsuppStrictBound.trans_le intermediateFieldSubsetAdjoin_3
  have hLNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [pointSubmoduleLePow, show derivLogDeriv (existsFderivContDiff D) (Y : ℝ) = (derivLogDeriv (existsFderivContDiff D) Y : ℕ) by simp [derivLogDeriv], show (Y : ℝ) * (existsFderivContDiff D + 1) ^ existsFderivContDiff D =
    (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) by simp] at hB
  generalize derivLogDeriv (existsFderivContDiff D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have b1Impl : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ hRLeY
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize hB2 : (Y : ℝ) * ((existsFderivContDiff D + 1) * B₁ + B) = B₂ at hB
  have b2Impl : B₁ + B ≤ B₂ := by
    have : 0 ≤ existsFderivContDiff D * B₁ := by positivity
    rw [← hB2]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) hMap_4)
  set s := sAImpl z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.subringInProof_4 M w (s · j) := subringInProof_104 E _
  have submoduleInProof_37 : D.subringInProof_4 M (w * (existsFderivContDiff D + 1) + 1) (pderivDivisibility D β s) := subringPderivDivisibility_2 pr E c.bs _
  have subgroupInProof_16 := subringGtMul_2 lam (subringGtPow submoduleInProof_37 w)
  have smImpl : ∀ k a, D.subringInProof_4 M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, PowLePowRightOneLeTwoCondition B (l * z y i)) → (∀ J, PowLePowRightOneLeTwoCondition B (l ^ (w * (existsFderivContDiff D + 1) + 1) *
      (lam * pderivDivisibility D β (fun x => z x ∘ J) y ^ w))) → PowLePowRightOneLeTwoCondition B₂ (l ^ k * a y)) → subringInProof_5 D.X (valuationSubringInProof_3 k) (fun y o => o.elim (a y) (s y)) (existsFderivContDiff D) Y
        (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D * Y) B₂ := fun k a ha h => by
    refine c.smImpl E E.pos.2.1 finsuppStrictBound (fun o => ?_) s1 ((Nat.mul_le_mul_right _ intermediateFieldSubsetAdjoin_3).trans hQ) (fun y hy => ?_) y1Impl
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, l2Impl, expLeNorm⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l l2Impl expLeNorm
      | some j =>
        have := ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => l2Impl i) (a2 j)) b2Impl
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := dNeCoeff (smImpl _ _ subgroupInProof_16 fun y hy l _ expLeNorm => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (existsFderivContDiff D + 1) + 1) * lam) finsuppStrictBound
    have := ConsInjectiveIffLinearIndependentTheory.pow (ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval (B' := (existsFderivContDiff D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (existsFderivContDiff D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * pderivDivisibility D β (fun x => z x ∘ J) y) (fun J _ => natAbsInProof_3 finsuppStrictBound constantZeroImpl (by rw [mul_pow, hζ, mul_assoc]; exact expLeNorm J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.pderivDivisibilityGt (fun i => (E.isHomogeneousIdentity i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine ConsInjectiveIffLinearIndependentTheory.mono (by simpa [mul_left_comm] using this) ?_
    rw [← hB2]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (b4Impl (existsFderivContDiff D) (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) Y B₂) d ∧
      SubmoduleMvPolynomialCondition D.X (b4Impl (existsFderivContDiff D) (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', n2Impl, H', h4, -, h5, -⟩ := c.aevalEquivEqMinpoly E (mulOneSubring E) (asIdealEqP E E.pos.2.1 finsuppStrictBound (mulOneSubring E).isHomogeneousIdentity y1Impl) (xMemT_2 E E.pos.2.1 (mulOneSubring E) singleMembership)
      ((mulOneSubring E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := dNeCoeff (smImpl 1 _ ((mulOneSubring E).isHomogeneousIdentity i) fun y _ l l2Impl _ => ConsInjectiveIffLinearIndependentTheory.mono (by simpa using l2Impl i) (by linarith))
      (by linarith) h4 n2Impl (finsuppStrictBound.trans_le intermediateFieldSubsetAdjoin_3) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have n2Impl : ((n * (w * (existsFderivContDiff D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have b3Impl : 0 ≤ b4Impl (existsFderivContDiff D) (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [b4Impl]; positivity
  generalize b4Impl (existsFderivContDiff D) (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 b3Impl
  have toNNRealSubmodule := (Nat.cast_nonneg _).trans n2Impl
  have pointSubmoduleLePow : 0 ≤ Y * B₄ := by positivity
  have t3Impl : ∀ U : Finset (Fin r), PowLePowRightOneLeTwoCondition (Y * B₄) (∏ i ∈ U, t i) := fun U => ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.inlMemInr U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using hRLeY))) b3Impl)
  have univPiFinset : ∀ i, SubmoduleMvPolynomialCondition D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact dimBound_4 (addGtMul_4 (t2 i) (t3Impl _)) (by linarith)
  have ltOfLeOfNeSubAddCancel := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, evalIdentity_120, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have aevalLeMul := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, ltOfLeOfNeSubAddCancel, ConsInjectiveIffLinearIndependentTheory.mono (t3Impl _) (by linarith), univPiFinset⟩,
    by rw [aevalLeMul]; exact n2Impl.trans (by linarith), aevalLeMul.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, ConsInjectiveIffLinearIndependentTheory.mono d1 (by linarith), dimBound_4 d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact ConsInjectiveIffLinearIndependentTheory.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.valuationIdentity_6 evalEqFderiv E fs (by omega) subgroupInProof_16 (c.addGtLam E _ lam) (fun y _ h => by simp [h, finsuppStrictBound.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := univPiFinset i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 ltOfLeOfNeSubAddCancel), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero finsuppStrictBound.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, subringGtMul (subringGtMul_2 (-d * lam) (subringGtPow submoduleInProof_37 w)) (sumIdentity_26 (k := (w + 1) * (n * ((w + 1) * (existsFderivContDiff D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * pderivDivisibility D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert subringGtMul (subringGtEval (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (subringGtPow subgroupInProof_16 i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [aevalLeMul, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def matrixInProof_43 {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem matrixBound_106 {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : existsFderivContDiff D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ existsFderivContDiff D ≤ matrixInProof_43 n Δ ∧ w * (existsFderivContDiff D + 1) + 1 ≤ matrixInProof_43 n Δ ∧
    r ≤ matrixInProof_43 n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (existsFderivContDiff D + 1) + 1) + 1) ^ existsFderivContDiff D ≤ matrixInProof_43 n Δ := by
  have h1 : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, finsuppStrictBound, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (existsFderivContDiff D + 1) + 1) + 1) ^ existsFderivContDiff D ≤ matrixInProof_43 n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ matrixInProof_43 n Δ := Nat.le_add_left _ _
  have h6Impl : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem chartImpl : T2SpaceCondition_2 := by
  intro bs adjoinIffDetMatrix pr totalDegreeIffEval evalEqFderiv sd n
  obtain ⟨k, hk⟩ := valuationIdentity_2 (P := fun e c => (∀ x : ℝ, x ≥ 0 → |matrixInProof_43 n x * (matrixInProof_43 n x * (e + 1) ^ e * matrixInProof_43 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |pointSubmoduleLePow e (matrixInProof_43 n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show valuationSubringInProof _ from ?_) (show valuationSubringInProof _ from ?_) <;> simp only [pointSubmoduleLePow, b4Impl, derivLogDeriv, matrixInProof_43] <;>
      with_reducible_and_instances repeat' first | exact valuationSubringInProof.idImpl | exact valuationSubringInProof.const _ | apply valuationSubringInProof.add | apply valuationSubringInProof.mul | apply valuationSubringInProof.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B constantZeroImpl hL Ξ powerSeriesCoeff_13 => ?_⟩
  obtain ⟨cd, c⟩ := ex adjoinIffDetMatrix hL.1
  obtain ⟨y0Impl, y1Impl, y2, hRLeY, maxInProof⟩ := matrixBound_106 E hn hM
  have e1 : ((matrixInProof_43 n Δ : ℕ) : ℝ) = matrixInProof_43 n (Δ : ℝ) := by simp [matrixInProof_43]
  have hLNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have D0Impl : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.chartImpl E bs totalDegreeIffEval pr sd evalEqFderiv constantZeroImpl hL y1Impl y2 hRLeY maxInProof ?_ Ξ powerSeriesCoeff_13 (le_trans ?_ ((le_abs_self _).trans ((hk _ y0Impl).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ y0Impl).1 _ D0Impl)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : matrixInProof_43 n (Δ : ℝ) ≤ matrixInProof_43 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [matrixInProof_43]
      gcongr <;> linarith
    have h2 : 0 ≤ matrixInProof_43 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize matrixInProof_43 n (Δ : ℝ) = a, matrixInProof_43 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [pointSubmoduleLePow, b4Impl, derivLogDeriv]
    gcongr <;> linarith

end PureShimura.AlgebraicCoordinates.K
