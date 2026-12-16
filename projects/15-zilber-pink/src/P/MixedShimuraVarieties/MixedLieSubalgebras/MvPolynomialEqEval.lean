import P.MixedShimuraVarieties.LieAlgebraLifts.IsSymmInductionLinear

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def subalgebraInProof_163 (r : ℕ) : subalgebraInProof_3 r ℚ →ₗ[ℚ] Ox r → ℚ where
  toFun := isAdicCompleteIdeal
  map_add' S S' := funext fun o => by simp [isAdicCompleteIdeal, add_mulVec]
  map_smul' a S := funext fun o => by simp [isAdicCompleteIdeal, smul_mulVec]
def mvPolynomialEqEval_3 (β : elimAddCases g r M →₀ ℕ) : subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (valuationLePow β o : ℚ)) ∘ₗ subalgebraInProof_163 r
theorem linearMapCompApplyEq (β : elimAddCases g r M →₀ ℕ) (S : subalgebraInProof_3 r ℚ) : mvPolynomialEqEval_3 β S = wt (isAdicCompleteIdeal S) β := by
  rw [mvPolynomialEqEval_3, LinearMap.comp_apply, Fintype.linearCombination_apply, sumIdentity_96]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem degreeIff_5 {β β' : elimAddCases g r M →₀ ℕ} : DegreeSumCondition 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, mvPolynomialEqEval_3 β S = mvPolynomialEqEval_3 β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [linearMapCompApplyEq, linearMapCompApplyEq, ← inlIdentity_9, ← inlIdentity_9]; rfl)
theorem subalgebraEqSum (Z : mvPowerSeries_2 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → subalgebraInProof_3 r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, mvPolynomialEqEval_3 (Z.β i) (S j) - mvPolynomialEqEval_3 (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (mvPolynomialEqEval_3 (Z.β j) A - mvPolynomialEqEval_3 (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (mvPolynomialEqEval_3 (Z.β i) - mvPolynomialEqEval_3 (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => degreeIff_5.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem powBoundIdentity_7 (Z : mvPowerSeries_2 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → Pt r, (∀ A, A ∈ submoduleMatrix_6 ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, powBoundInProof_16 (Z.β i) (∑ j, a j • S j) = a i + powBoundInProof_16 (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := subalgebraEqSum Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (mvPolynomialEqEval_3 (Z.β j) B - mvPolynomialEqEval_3 (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, powBoundIdentity_4, ← linearMapCompApplyEq, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem detIdentityMembership_4 (D : distLeAdd g r M 𝔲) (K : Subfield ℂ) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) {β β' : elimAddCases g r M →₀ ℕ}
    (k : DegreeSumCondition 𝔲 β β') : finsuppAntidiagIffDegree (co M T) β / finsuppAntidiagIffDegree (co M T) β' ∈ detIdentity_2 K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := aevalIdentity_36 (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => detIdentityMembership K (D.θ T) _ _
theorem zeroLocusGtEval (D : distLeAdd g r M 𝔲) (Z : mvPowerSeries_2 g r M 𝔲) {K E : Subfield ℂ} {T : Pt (g + r)} (h : T ∈ Z.idealMvPowerSeries)
    (le : detIdentity_2 K (D.θ T) ≤ E) (m : ∀ i, finsuppAntidiagIffDegree (co M T) (Z.β i) / finsuppAntidiagIffDegree (co M T) (Z.β' i) ∈ E) (k₀ k : elimAddCases g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := subalgebraEqSum Z
  obtain ⟨N, inlInr_2, a, ha⟩ := cardIdentityEqSingle fun j => isAdicCompleteIdeal (S j) k.1 - isAdicCompleteIdeal (S j) k₀.1
  have := le (detIdentityMembership_4 D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (degreeIff_5.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, isAdicCompleteIdeal A o = ∑ j, (mvPolynomialEqEval_3 (Z.β j) A - mvPolynomialEqEval_3 (Z.β' j) A) * isAdicCompleteIdeal (S j) o := fun o => by
        have := congrFun (congrArg (subalgebraInProof_163 r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [linearMapCompApplyEq, map_add, map_sum, map_nsmul, finsuppIdentity_30, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (isAdicCompleteIdeal A) (Z.β' j) - wt (isAdicCompleteIdeal A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [addEqMul_7, sumEqProd_2, powIdentity_60, finsuppEqPow_2] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow inlInr_2 (isAlgebraicIffAlgebraicClosure ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (optionEquivLeftEqZero _ _ _) (optionEquivLeftEqZero Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem existsMatrixMulVecMulVec (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) (c : Ox r → toLexInProof g M) : ∃ Z : mvPowerSeries_2 g r M 𝔲, ∀ T ∈ detEqUniv g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.idealMvPowerSeries := by
  obtain ⟨ψ, hψ⟩ := (subalgebraInProof_163 r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (injectiveInProof_34 (subIsSymm _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, inlInr_2, a, ha⟩ := cardIdentityEqSingle fun p : _ × Ox r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => inrGtEqMatrix c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => inrGtEqMatrix c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [finsuppIdentity_62, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (degreeIff_5.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [linearMapCompApplyEq, linearMapCompApplyEq, map_add, map_add, finsuppIdentity_30, finsuppIdentity_30, show isAdicCompleteIdeal S none = 0 by simp [isAdicCompleteIdeal, inlIdentity, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, sumIdentity_96, sumIdentity_96, dIdentity_2, dIdentity_2, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (isAdicCompleteIdeal S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (isAdicCompleteIdeal S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 inlInr_2.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (addEqMul_7 _ _ _).trans_ne (mul_ne_zero
      (prodIdentity_16 _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (finsuppEqPow_2 _ _ _ ▸ pow_ne_zero _ (h _)))
theorem matrixGt_41 (b1Impl : B1Impl) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (β : elimAddCases g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => finsuppAntidiagIffDegree (co M (Matrix.of x)) β) T := by
  simpa only [evalEqMul, one_mul] using analyticAtGtMvPolynomial_2 (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((b1Impl g r).1 T h).2.2.1 _) (monomial β 1)

theorem xEqSec (l : submoduleFrame) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) : ValuationConditionSubCondition := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z hZImpl using existsMatrixMulVecMulVec (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((submoduleInProof_8 g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, hZImpl c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := powBoundIdentity_7 Z
  have subIsSymm := fun a => isSymmInProof_3 D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.idealMvPowerSeries, ∀ a : _ → ℂ, x + distBound_6 g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = finsuppAntidiagIffDegree (co M x) (Z.β' i) / finsuppAntidiagIffDegree (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (distBoundEqMul_2 l b1Impl h.1 (subIsSymm a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change finsuppAntidiagIffDegree _ _ = finsuppAntidiagIffDegree _ _ ↔ _
      rw [distBoundEqPowBound l b1Impl h.1 (subIsSymm a), distBoundEqPowBound l b1Impl h.1 (subIsSymm a), h2, add_comm, addEqMul, mul_assoc,
        mul_right_inj' (valueNeZero _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [submoduleSubmoduleEqSubmodule l D.symm hT.1]
  refine ⟨?_, ?_, fun z => zeroLocusGtEval D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := isSymmInProof_3 D.symm m
    exact ⟨(distBoundEqMul_2 l b1Impl hT.1 s).1, fun i => ⟨(distBoundEqPowBound l b1Impl hT.1 s _).trans_ne (mul_ne_zero (valueNeZero _) (hT.2 i).1),
      (distBoundEqPowBound l b1Impl hT.1 s _).trans_ne (mul_ne_zero (valueNeZero _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + distBound_6 g (∑ j, (n j + log (finsuppAntidiagIffDegree (co M T) (Z.β' j) /
      finsuppAntidiagIffDegree (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => expIdentity_7 (((key T hT a).1 z i).trans (logEqZ (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show finsuppAntidiagIffDegree _ _ / finsuppAntidiagIffDegree _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      finsuppAntidiagIffDegree (co M (Matrix.of x)) (Z.β' i) / finsuppAntidiagIffDegree (co M (Matrix.of x)) (Z.β i)
    have ackBound_4 : ∀ x ∈ Z.idealMvPowerSeries, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((matrixGt_41 b1Impl hT.1 _).div (matrixGt_41 b1Impl hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (ackBound_4 T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((matrixGt_41 b1Impl hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((matrixGt_41 b1Impl hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [addEqMul, logEqZ (div_ne_zero (ackBound_4 x ⟨h, h'⟩ i) (ackBound_4 T hT i)), logEqZ (ackBound_4 T hT i), div_mul_cancel₀ _ (ackBound_4 T hT i)]
      rfl⟩

end OptimalSubvarieties.C
