import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldRingHomCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldDimCondition
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ExistsNumberField
import P.EffectiveAbelianVarieties.CoordinateChartHeights.QuotientAddGroupMk

namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix ThetaCharacteristics.K

section
open ChartsAndUniformization AlgebraicNumberSetting AllData

private theorem depConditionMembership {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : AlgebraicNumbers →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : DimFinrankCondition e Λ f) (y : ι → AlgebraicNumbers) :
    ∃ (K : snocLast) (_ : NumberField K) (A : OverSpecGrpGaloisData K) (c u : _), (∀ i, y i ∈ K) ∧ DepCondition_6 e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := ringAutIdentity (prodGt_23 h)
  let S : Set AlgebraicNumbers := (s ∪ Finset.univ.image y : Finset AlgebraicNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.rangeIdentity_10 (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', RingAutCondition f σ z w ∧ RingAutCondition f σ z' w' ∧ RingAutCondition f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (prodIff_2 (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine existsAddMonoidHomMk h (Q := RingAutCondition f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [subIff_19 h k, add_sub_add_comm]
    exact add_mem ((subIff_19 h a').1 a) ((subIff_19 h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem topBound_10 {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : OverSpecOpensData Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (gEqInl : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.IsHomogeneousCoordsOf (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (valuationSubringRatFunc_4 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := lNeCard σ Y Set.univ O isClosed_univ O.2 (by simpa using valuationSubringRatFunc_4)
  obtain ⟨w, rfl⟩ := gEqInl P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.existsDifferentiableOnMetric b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((mvPolynomialIdentity_5 hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (EncPrimrecCondition.valueNeZero_13 (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((EncPrimrecCondition.valueNeZero_13 hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open GaloisIsCommMonObjOfIsProperOfTheory

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem aIdentity_168 (h : subringMvPolynomial Ω) {a : V (Fin g)} (k : mapsToIdentity Ω a ∈ addSubgroupInProof_3 Ω) : ∃ l, a = weierstrassPIdentity l := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨v, hvImpl⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← hvImpl]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [mapsToIdentity, weierstrassPIdentity, ofRealIdentity, mulVec, dotProduct, one_apply]

private theorem inlIdentityEqValuationIdentity (h : subringMvPolynomial Ω) (a : V (Fin g)) : inlIdentity N Ω a = valuationIdentity_4 N Ω ((N : ℝ) • a) :=
  funext fun b => (valuationIdentityEqIntermediate h _ b).symm

private theorem addSubgroupInProof_50 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : AlgebraicNumbers →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : toLexInProof (Fin g) N → L} (hy : IdealSpanCondition i y (valuationIdentity_4 N Ω 0)) : ChartsAndUniformization.DimFinrankCondition e (addSubgroupInProof_3 Ω) (periodPair N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := addSubgroupInProof_9 h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := aIdentity_168 h k
  have alg (b : toLexInProof (Fin g) 8) : IsAlgebraic ℚ (intermediateFieldInProof_3 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : toLexInProof (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : mvPolynomialEqAeval b' = mvPolynomialEqAeval b := by
      ext i <;> simp only [b', mvPolynomialEqAeval, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : intermediateFieldInProof_3 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [valuationIdentityEqIntermediate h, intermediateFieldInProof_3, algebraicIndependentEqZero, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ infinitePlaceInProof]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => xIdentity_10 e (isAlgebraicValuationIdentity h infinitePlaceInProof alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : nNeValuation (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [nNeValuation, SpanBoundArithmeticActionCondition.symEq, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (SpanBoundArithmeticActionCondition.valueNeZero _), hP, ← h.inlIdentityEqPow, inlIdentityEqValuationIdentity h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ infinitePlaceInProof]

private theorem MatrixValuationIdentityDenseLogData.mvPolynomialNeEqn {L : Type} [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : snocLast) (_ : NumberField K) (A : OverSpecGrpGaloisData K) (σ : _) (m : ℕ)
      (_ : ChartOpensParameterLinearData A σ g 1 N m) (P : Pt A (RingHom.id K)), OpensXIdentityCondition P := by
  have h := o.pNeEval
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  have tor := addSubgroupInProof_50 h N₀ hN e (by simpa using o.addSubgroupInProof_4 0)
  choose y hy using fun b => xIdentity_10 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := depConditionMembership tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := hasFDerivAtIdentity_2 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ addSubgroupInProof_3 o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.IsHomogeneousCoordsOf (u (mapsToIdentity o.Ω x)).xIdentity_2 (inlIdentity N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (SpanBoundArithmeticActionCondition.valueNeZero _), h.inlIdentityEqPow N x⟩
  have presheafIdentity (j : ℕ) : inlIdentity N o.Ω (j • (N : ℝ)⁻¹ • o.a) = valuationIdentity_4 N o.Ω (j • o.a) := by
    rw [inlIdentityEqValuationIdentity h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := o.addSubgroupInProof_4 1
  obtain ⟨Q, -, hQ⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (RingHom.id K) (e.comp (algebraMap K AlgebraicNumbers))
    (P := (u (mapsToIdentity o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ infinitePlaceInProof)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), presheafIdentity, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (toLexInProof (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.existsDifferentiableOnMetric _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => inlIdentity N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O valuationSubringRatFunc_4 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.inlIdentityEqPow N a) _⟩
  · obtain ⟨n, rfl⟩ := aIdentity_168 h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [algebraicIndependentEqZero, h.inlIdentityEqSym even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← SpanBoundArithmeticActionCondition.addEqMul, SpanBoundArithmeticActionCondition.symIdentity_4]
    convert one_mul _
    convert SpanBoundArithmeticActionCondition.oneIdentity
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, inlIdentityEqValuationIdentity h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := topBound_10 c (u := fun x => (u (mapsToIdentity o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => inlIdentityEqValuationIdentity h x ▸ o.dense G n hG (fun j => presheafIdentity j ▸ k j) _) valuationSubringRatFunc_4
  have e₁ : AllData.Pt.map A (e.comp (algebraMap K AlgebraicNumbers)) (RingHom.comp_id _) Q = u (mapsToIdentity o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    AllData.Pt.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (AllData.Pt.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (specMapImpl (e.comp (algebraMap K AlgebraicNumbers)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem defaultInProof : NumberFieldRingHomCondition_3 := by
  intro N N₀ hN
  have h8Impl : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := existsNumberField_9 N₀ h8Impl
  exact o.mvPolynomialNeEqn N₀ h8Impl

end ExplicitAbelianVarieties
