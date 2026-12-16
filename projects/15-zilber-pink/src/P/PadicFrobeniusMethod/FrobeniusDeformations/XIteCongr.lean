import P.PadicFrobeniusMethod.FrobeniusDeformations.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p m : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A R : Type} [CommRing A] [CommRing R] {a : HasDerivAtCondition n m R}

variable (m A) in
abbrev idealMvPowerSeries_5 : Ideal (SubmoduleSystemMatrixCondition m A) := Ideal.span (Set.range X)
theorem coeffEqZero_105 (r : ℕ) (f : SubmoduleSystemMatrixCondition m A) : f ∈ idealMvPowerSeries_5 m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have ofRealIdentity : ∀ i (g : SubmoduleSystemMatrixCondition m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v hvImpl d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, ofRealIdentity]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ hvImpl) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → SubmoduleSystemMatrixCondition m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [ofRealIdentity, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, i1Impl, i2Impl⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have i3Impl : ∀ j < i, d j = 0 := fun j c => by_contra fun q => i2Impl j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (i3Impl j c))
          fun c => i1Impl (q.2 i c)) (by simp), ite_eq_left ⟨i1Impl, i3Impl⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem constantCoeffIff_2 (f : SubmoduleSystemMatrixCondition m A) : f ∈ idealMvPowerSeries_5 m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (idealMvPowerSeries_5 m A), coeffEqZero_105]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem addEquivOfBijective_4 (P : IsRegularIsAdicCompleteCondition p A) (r : ℕ) : IsRegularIsAdicCompleteCondition p (SubmoduleSystemMatrixCondition m A ⧸ idealMvPowerSeries_5 m A ^ r) := by
  classical
  refine nsmulEqMulMapNsmul (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (idealMvPowerSeries_5 m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (coeffEqZero_105 r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((coeffEqZero_105 r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def IdealSpanCondition_14 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' →
  (∃! Y, PrimrecPrimrecRelCondition H a I x x' Y) ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y → DerivationSubmoduleDiagonalCondition H Λ Y ∧ ChevalleyGroups.ForAllDataStdCondition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', DerivationSubmoduleDiagonalCondition H Λ Y' ∧ Y * derivationSubmodule p H μ A = derivationSubmodule p H μ A * Y') ∧
    ∀ x'' Y', distLeAdd (Ideal.span {π}) x' x'' → PrimrecPrimrecRelCondition H a I x' x'' Y' → PrimrecPrimrecRelCondition H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def IdealSpanCondition_15 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, RangeIsAlgClosedCondition p I π →
  ∀ Z, SubmoduleCondition H μ Λ Z → ∃! x', distLeAdd (Ideal.span {π}) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure matrixInProof_18 : Prop where
  hp : p.Prime ∧ 3 < p
  valuationLtOne : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition n m R), a.SubringLamCondition p H μ Λ → IdealSpanCondition_14 p H μ Λ a ∧ LiftSubmoduleCondition p H μ Λ a ∧ IdealSpanCondition_15 p H μ Λ a
theorem castGtNeSec (ty : PointsUniformCondition) (fb : MvPolynomialSubringCondition_2) (idealIdentity : ValuationConditionInlCondition) : CharZeroLieRingCondition fun p _ _ H μ Λ _ => matrixInProof_18 p H μ Λ :=
  both ty (both fb (both idealIdentity (algebIdentityImp_2 fun _ _ _ _ _ _ _ hp o E idealIdentity fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (idealIdentity m R a k A I π x h).1⟩⟩)))
namespace matrixInProof_18
variable (W : matrixInProof_18 p H μ Λ) (o : a.SubringLamCondition p H μ Λ)
include W
theorem mvPolynomialIdentity_8 (P : IsRegularIsAdicCompleteCondition p A) : TwoFamGenSymData H μ A := W.valuationLtOne A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem isOpenMemTarget {I : Ideal A} {π : A} (d : RangeIsAlgClosedCondition p I π) (x : R →+* A) {k : FlipCondition n A} (k1Impl : DerivationSubmoduleDiagonalCondition H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × FlipCondition n A, distLeAdd (Ideal.span {π}) x s.1 ∧
      PrimrecPrimrecRelCondition H a I x s.1 s.2 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, idealIdentity⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.valuationLtOne A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.existsIdealQuotient d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) k1Impl h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := idealIdentity A I π x d Z z
  have e := E.submoduleIsUnitIffIsUnitDet (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨prodEqMul, t', y'⟩ => ?_⟩
  · have := mulEqSubmodule f (insertDistinct y (analyticAtGtDet (addMemIsUnitNonsingInvIff ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet e)] at this
  have b := ((ty A I π x _ d prodEqMul).2 _ t').1
  have := mulEqSubmodule (insertDistinct y' (analyticAtGtDet (addMemIsUnitNonsingInvIff k1Impl (isAlgebraicValuation b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet k1Impl), nonsing_inv_nonsing_inv _ (analyticAtGtDet b)] at this
  obtain rfl := u _ ⟨prodEqMul, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d prodEqMul).1.unique t' t)
theorem move {φ : A →+* A} (P : IsRegularIsAdicCompleteCondition p A) (L' : Lift p φ) (r : IsSaturatedSubalgebraCondition p A) {x : R →+* A} {G₀ G k : FlipCondition n A} (b : repEqZero p H a φ x G₀)
    (w : submoduleInProof_38 p H μ Λ G) (k1Impl : DerivationSubmoduleDiagonalCondition H Λ k) (c : CommuteIsHomogeneousCondition φ G₀ G k) : ∃! s : (R →+* A) × FlipCondition n A, FamImpl p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := pderivEqTotalDegree W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.isOpenMemTarget o d x k1Impl fun i j h => polynomialIdentity L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : derivationSubmodule p H μ A * (g * k * g₀⁻¹) = k.map φ * derivationSubmodule p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.mvPolynomialIdentity_8 P).w i); have := abs_le.1 ((W.mvPolynomialIdentity_8 P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [derivationSubmodule, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have y1Impl := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, b1Impl, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨addMemIsUnitNonsingInvIff k1Impl (isAlgebraicValuation y1Impl), y, G₁, b1Impl, coeffMemW (continuousAtGtOfReal (((fb A φ x P L').2 _ b).2.2 _ _ _ b1Impl t) (analyticAtGtDet y1Impl)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet y1Impl)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (analyticAtGtDet ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem famEqConstantCoeff (psImpl : PrimeLiftCondition) {m' : ℕ} {φ₀ : A →+* A} {φ : SubmoduleSystemMatrixCondition m' A →+* SubmoduleSystemMatrixCondition m' A} (w : LiftDerivationConditionCondition p φ₀ φ) {G : FlipCondition n (SubmoduleSystemMatrixCondition m' A)} (wn : submoduleInProof_38 p H μ Λ G)
    {x : R →+* A} {k : FlipCondition n A} (f : FamImpl p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* SubmoduleSystemMatrixCondition m' A) × FlipCondition n (SubmoduleSystemMatrixCondition m' A),
      FamImpl p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := psImpl p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨k1Impl, k2Impl, G₁, b, c⟩ := famInProof_15 f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : idealMvPowerSeries_5 m' A ≤ (idealMvPowerSeries_5 m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (sMemEval o fb (W.mvPolynomialIdentity_8 P) (idealMvPowerSeries_5 m' A) c2 P
    (addEquivOfBijective_4 w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) k1Impl k2Impl fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (constantCoeffIff_2 _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (constantCoeffIff_2 _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, constantCoeffIff_2]; simp))
end matrixInProof_18

theorem bothIdealIdentity (ty : PointsUniformCondition) (fb : MvPolynomialSubringCondition_2) (idealIdentity : ValuationConditionInlCondition) (psImpl : PrimeLiftCondition) : DerivationConditionMvPowerSeries := both (castGtNeSec ty fb idealIdentity) (algebIdentityImp_2 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn k1Impl c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (comapIdentity_4 wn _) k1Impl c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.famEqConstantCoeff o psImpl w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨y1Impl, y2, hRLeY, maxInProof⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨famInProof_15 ⟨y1Impl, y2, hRLeY⟩ constantCoeff (mvPowerSeriesIdentity_2 psImpl hp w).symm, maxInProof⟩)
  exact u' y ⟨⟨y1Impl, y2, hRLeY⟩, this⟩)

end PureShimura.PadicFrobenius.FrobeniusMatrices
