import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero
import P.EffectiveAbelianVarieties.TraceHeightBounds.ValuationIdentityIdentity
import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory Module

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem aevalIdentity_30 {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (ThetaConstants.K.NumberFieldFinrankCondition_7.sumEqZero_2 i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem isUnitEqFinsupp {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => ThetaCharacteristics.K.aMemRange 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => aevalIdentity_30 i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem isHomogeneousIdentity_15 (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace ChartOpensParameterLinearData

variable (X : ChartOpensParameterLinearData A σ g k N m)

private def coordImpl : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) :=
  let c := X.valuationConditionIff
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem specMapIdentity_3 {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.valuationConditionIff.AevalIdentityCondition P y) {x}
    (e : (X.exp (X.linear *ᵥ mapsToIdentity X.Ω x)).xIdentity_2 = specMapImpl ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map X.coordImpl ψ h)).1 (e ▸ X.valueIdentity x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem expEqZero_6 (l) : X.exp (X.linear *ᵥ mapsToIdentity X.Ω ((k : ℝ) • weierstrassPIdentity l)) = 0 := by
  rw [smulFstSmulSndEq, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (ThetaConstants.repEqZero.inlEqFromCols X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem formInProof_4 (l) : WittVectorMvPolynomialCondition (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.subalgebraBall l, fun v => X.periodic l _ (by
    rw [← X.expEqZero_6 (2 • v)]
    congr 3
    ext <;> simp [weierstrassPIdentity] <;> ring)⟩

omit [NumberField K] in
private theorem powGtForm (w : Fin m → ℂ) : WittVectorMvPolynomialCondition (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := isHomogeneousIdentity_15 w
  simpa only [e, one_mul] using WittVectorMvPolynomialCondition.mvPolynomialEqSum_3 X.formInProof_4 hQ

omit [NumberField K] in
private theorem expEqQ (Q : Pt A σ) : ∃ x, X.exp (X.linear *ᵥ mapsToIdentity X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.parameterExp.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem evalEqZero_9 {P : Pt A (RingHom.id K)} (dense : OpensXIdentityCondition P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ mapsToIdentity X.Ω (n • a))).xIdentity_2 = specMapImpl σ ≫ (n • P).xIdentity_2) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.subalgebraBall
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (mapsToIdentity X.Ω x))) :=
    ⟨_, valueNeZero_7 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.valuationConditionIff.AevalIdentityCondition (X.exp v).xIdentity_2 fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, infinitePlaceInProof, q⟩ := value x
    exact (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl (X.valueIdentity x)).2 ⟨(Units.mk0 κ infinitePlaceInProof)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, mvPolynomialIdentity_5 hQ]
  refine mul_eq_zero_of_right _ (evalEqZero_49 (A := ThetaConstants.repEqZero.comapIffValuation A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.parameterExp.1, X.parameterExp.2, X.parameterExp.3, X.parameterExp.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (mapsToIdentity X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul X.coordImpl (co v)).1 (p ▸ ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map X.coordImpl (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, infinitePlaceInProof, q⟩ := value (n • a)
    have := zero n
    rw [q, mvPolynomialIdentity_5 hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinitePlaceInProof)

end ChartOpensParameterLinearData

theorem ChartOpensParameterLinearData.finrankEqForm (X : ChartOpensParameterLinearData A σ g k N m) (N₀ : N ≠ 0) (h8Impl : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : Pt A (RingHom.id K)} (dense : OpensXIdentityCondition P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.valuationConditionIff.AevalIdentityCondition (j • P).xIdentity_2 (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : MatrixFormMatrixFormData K L g k N m),
      finrank ℚ L ≤ factorialInProof_87 g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) h8Impl)
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  let j : V (Fin g) →+ ThetaConstants.repEqZero.EncArrTopEncData (ThetaConstants.repEqZero.comapIffValuation A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ mapsToIdentity X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • weierstrassPIdentity l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.expEqZero_6 l
  obtain ⟨L, _, _, le, deg, fix⟩ := valuationIdentityIdentity_32 (A := ThetaConstants.repEqZero.comapIffValuation A) (j := j) ⟨X.dim_eq, X.pNeEval, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact ComplexTori.T.addSubgroupIff.2 ⟨_, R.injective (by rw [hR, ThetaConstants.repEqZero.inlEqFromCols]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (ComplexTori.T.addSubgroupIff.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.parameterExp.1, X.parameterExp.2, X.parameterExp.3, X.parameterExp.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ h8Impl
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L AlgebraicNumbers)
  obtain ⟨a, ha⟩ := X.expEqQ (Pt.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ mapsToIdentity X.Ω (n • a))).xIdentity_2 = specMapImpl (e.comp (algebraMap K AlgebraicNumbers)) ≫ (n • P).xIdentity_2 := by
    rw [← hj, map_nsmul, hj]
    exact congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.xIdentity_2 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ infinitePlaceInProof hκ using fun n => X.specMapIdentity_3 _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.genInProof b)
  replace hC (x) : of C *ᵥ (X.form · x) = valuationIdentity_4 N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := isUnitEqFinsupp i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => valuationIdentityNeZero X.pNeEval hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := WittVectorMvPolynomialCondition.lNeAlgebraMap (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.pNeEval (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.powGtForm _) (fun b => X.powGtForm _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (valuationIdentityNeZero X.pNeEval hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.expEqQ (ThetaConstants.repEqZero.cjImpl (ThetaConstants.repEqZero.comapIffValuation A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.specMapIdentity_3 (τ.symm : ℂ →+* ℂ) (X.valueIdentity x) (x := y)
            ((congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.xIdentity_2 hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (infinitePlaceInProof n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.pNeEval,
    X.ne_zero, X.formInProof_4, fun n => ⟨_, infinitePlaceInProof n, hκ n⟩, fun x b => ?_, fun Q n => X.evalEqZero_9 dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := isHomogeneousIdentity_15 (C b - f • i ∘ M b)
  have := X.evalEqZero_9 dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end ExplicitAbelianVarieties
