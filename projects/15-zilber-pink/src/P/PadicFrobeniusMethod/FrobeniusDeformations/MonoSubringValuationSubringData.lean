import P.PadicFrobeniusMethod.FrobeniusDeformations.XIteCongr
import P.PadicFrobeniusMethod.FrobeniusDeformations.K1MemSetOf
import P.PadicFrobeniusMethod.FrobeniusDeformations.AdicCompletionIsAdicComplete

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p m N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : HasDerivAtCondition n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : FlipCondition n A}

abbrev MonoSubringValuationSubringData := ∀ {p : ℕ}, Loc p → Prop
theorem computablePredGt_2 {P Q : MonoSubringValuationSubringData} (a : CharZeroCondition_3 fun e _ => P e) (b : CharZeroCondition_3 fun e _ => P e → Q e) : CharZeroCondition_3 fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem lieInProof_7 {Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → Prop} (h : CharZeroLieRingCondition fun p _ _ H μ Λ _ => Q p H μ Λ) {P : MonoSubringValuationSubringData}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : CharZeroCondition_3 fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem cardEqAlgebraMap (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem isAdicCompleteIdeal_8 [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => PureShimura.FrobeniusLifts.cEqZero (I := I) fun k => by
    obtain ⟨w, e⟩ := (R2Impl.sMODIffPow_2 k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (R2Impl.sMODIffPow_2 k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := aevalEqU I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (R2Impl.sMODIffPow_2 k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem TwoFamGenSymData.matrixMapInjective (E : TwoFamGenSymData H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : DerivationSubmoduleDiagonalCondition H Λ (g.map τ)) : DerivationSubmoduleDiagonalCondition H Λ g := by
  have k : gᵀ * isKillingDistinct H.L A * g = isKillingDistinct H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, mapMatrixIdentity_6]; exact L.MvPolynomialIsHomogeneousCondition.isKillingDistinct h.1.2 (mul_nonsing_inv _ (analyticAtGtDet h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq]
  exact h.1.2 _
namespace matrixInProof_18
variable (W : matrixInProof_18 p H μ Λ) (o : a.SubringLamCondition p H μ Λ) (d : RangeIsAlgClosedCondition p I π) (u : IsRegular Γ.det)
include W o d u
theorem extIffOneApplyNeEq (m₁ : distLeAdd (Ideal.span {π}) x x₁) (t₁ : PrimrecPrimrecRelCondition H a I x x₁ Y₁) (f₁ : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y₁ * Γ)) (m₂ : distLeAdd (Ideal.span {π}) x x₂)
    (t₂ : PrimrecPrimrecRelCondition H a I x x₂ Y₂) (f₂ : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := analyticAtGtDet (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.isOpenMemTarget o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (analyticAtGtDet a₁)).symm ▸ blockTriangularIff.2 (diagonalInProof_2 (aIdentity μ).zero_mem _)⟩ ⟨m₂, t₂,
        aIdentityAddMem f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem existsIdealSpan_5 (x : R →+* A) {Z : MatrixMvPolynomialCondition n A} (z : SubmoduleCondition H μ Λ Z) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, distLeAdd (Ideal.span {π}) x x' ∧ PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * Γ) := by
  have E := W.valuationLtOne A I d.2.2.1 d.2.2.2.1
  have z' := submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := mulEqSubmodule y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.unfoldExpNegEq z', one_mul] at this
end matrixInProof_18

theorem normEqExp_4 (ty : PointsUniformCondition) (fb : MvPolynomialSubringCondition_2) (idealIdentity : ValuationConditionInlCondition) (psImpl : PrimeLiftCondition) (twoPosMono : MatrixConditionMonotoneCondition) (normIdentity_9 : MatrixConditionIsAlgebraicCondition) (ext : PtsMatrixCondition) : MatrixConditionSubringCondition_2 :=
  computablePredGt_2 twoPosMono (computablePredGt_2 normIdentity_9 (computablePredGt_2 ext (lieInProof_7 (castGtNeSec ty fb idealIdentity) fun p e W ext normIdentity_9 twoPosMono r m R _ a x G₂ G g o smImpl matrixInProof al hIsAlgebraicIdentity auImpl wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := psImpl p 1 _ _ W.hp.1 r.finrankEqSubmodule.1.1 r.finrankEqSubmodule.1.2.1
  replace l' := l' _ r.finrankEqSubmodule.1
  obtain ⟨isoInProof_2, IntermediateFieldFiniteDimensional_2, valuationBound, st⟩ := r.ringHomDFunLike
  have := R2Impl.mvPolynomialEqAdjoin r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => R2Impl.coeffEqZero P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', isoInProof_2.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := cardEqAlgebraMap (Ideal.quotientMap _ r.ι (idealBound (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (matrixInProof f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := smImpl _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : distLeAdd (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J hJImpl using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (normIdentity_9 r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => isoInProof_2.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact hIsAlgebraicIdentity _ _)
  obtain ⟨finsuppAntidiagIffDegree, iA, -, ad⟩ := twoPosMono r
  obtain ⟨j, d, jd, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact finsuppAntidiagIffDegree (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (R2Impl.powMembership r _ _) (hJImpl i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j jd
  have := pd'.2.2.1
  have hZeroLtIffIdentity_2 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨prodEqMul, t2⟩, -⟩ := o.etaleLam _ _ (isAdicCompleteIdeal_8 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, R2Impl.powMembership r d j⟩, Subtype.ext
    (by simpa using (hZeroLtIffIdentity_2 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.etaleLam _ _ isoInProof_2.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (prodEqMul f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((hZeroLtIffIdentity_2 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' prodEqMul
  have rangeInclusionDep := (ty2 Y t).1
  have evalAtomInProof : PrimrecPrimrecRelCondition e.H a _ (r.ι.comp x₁) _ _ := idealSpan_5 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, b1Impl, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have subInProof_48 := aevalIdentity_7 rangeInclusionDep (r.A d).subtype
  have c1 := coeffMemW c (continuousAtGtOfReal (((fb _ _ _ isoInProof_2 IntermediateFieldFiniteDimensional_2).2 _ (ringHomCompAssoc b1Impl r.ι r.finrankEqSubmodule.2.1)).2.2 _ _ _ b evalAtomInProof) (analyticAtGtDet subInProof_48))
  obtain ⟨G', hG'⟩ := ((W.mvPolynomialIdentity_8 P).mvPolynomialInProof_273 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← evalIff_3 (analyticAtGtDet rangeInclusionDep), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : DerivationSubmoduleDiagonalCondition e.H ⊤ c₀ := (W.mvPolynomialIdentity_8 P).matrixMapInjective r.ι inj (hc ▸ addMemIsUnitNonsingInvIff (isAlgebraicValuation subInProof_48) ⟨auImpl, fun _ _ _ => trivial⟩)
  have c0 : CommuteIsHomogeneousCondition r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.finrankEqSubmodule.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (valuationBound.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) b1Impl wn (isAlgebraicValuation a0) (continuousAtGtOfReal c0 (analyticAtGtDet a0))
  have hMem_40 := pderivEqTotalDegree W.hp.1 W.hp.2 isoInProof_2
  have t1 := idealSpan_5 t1 r.ι (idealBound _)
  have maxLeMaxRightMap : distLeAdd (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ hMem_40 maxLeMaxRightMap).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ hMem_40 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ hMem_40 m1).1.unique (co _ _ maxLeMaxRightMap t') evalAtomInProof, mul_assoc, ← Matrix.map_mul, e1, evalIff_3 (analyticAtGtDet a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 auImpl.1), nonsing_inv_nonsing_inv _ (analyticAtGtDet subInProof_48)])))

end PureShimura.PadicFrobenius.FrobeniusMatrices
