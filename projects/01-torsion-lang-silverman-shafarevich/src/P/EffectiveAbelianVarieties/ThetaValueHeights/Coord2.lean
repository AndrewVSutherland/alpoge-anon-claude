import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData

namespace IsAlgClosedValuationCondition

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {m : ℕ}

def coordImpl (c : MatrixLinearIndependentCondition A.X (Fin m)) : OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem ringHomGt_4 (c : MatrixLinearIndependentCondition A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : Pt A (RingHom.id K)} {y : Fin m → K} (h : c.AevalIdentityCondition P.xIdentity_2 y) :
    c.AevalIdentityCondition (Pt.map A ψ (RingHom.comp_id ψ) P).xIdentity_2 fun i => ψ (y i) :=
  OverSpecOpensData.IsHomogeneousCoordsOf.map (coordImpl c) ψ h

theorem yNeZero_5 (c : MatrixLinearIndependentCondition A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.AevalIdentityCondition P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem injectiveRingHom (c : MatrixLinearIndependentCondition A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (Pt.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := coordImpl c
  obtain ⟨x, hx⟩ := c'.existsRelativeInequalityAt P.xIdentity_2
  obtain ⟨y, hy⟩ := c'.existsRelativeInequalityAt Q.xIdentity_2
  have e : specMapImpl ψ ≫ P.xIdentity_2 = specMapImpl ψ ≫ Q.xIdentity_2 := congrArg Pt.xIdentity_2 h
  have hy' := OverSpecOpensData.IsHomogeneousCoordsOf.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul c' (OverSpecOpensData.IsHomogeneousCoordsOf.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => yNeZero_5 c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.IsHomogeneousCoordsOf P.xIdentity_2 y := (OverSpecOpensData.IsHomogeneousCoordsOf.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact Pt.ext (congrArg (fun f => f.left) (OverSpecOpensData.IsHomogeneousCoordsOf.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end IsAlgClosedValuationCondition

open IsAlgClosedValuationCondition in
theorem pointFractionRing : RealCondition_4 → IsAlgClosedValuationCondition := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have hSurjIdentity := hu.surj
  set ι := e.comp (algebraMap K AlgebraicNumbers)
  let toAffinePoint := Pt.map A ι (RingHom.comp_id ι)
  have hXIdentityEqSpecMap : ∀ Q, (toAffinePoint Q).xIdentity_2 = specMapImpl ι ≫ Q.xIdentity_2 := fun Q => rfl
  have surjectiveMulVec : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := hSurjIdentity Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.pNeEval.algebraMapEqAeval
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.baseIdentity, hR]⟩
  obtain ⟨a, ha⟩ := surjectiveMulVec (toAffinePoint P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = toAffinePoint (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = toAffinePoint (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).xIdentity_2
    rw [ha, hXIdentityEqSpecMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).xIdentity_2 = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => injectiveRingHom c ι (h.trans (map_zero toAffinePoint).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.valueIdentity (j • a)
    have k₂ := Z.valueIdentity (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, hvImpl⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) (ringHomGt_4 c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) (ringHomGt_4 c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun hvImpl l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [yNeZero_5 c hy, yNeZero_5 c hy',
          yNeZero_5 c hy, yNeZero_5 c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end ExplicitAbelianVarieties.ThetaHeights
