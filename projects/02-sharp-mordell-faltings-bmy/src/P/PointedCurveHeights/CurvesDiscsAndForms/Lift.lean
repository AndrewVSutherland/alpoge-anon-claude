import P.PointedCurveHeights.CurvesDiscsAndForms.AlgebraMapXSubCNeZero
import P.PointedCurveHeights.CurvesDiscsAndForms.IsReducedIdeal2
import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas
import P.PointedCurveHeights.NodalFamilyLemmas.PointedFamily
import P.PointedCurveHeights.DiscFormComparison.TransitionMap

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem existsRangeAdjoinLe {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : regularOff j) : ∃ f, j f = a.1 := by
  have : regularOff j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem fEqZero_42 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : NodalFamilyLemmas.PowersChainRestrictData) {C : SmoothCurve F}
include hG

theorem isClosedInProof_25 {y : C.X} {f : C.field} (hf : f ≠ 0) (h : VanishesAt y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.dimensionInProof_2 F C
  obtain ⟨h1, h2, -⟩ := hG.evalEqZero_6 F C y _ (he y).1
  exact h2.2 fun ht => hf (fEqZero_42 _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem iffValuationMapSubLt {y : C.X} {f : C.field} {c : F} (h : VanishesAt y (f - algebraMap F _ c)) :
    VanishesAt y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.dimensionInProof_2 F C
  obtain ⟨h1, -⟩ := hG.evalEqZero_6 F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (fEqZero_42 _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem derivativeEqHahnSeries {x : C.Point} {j} (hj : OrderLocalRingCondition x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').SubalgebraCondition_2 j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (regularOff j ⧸ J) ∧ 0 < finrank F (regularOff j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, hJImpl, h0, hr, hd⟩ := hG.topFilter_2 F (Pair.mk C x {z} h h') j hj
  have := MarkedCurves.EqnLocallyOpensToBaseData.algebraMapXSubCNeZero hG.cells F _ _ J hA h0
  have hNeInProof : J ≠ ⊤ := fun ht => by
    have h1 := (hJImpl 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((iffValuationMapSubLt hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 hNeInProof
  have hp : 0 < finrank F (regularOff j ⧸ J) := finrank_pos
  exact ⟨J, hJImpl, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem gMemP {P : Pair F} {j I} (hj : OrderLocalRingCondition P.x j) (hI : P.SubalgebraCondition_2 j I) {z : P.C.X}
    (hz : z ≠ P.x.valuationLtOne_4) (h : ∀ f (a : regularOff j), j f = a.1 → a ∈ I → VanishesAt z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.topFilter_2 F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := existsRangeAdjoinLe j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := existsRangeAdjoinLe j a
  have hc : IsClosed {z} := isClosedInProof_25 hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, hJImpl, -, -, hd'⟩ := hG.topFilter_2 F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := existsRangeAdjoinLe j a
    rw [hJImpl f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun hvImpl => (hI f a hf).2 fun y hy => hvImpl y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := derivativeEqHahnSeries hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.degree = P.C.hom.residueDegree z + P.degree := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} {x' : C'.Point}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (regularOff j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : OrderLocalRingCondition x' j'
  ring : regularOff j' = extend (regularOff j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  evalEqZero_6 : ∀ y f, VanishesAt y (i f) ↔ VanishesAt (p y) f
  fibre : ∀ y, p y = P.x.valuationLtOne_4 ↔ y = x'.valuationLtOne_4

theorem Lift.liftEq {i j'} (L : Lift p x' j i j') {f} {a : regularOff j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, algebraMapIdentity_54, h]

section
variable [NumberField F] [NumberField E] (hG : NodalFamilyLemmas.PowersChainRestrictData)
include hG

omit [NumberField E] in
theorem Lift.ringHomIffBind {i j'} (L : Lift p x' j i j') (hj : OrderLocalRingCondition P.x j) (hI : P.SubalgebraCondition_2 j I) {w : C'.X}
    (hw : w ≠ x'.valuationLtOne_4) : p w ∈ P.Δ ↔ ∀ f (a : regularOff j), j f = a.1 → a ∈ I → VanishesAt w (i f) :=
  ⟨fun h f a hf ha => (L.evalEqZero_6 w f).2 ((hI f a hf).1 ha _ h),
    fun h => gMemP hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.evalEqZero_6 w f).1 (h f a hf ha)⟩

variable (hE : OrderAlgebraMapCondition)
include hE

theorem exists_liftImpl (hp : IsPullbackSpecCondition p) (hx : p x'.valuationLtOne_4 = P.x.valuationLtOne_4) (hj : OrderLocalRingCondition P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, hField_4, dvdMulRightLeInf, hField_6⟩ := hG.fieldInProof_2 F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (hField_4 a).symm
  obtain ⟨-, e, he⟩ := hG.dimensionInProof_2 E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance dvdMulRightLeInf j hj.1
  have h4 : ∀ y, p y = P.x.valuationLtOne_4 → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (hField_6 y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (hField_6 y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (orderIdentity_8 _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.valuationLtOne_4).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem injectiveEqZero {n : ℕ} (σ : P.Split E n) (hj : OrderLocalRingCondition P.x j) (hI : P.SubalgebraCondition_2 j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → regularOff j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, ExpCondition_5 j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := exists_liftImpl hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).valuationLtOne_4 ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have hvImpl : ∀ k, ExpCondition_5 j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), hvImpl,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := existsRangeAdjoinLe j a
  exact (iffValuationMapSubLt hG (hvImpl k _ _ (L.liftEq hf))).1 ((L.evalEqZero_6 _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem cellsInProof_13 (hG : NodalFamilyLemmas.PowersChainRestrictData) (hE : OrderAlgebraMapCondition) : SplittingProperties := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.dimensionInProof_6 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.topFilter_2 F P j hj
  have hfin := MarkedCurves.EqnLocallyOpensToBaseData.algebraMapXSubCNeZero hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, matrixInProof_953, -, -, hEvalEqZero_2, hk₀, -⟩ := MarkedCurves.EqnLocallyOpensToBaseData.isReducedIdeal_2 F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := DiscFormComparison.AdjoinRangeCondition_2.letIInProof_3 F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (regularOff j ⧸ I)) → regularOff j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (injectiveGtToAlgHom M).comp hEvalEqZero_2, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := existsRangeAdjoinLe j a₀
  have rEqZero : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, hvImpl, hz⟩ := injectiveEqZero hG hE σ hj hI
    refine le_antisymm (by simpa using finrankLeNcard (I := I) ((injectiveTransitionMap L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = transitionMapImpl L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := surjectiveTransitionMap hA.2.1 L.ring (ψ k)
      have hJImpl : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← zModIdentity_63, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.topFilter_5 E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => rEqZero (by
        have h1 := hJImpl a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.liftEq hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := existsRangeAdjoinLe j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.ringHomIffBind hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.liftEq hg)).1 (hJImpl a ha) w hw)
        exact (iffValuationMapSubLt hG (hvImpl l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.arithmeticSmoothCurve F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).valuationLtOne_4 = P.x.valuationLtOne_4 := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := exists_liftImpl hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => surjectiveTransitionMap hA.2.1 L.ring (ψ k)
  have hvImpl : ∀ k, ExpCondition_5 j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.valuationLtOne_4 ≠ (e₀ P.x).valuationLtOne_4 := fun k h =>
    (e.symm (χ k)).2 ((hG.branchInProof_7 M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).valuationLtOne_4 := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.ringHomIffBind hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using isClosedInProof_25 hG ((map_ne_zero i).2 rEqZero) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).valuationLtOne_4 ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, hJImpl, -, hInlIdentity_7, hJInvIdentity, hJpImpl, -⟩ := derivativeEqHahnSeries hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := MarkedCurves.EqnLocallyOpensToBaseData.isReducedIdeal_2 M _ J hInlIdentity_7 hJInvIdentity
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := existsCardAlgebraicIndependent (I := I) ((injectiveGtToAlgHom N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := transitionMapImpl L.ring (θ ⟨0, hJpImpl⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := existsRangeAdjoinLe j a
        exact hθ _ _ ((hJImpl _ _ (L.liftEq hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, hJpImpl⟩ = (Algebra.ofId M N).comp (χ k) := injectiveTransitionMap L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (gMemP hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above hJImpl (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, hJpImpl⟩ b hb
    rw [h3] at h4
    exact (iffValuationMapSubLt hG (hvImpl k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.ringHomIffBind hG hj hI (hy k)).2 fun f a hf ha => (iffValuationMapSubLt hG (hvImpl k _ _ (L.liftEq hf))).2 ?_
    rw [← zModIdentity_63, hχ, hk k a ha]

theorem cellsMap : BranchData → NodalFamilyLemmas.PowersChainRestrictData → NodalFamilyLemmas.BirationalData → SplittingProperties := fun s hG _ =>
  cellsInProof_13 hG (s.branchInProof_5 hG.toDomIntegralIdentityFinFaceData (s.branchInProof_3 hG.toDomIntegralIdentityFinFaceData))

end Arithmetic.SmoothCurve.FamilyHeightBounds
