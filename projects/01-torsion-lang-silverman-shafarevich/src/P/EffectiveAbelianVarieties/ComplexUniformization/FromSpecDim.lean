import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart
import P.EffectiveAbelianVarieties.ComplexUniformization.FinrankEqSubmodule
import P.EffectiveAbelianVarieties.ComplexTori.AllData
import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AMemRange

namespace ChartsAndUniformization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AlgebraicNumberSetting AllData
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : AlgebraicNumbers →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {c : OverSpecOpensData A.X ι} {c' : OverSpecOpensData B.X κ}
  {u : E →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} {u' : E' →+ Pt B (e.comp (algebraMap F AlgebraicNumbers))}
set_option linter.unusedSectionVars false
namespace subfieldInProof_2

open Filter Topology

theorem xNeZero_9 {σ : K →+* ℂ} {P : Pt A σ} {x : ι → ℂ} (h : c.IsHomogeneousCoordsOf P.xIdentity_2 x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem iffRelativeInequalityAtSmul {σ : K →+* ℂ} {P Q : Pt A σ} {x y : ι → ℂ} (h : c.IsHomogeneousCoordsOf P.xIdentity_2 x) (k : c.IsHomogeneousCoordsOf Q.xIdentity_2 y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => xNeZero_9 h (by rw [e, z, zero_smul])
    exact Pt.ext (congrArg (·.left) (OverSpecOpensData.IsHomogeneousCoordsOf.ext c (P := P.hom) (Q := Q.hom) h
      ((OverSpecOpensData.IsHomogeneousCoordsOf.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem valuationEqAlgebraMap {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = specMapImpl Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem differentiableAtGtTop (h : DimFinrankCondition e Λ f) (k : DepCondition_6 e A c Λ f u) : hSubmoduleZModEqLeAddLeft.OpensDifferentiableAtToMulData u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ c.U j := fun z hz =>
    (OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl c (k.co z) j).1.2 hz.isUnit
  choose Z z1Impl z2Impl using fun z hz => valuationEqAlgebraMap (c.existsDifferentiableOnMetric j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).xIdentity_2 (c.U j) s) ∧
      (u z).xIdentity_2 = specMapImpl (Z' z) ≫ (c.existsDifferentiableOnMetric j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨z1Impl z hz, z2Impl z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K AlgebraicNumbers))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (hSubmoduleZModEqLeAddLeft.differentiableAtGt_13 (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨k1Impl, k2Impl⟩ := hSubmoduleZModEqLeAddLeft.topLeAevalIdentity (c.existsDifferentiableOnMetric j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(k1Impl.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    k2Impl.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem logLeFinrank {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem gEqInl {G : Type} [AddCommGroup G] {v : E' →+ G} (hvImpl : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := logLeFinrank (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem countableInProof_3 (h : DimFinrankCondition e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.valuationEqOne_4
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem surjectiveIdentity_3 {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ Pt A σ} (hvImpl : OpensSurjSurjectiveData t v) {w : E →+ Pt A σ} (hw : hSubmoduleZModEqLeAddLeft.OpensDifferentiableAtToMulData w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (hSubmoduleZModEqLeAddLeft.rangeEqIdeal hvImpl).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.differentiableAtGtTop _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact hvImpl.mem)).2.hasFDerivAt)
  have := (hSubmoduleZModEqLeAddLeft.rangeEqIdeal hvImpl).1.1
  exact ⟨_, gEqInl (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem algebraMapEqAeval (h : DimFinrankCondition e Λ f) (k : DepCondition_6 e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} (hvImpl : OpensSurjSurjectiveData t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := surjectiveIdentity_3 hvImpl (differentiableAtGtTop h k) k.surj
  have := countableInProof_3 h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := logLeFinrank (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end subfieldInProof_2

open subfieldInProof_2

theorem injectiveTensorProduct (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) :
    Function.Injective fun P : MatrixMvPolynomialMatrixZeroLocus A => Pt.map A e rfl P :=
  injectiveInProof_3 A e rfl

theorem DepCondition_6.aMemIntermediateField (k : DepCondition_6 e A c Λ f u) (z : E) : (∃ P : MatrixMvPolynomialMatrixZeroLocus A, Pt.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → AlgebraicNumbers), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.existsRelativeInequalityAt P.xIdentity_2
    obtain ⟨a, ha⟩ := (iffRelativeInequalityAtSmul (k.co z) (Q := Pt.map A e rfl P) (OverSpecOpensData.IsHomogeneousCoordsOf.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => xNeZero_9 (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (algebraMap K AlgebraicNumbers) e (P := (u z).hom) (x := y)
      ((OverSpecOpensData.IsHomogeneousCoordsOf.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, Pt.ext h2⟩

theorem DepCondition_6.overSpec (k : DepCondition_6 e A c Λ f u) {g : DualCondition K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : MatrixMvPolynomialMatrixZeroLocus A} {z : E} (hP : Pt.map A e rfl P = u z) (w : E) :
    Pt.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine iffRelativeInequalityAtSmul ?_ (k.co w)
  have := OverSpecOpensData.IsHomogeneousCoordsOf.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, xIdentityEqSpecMap_2, ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) from RingHom.ext hσ, ← MvPolynomialAlgebraicNumbers.specMapIdentity_2,
    Category.assoc] at this
  exact this

theorem DepCondition_6.dim (h : DimFinrankCondition e Λ f) (k : DepCondition_6 e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := dimImp K A
  obtain ⟨v, hvImpl⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨M, -⟩ := algebraMapEqAeval h k hvImpl
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem DepCondition_6.exp (h : DimFinrankCondition e Λ f) (k : DepCondition_6 e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} (hw : OpensSurjSurjectiveData t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := dimImp K A
  obtain ⟨v, hvImpl⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨M, hM⟩ := algebraMapEqAeval h k hvImpl
  obtain ⟨N, h1, h2⟩ := surjectiveIdentity_3 hvImpl (hSubmoduleZModEqLeAddLeft.mapZeroMemNhds hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end ChartsAndUniformization
