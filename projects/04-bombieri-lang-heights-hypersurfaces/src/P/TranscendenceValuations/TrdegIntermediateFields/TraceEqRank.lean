import P.TranscendenceValuations.TrdegIntermediateFields.SubalgebraExpSym
import P.TranscendenceValuations.SeparableDerivations.UniformBounds2
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints.OfCompAlgebraMapRingEquivClassTheory.P
open IntermediateField Set UniformBounds UniformBounds.CompEquivPosIffTheory UniformPoints.P UniformBoundedness.ReductionModP.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem subringIffAlgebraMap {g : K} : g ∈ subringInProof_35 K D m ↔ algebraMap K N g ∈ ratFuncSubmodule D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((ratFuncSubmodule D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem comapInProof (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : KillKillData k O) : KillKillData k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (f : subringInProof_4 (k := k) (algebraMap K N ∘ z) D)
include vEqZero f
theorem mvPolynomialNeAeval (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (vEqZero k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem evalIdentity_343 (s : N ≃ₐ[K] N) (u : σ → N) : evalInProof D (s ∘ u) = s (evalInProof D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => mvPolynomialNeAeval vEqZero f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem fderivIdentity (s : N ≃ₐ[K] N) {g : N} (h : g ∈ ratFuncSubmodule D m) : s g ∈ ratFuncSubmodule D m := iffRelativeInequalityAt.2 fun O o => by
  obtain ⟨u, p, q⟩ := iffRelativeInequalityAt.1 h _ (comapInProof s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [evalIdentity_343 vEqZero f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem analyticAtEqFderivGt (f' : subringInProof_4 (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ subringInProof_35 K D m ↔ c ^ m * g ∈ subringInProof_35 K D' m := by
  obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv f.tb f'.tb
  obtain ⟨c0, hc⟩ := (vEqZero k N f.fg σ _ f.tb).2 _ _ (subringInProof_97 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (evalInProof (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (evalIdentity_343 vEqZero (z := z' ∘ e) (subringInProof_97 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [subringIffAlgebraMap, subringIffAlgebraMap, iffRelativeInequalityAt, iffRelativeInequalityAt]
  refine forall₂_congr fun O _ => ?_
  rw [← relativeInequalityAtIff D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit vEqZero f in
theorem algebraMapIffMul {ι : Type} [Fintype ι] {x : ι → K} {g : K} : TwoFamGenSymData D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ subringInProof_35 K D m ∧ ∀ i, x i * g ∈ subringInProof_35 K D m := by
  simp only [mulIff_42, subringIffAlgebraMap, map_mul, Function.comp_apply]
theorem isTranscendenceBasisNeSubring : MulNeZeroMapMulCondition k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ subringInProof_35 K D m ∧ ∀ i, y i * g ∈ subringInProof_35 K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, g0Impl, h⟩
    obtain ⟨c, c0, hc⟩ := analyticAtEqFderivGt vEqZero f' f
    obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) g0Impl, (hc m g).1 (algebraMapIffMul.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((algebraMapIffMul.1 h).2 _)⟩
  · rintro ⟨y, tb, g, g0Impl, h⟩
    obtain ⟨D', f', -⟩ := (vEqZero k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := analyticAtEqFderivGt vEqZero f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) g0Impl, algebraMapIffMul.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit vEqZero f

theorem traceEqRank_2 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) : UniformPoints.P.TraceSubringCondition := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := IntermediateFieldCharZeroCondition.fin (IntermediateFieldCharZeroCondition.top K f.fg)
  refine ⟨fun m => ⟨fun g h => subringIffAlgebraMap.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((uniformBounds_3 k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ subringIffAlgebraMap.1 h), fun j j0Impl h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => fderivIdentity vEqZero f s h
  · obtain ⟨σ', _, _, z', D', f', g, g0Impl, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ g0Impl, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (oneBound_2 _ _)) j0Impl.ne')
  · obtain ⟨y, tb, g, g0Impl, h1, h2⟩ := (isTranscendenceBasisNeSubring vEqZero f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, g0Impl⟩, isAlgebraicInProof_55 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ g0Impl).symm⟩
  · obtain ⟨g, h1, g0Impl⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ subringInProof_35 K D m, a / g ∈ adjoin k {a | a * g ∈ subringInProof_35 K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ subringInProof_35 K D m by rwa [div_mul_cancel₀ _ g0Impl])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ subringInProof_35 K D m}) K := isAlgebraicInProof_55 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ g0Impl]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ subringInProof_35 K D m}
    obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv f.tb.of_comp_algebraMap t2
    exact (isTranscendenceBasisNeSubring vEqZero f).2 ⟨_, t2.comp_equiv e, g, g0Impl, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, g0Impl, h⟩ := (factorialBound k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 g0Impl, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (relativeInequalityAtMemProd _ (γ := fun _ => 1) fun s _ => iffRelativeInequalityAt.1 (fderivIdentity vEqZero f s (mulIff_42.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end UniformPoints.OfCompAlgebraMapRingEquivClassTheory.P
