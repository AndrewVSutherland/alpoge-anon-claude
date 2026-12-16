module
public import P.SmallPlaneModels.FunctionFieldReduction.SpaceDetIdentityCondition

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

theorem iffValuationLeOneIff {f : L} : f ∈ R.W ↔ R.valuationValueGroup f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem zModIdentity_291 (f : L) (hf : f ∈ R.W) : R.existsPresheafStalk f = R.zMod_39 ⟨f, hf⟩ := by
  simp [existsPresheafStalk, hf]

private theorem integerIdentity_3 (a : k) (ha : a ∈ R.valuationSubringInProof_11) :
    R.cardFactorial_5 a = R.integerInProof_4 ⟨a, ha⟩ := by
  simp [cardFactorial_5, ha]

theorem zModIdentity_43 (f : R.W) : R.existsPresheafStalk f = R.zMod_39 f :=
  zModIdentity_291 _ f.2

theorem valueEqZero_116 {f : L} (hf : f ∉ R.W) : R.existsPresheafStalk f = 0 := by
  simp [existsPresheafStalk, hf]

theorem integerIdentity (a : R.valuationSubringInProof_11) : R.cardFactorial_5 a = R.integerInProof_4 a :=
  integerIdentity_3 _ a.2

@[simp] theorem coeffEqZero_4 : R.existsPresheafStalk 0 = 0 := by
  rw [zModIdentity_291 0 (zero_mem _), ← map_zero R.zMod_39]
  rfl

@[simp] theorem huHcardEqOne : R.existsPresheafStalk 1 = 1 := by
  rw [zModIdentity_291 1 (one_mem _), ← map_one R.zMod_39]
  rfl

theorem huHcardIdentity {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.existsPresheafStalk (f + g) = R.existsPresheafStalk f + R.existsPresheafStalk g := by
  rw [zModIdentity_291 _ (add_mem hf hg), zModIdentity_291 _ hf, zModIdentity_291 _ hg, ← map_add]
  rfl

theorem huHcardIdentity_6 (f : L) : R.existsPresheafStalk (-f) = -R.existsPresheafStalk f := by
  by_cases hf : f ∈ R.W
  · rw [zModIdentity_291 _ (neg_mem hf), zModIdentity_291 _ hf, ← map_neg]
    rfl
  · rw [valueEqZero_116 hf, valueEqZero_116 (by rwa [neg_mem_iff]), neg_zero]

theorem subIdentity_44 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.existsPresheafStalk (f - g) = R.existsPresheafStalk f - R.existsPresheafStalk g := by
  rw [sub_eq_add_neg, huHcardIdentity hf (neg_mem hg), huHcardIdentity_6, sub_eq_add_neg]

theorem huHcardIdentity_2 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.existsPresheafStalk (f * g) = R.existsPresheafStalk f * R.existsPresheafStalk g := by
  rw [zModIdentity_291 _ (mul_mem hf hg), zModIdentity_291 _ hf, zModIdentity_291 _ hg, ← map_mul]
  rfl

theorem powIdentity_31 (f : L) (n : ℕ) : R.existsPresheafStalk (f ^ n) = R.existsPresheafStalk f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [zModIdentity_291 _ (pow_mem hf n), zModIdentity_291 _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have rEqZero : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have hpowImpl : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n rEqZero),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [valueEqZero_116 hpowImpl, valueEqZero_116 hf, zero_pow n.succ_ne_zero]

theorem sumIdentity_50 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.existsPresheafStalk (∑ i ∈ s, f i) = ∑ i ∈ s, R.existsPresheafStalk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      huHcardIdentity (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem prodIdentity_49 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.existsPresheafStalk (∏ i ∈ s, f i) = ∏ i ∈ s, R.existsPresheafStalk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      huHcardIdentity_2 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem residueIff {f : L} (hf : f ∈ R.W) : R.existsPresheafStalk f = 0 ↔ R.valuationValueGroup f < 1 := by
  rw [zModIdentity_291 _ hf, R.hZModIffValuation]

theorem isLocalRingIff {f : L} : R.existsPresheafStalk f ≠ 0 ↔ R.valuationValueGroup f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, residueIff hf, not_lt]
    exact ⟨fun h => le_antisymm (iffValuationLeOneIff.1 hf) h, fun h => h.ge⟩
  · rw [valueEqZero_116 hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (iffValuationLeOneIff.2 h.le) hf⟩

private theorem valueEqZero_1276 {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.existsPresheafStalk f = 0 := by
  by_contra h
  have h1 := isLocalRingIff.1 h
  exact hinv (iffValuationLeOneIff.2 (by rw [map_inv₀, h1, inv_one]))

theorem eqInvOfMulEqOneRightMulInvCancelEq (f : L) : R.existsPresheafStalk f⁻¹ = (R.existsPresheafStalk f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← huHcardIdentity_2 hf hinv, mul_inv_cancel₀ h0, huHcardEqOne]
    · rw [valueEqZero_116 hinv, valueEqZero_1276 hinv, inv_zero]
  · rw [valueEqZero_116 hf, inv_zero,
      valueEqZero_1276 (f := f⁻¹) (by rwa [inv_inv])]

theorem mapInvInvOneMem {f g : L} (hf : f ∈ R.W) (hg : R.valuationValueGroup g = 1) :
    f / g ∈ R.W ∧ R.existsPresheafStalk (f / g) = R.existsPresheafStalk f / R.existsPresheafStalk g := by
  have hinv : g⁻¹ ∈ R.W := iffValuationLeOneIff.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, huHcardIdentity_2 hf hinv, eqInvOfMulEqOneRightMulInvCancelEq, div_eq_mul_inv]

theorem bIdentity_7 (b : FrameCondition) : ∃ f ∈ R.W, R.existsPresheafStalk f = b := by
  obtain ⟨f, rfl⟩ := R.surjectiveZMod b
  exact ⟨f, f.2, zModIdentity_43 f⟩

theorem bIdentity_12 (b : cardFactorial) : ∃ a ∈ R.valuationSubringInProof_11, R.cardFactorial_5 a = b := by
  obtain ⟨a, rfl⟩ := R.surjectiveInteger b
  exact ⟨a, a.2, integerIdentity a⟩

theorem algebraMapIdentity_78 (a : k) :
    R.existsPresheafStalk (algebraMap k L a) = algebraMap cardFactorial FrameCondition (R.cardFactorial_5 a) := by
  by_cases ha : a ∈ R.valuationSubringInProof_11
  · rw [zModIdentity_291 _ ha, integerIdentity_3 _ ha]
    exact R.comapAlgebraMap_5 ⟨a, ha⟩
  · rw [valueEqZero_116 ha]
    simp [cardFactorial_5, ha]

theorem algebraMapIff_18 {a : k} (ha : a ∈ R.valuationSubringInProof_11) :
    R.cardFactorial_5 a = 0 ↔ R.valuationValueGroup (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap cardFactorial FrameCondition).injective, ← algebraMapIdentity_78,
    residueIff ha]

theorem algebraMapEqMul {a : k} {f : L} (ha : a ∈ R.valuationSubringInProof_11) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.existsPresheafStalk (a • f) = R.cardFactorial_5 a • R.existsPresheafStalk f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [huHcardIdentity_2 ha hf, algebraMapIdentity_78]⟩

private def algebraMapRestrict (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition) : R.valuationSubringInProof_11 →+* R.W :=
  (algebraMap k L).restrict R.valuationSubringInProof_11 R.W fun _ ha => ha

private theorem zModEqAlgebraMap_2 :
    R.zMod_39.comp (algebraMapRestrict R) = (algebraMap cardFactorial FrameCondition).comp R.integerInProof_4 :=
  RingHom.ext fun a => R.comapAlgebraMap_5 a

private theorem aevalEqOptionEquivLeft_3 {x : L} (hx : x ∈ R.W) (p : R.valuationSubringInProof_11[X]) :
    aeval x p = ((p.eval₂ (algebraMapRestrict R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem zModEqAeval {x : L} (hx : x ∈ R.W) (p : R.valuationSubringInProof_11[X]) :
    R.zMod_39 (p.eval₂ (algebraMapRestrict R) ⟨x, hx⟩) = aeval (R.existsPresheafStalk x) (p.map R.integerInProof_4) := by
  rw [hom_eval₂, zModEqAlgebraMap_2, aeval_def, eval₂_map, zModIdentity_291 _ hx]

theorem isLocalRingEqEval {x : L} (hx : x ∈ R.W) (p : R.valuationSubringInProof_11[X]) :
    aeval x p ∈ R.W ∧ R.existsPresheafStalk (aeval x p) = aeval (R.existsPresheafStalk x) (p.map R.integerInProof_4) := by
  rw [aevalEqOptionEquivLeft_3 hx]
  exact ⟨Subtype.prop _, by rw [zModIdentity_43, zModEqAeval]⟩

theorem aevalAevalIdentity_5 {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.valuationSubringInProof_11[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.existsPresheafStalk (aevalAeval x y p) =
      aevalAeval (R.existsPresheafStalk x) (R.existsPresheafStalk y) (p.map (mapRingHom R.integerInProof_4)) := by
  let E : R.valuationSubringInProof_11[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (algebraMapRestrict R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.valuationSubringInProof_11[X][X] →ₐ[R.valuationSubringInProof_11] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact aevalEqOptionEquivLeft_3 hx a
    · simp [E]
  have h2 : R.zMod_39.comp E = ((aevalAeval (R.existsPresheafStalk x) (R.existsPresheafStalk y) :
      cardFactorial[X][X] →ₐ[cardFactorial] FrameCondition) : _ →+* FrameCondition).comp (mapRingHom (mapRingHom R.integerInProof_4)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact zModEqAeval hx a
    · simp [E, zModIdentity_291 _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, zModIdentity_43]
  exact congrArg (fun φ : _ →+* FrameCondition => φ p) h2

theorem algebraMapEqNatDegree {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.valuationSubringInProof_11) :
    ∃ q : R.valuationSubringInProof_11[X], q.map (algebraMap R.valuationSubringInProof_11 k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.valuationSubringInProof_11 k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem iffSubmoduleSubsetSpan_2 {E : Submodule k L} {b : FrameCondition} :
    b ∈ R.submoduleCardFactorial E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.existsPresheafStalk f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [coeffEqZero_4, valueEqZero_116 hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, coeffEqZero_4⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, hfW, rfl⟩ := hb
    obtain ⟨g, hgEImpl, hgW, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE hgEImpl, add_mem hfW hgW, huHcardIdentity hfW hgW⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, hfW, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.bIdentity_12 c
    exact ⟨a • f, E.smul_mem a hfE, (algebraMapEqMul ha hfW).1, (algebraMapEqMul ha hfW).2⟩

theorem iffSubmoduleSpanLe_3 {E : Submodule k L} {E' : Submodule cardFactorial FrameCondition} :
    R.submoduleCardFactorial E ≤ E' ↔ ∀ f ∈ E, R.existsPresheafStalk f ∈ E' := by
  rw [submoduleCardFactorial, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem oneIdentity_37 {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) :
    R.valuationValueGroup x = 1 :=
  isLocalRingIff.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem leAntisymmAdjoinSimpleLeIffEq_3 {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem MemTranscendentalTranscendentalData.fderivIdentity {x : L} (hx : R.MemTranscendentalTranscendentalData x) : R.MemTranscendentalTranscendentalData x⁻¹ := by
  have h1 := oneIdentity_37 hx.transcendental
  refine ⟨iffValuationLeOneIff.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [eqInvOfMulEqOneRightMulInvCancelEq]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [eqInvOfMulEqOneRightMulInvCancelEq, leAntisymmAdjoinSimpleLeIffEq_3, leAntisymmAdjoinSimpleLeIffEq_3]
    exact hx.finrank_eq

theorem AlgebraMapGenusIdentityGenusSpanEq.hcommCells {K : Type} [Field K] [Algebra K L] (h : R.AlgebraMapGenusIdentityGenusSpanEq K) : R.IsSmoothIsSaturatedCondition := by
  obtain ⟨x, hx⟩ := h.algebraMapInProof_15
  exact ⟨⟨_, hx⟩, h.genusIdentity⟩

theorem IsSmoothIsSaturatedCondition.genusIdentityEqTopIff (h : R.IsSmoothIsSaturatedCondition) : R.AlgebraMapGenusIdentityGenusSpanEq L := by
  obtain ⟨x, hx⟩ := h.algebraMapInProof_15
  refine ⟨⟨x, by simpa using hx⟩, h.genusIdentity, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.bIdentity_7 b
  exact subset_adjoin cardFactorial _ ⟨f, by simpa using hf⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
