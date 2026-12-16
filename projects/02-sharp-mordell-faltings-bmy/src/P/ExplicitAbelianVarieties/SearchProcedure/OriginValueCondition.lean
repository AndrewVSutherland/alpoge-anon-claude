import P.ExplicitAbelianVarieties.SearchProcedure.Isomorphic
import P.ExplicitAbelianVarieties.Polarizations.IsForm2
import P.ExplicitAbelianVarieties.SearchProcedure.IffInjectiveFinFunctionFinEquiv
import P.ExplicitAbelianVarieties.SearchProcedure.PartRfind
import P.ExplicitAbelianVarieties.SearchProcedure.SumIffSpan
import P.ExplicitAbelianVarieties.SearchProcedure.AlgebraicNumbersEvalIdentity

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicClosureCarrier} {K : intermediateFieldInProof_5}

def ExplicitConstantsFormCarrier.OriginValueCondition (φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicClosureCarrier) (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsFormCarrier n g k f)
    (c : SpacePtsConditionCondition g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : OverSpecGrpData K, c.DenMinpolyCondition A →
    XIdentityGetCondition (x.2.2.subInProof_8 β) A

private theorem algebraicNumbersDistinct (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → DepSubalgebraEndDegreeDepData f)
    (A : α → β → DepSubalgebraEndDegreeDepData f) : rangeCard (fun z : Option α => z.elim w A) ≠ rangeCard A ↔
      ∃ v : β → AlgebraicClosureCarrier, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [rangeCardEqFinrank h, rangeCardEqFinrank h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span AlgebraicClosureCarrier (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule AlgebraicClosureCarrier _ =>
      Module.finrank AlgebraicClosureCarrier W) (Submodule.span_insert_eq_span m)
  · simp only [valueEqZero_206, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem algebraicNumbersEqEvalIdentity (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → DepSubalgebraEndDegreeDepData f}
    {v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f} {v' : Fin m' → ToLexDenseCarrier g k →
      DepSubalgebraEndDegreeDepData f} {c : SpacePtsConditionCondition g k m}
    {c' : SpacePtsConditionCondition g k m'} (ho : c.origin = φ ∘ o) (hvImpl : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) : RealZMODConditionElimCondition q d o v v' S ↔ c.RealZMODConditionElimCondition c' q d S := by
  refine and_congr (by simp only [realZMODConditionIffAdd, zero_add, Finset.mem_coe]) ?_
  simp only [algebraicNumbersDistinct h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, hvImpl, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem nullConditionIffSub (h : Function.Injective φ) {m : ℕ} {v : Fin m → ToLexDenseCarrier g k →
    DepSubalgebraEndDegreeDepData f}
    {c : SpacePtsConditionCondition g k m} (hvImpl : ∀ i, c.value i = φ ∘ v i) {r : DepSubalgebraEndDegreeDepData f} {γ : RingAut AlgebraicClosureCarrier}
    (hγ : ∀ x, γ (φ x) = φ (symIdentity_5 r x)) (l l' : ToLexDenseCarrier g k) :
      NullCondition r v l l' ↔ c.NullCondition γ l l' := by
  simp only [NullCondition, SpacePtsConditionCondition.NullCondition, hvImpl, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem SpecCommRingCatCondition.condIffInjectiveInjective {Z : Finset (DepSubalgebraEndDegreeDepData f)} (h : SpecCommRingCatCondition Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → DepSubalgebraEndDegreeDepData f} (hκ : ∀ i, φ (κ i) = β i) {x y : ExplicitConstantsFormCarrier n g k f} {c c'}
      (hx : x.OriginValueCondition φ β c) (hy : y.OriginValueCondition φ β c') :
    RealZMODConditionCondition Z κ q d x y ↔ c.SmoothHypersurfacesSubmoduleChart c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : RealZMODCondition (16 * k * denseInProof_2 g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * denseInProof_2 g k) • t) := by
    simp only [realZMODConditionIffAdd, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) :
      (S.image Prod.swap : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have intermediateFieldAlgebraicNumbers (S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) :
    (∀ r ∈ Z, (∀ i, symIdentity_5 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, NullCondition r x.2.1.2 p.1 p'.1 ∧ NullCondition r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : explicitBoundsDimCondition K, ∀ p ∈ S, ∃ p' ∈ S, c.NullCondition γ.1 p.1 p'.1 ∧
          c'.NullCondition γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [nullConditionIffSub h.injective hx.2.1 hγ, nullConditionIffSub h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [nullConditionIffSub h.injective hx.2.1 hγ, nullConditionIffSub h.injective hy.2.1 hγ]
      exact H ⟨γ, aMemS β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ AlgebraicClosureCarrier)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [RealZMODConditionCondition, double, intermediateFieldAlgebraicNumbers, algebraicNumbersEqEvalIdentity h.injective hx.1 hx.2.1 hy.2.1,
    algebraicNumbersEqEvalIdentity h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.intermediateFieldAlgebraicNumbers, l.forward, l.backward⟩

theorem ExplicitConstantsFormImpl.injectiveExplicitConstantsForm : Function.Injective (ExplicitConstantsFormImpl.encodableEncode (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem sMembership_10 {S : Finset (Finset (ExplicitConstantsFormImpl n))} (h : S.Nonempty) : explicitConstantsForm_2 S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.encodableEncode) h
  have sum (a : Finset (ExplicitConstantsFormImpl n)) : ∑ i ∈ a.image ExplicitConstantsFormImpl.encodableEncode, 2 ^ i = ∑ x ∈ a, 2 ^ x.encodableEncode :=
    Finset.sum_image ExplicitConstantsFormImpl.injectiveExplicitConstantsForm.injOn
  rwa [explicitConstantsForm_2, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective ExplicitConstantsFormImpl.injectiveExplicitConstantsForm (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
