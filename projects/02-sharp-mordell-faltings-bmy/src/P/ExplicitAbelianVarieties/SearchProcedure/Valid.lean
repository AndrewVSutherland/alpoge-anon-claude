import P.ExplicitAbelianVarieties.ThetaHeightBounds.AlgebraicNumbersDistIdentityTable
import P.ExplicitAbelianVarieties.SearchProcedure.IffInjectiveFinFunctionFinEquiv
import P.ExplicitAbelianVarieties.SearchProcedure.SumIffSpan
import P.ExplicitAbelianVarieties.SearchProcedure.AlgebraicNumbersEvalIdentity
import P.ExplicitAbelianVarieties.SearchProcedure.ExplicitConstantsForm

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicClosureCarrier) (ζ : DepSubalgebraEndDegreeDepData f)
  (y : FactorialCarrier (Fin g) (denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (c : Finset (FactorialCarrier (Fin g) k))
  (v : Fin m → FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (o : Fin m → DepSubalgebraEndDegreeDepData f)
  (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → DepSubalgebraEndDegreeDepData f)

noncomputable def classesTable : SpacePtsConditionCondition g k m where
  classes := c
  table l b := φ (evalIdentity_50 k ζ y l b)
  intermediateFieldInProof_3 b := φ (evalIdentity_50 k ζ y (0 : FactorialCarrier (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  formsImpl := List.ofFn fun i => φ ∘ F i

private theorem submoduleIdentity_132 {ι W : Type} [AddCommGroup W] [Module AlgebraicClosureCarrier W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span AlgebraicClosureCarrier (Set.range fun i => if p i then u i else 0) = Submodule.span AlgebraicClosureCarrier
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem rangeIff_14 {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    DepSubalgebraEndDegreeDepData f} {δ u : AlgebraicClosureCarrier} :
    PrimeAlgebraicNumbersCondition_3 δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      PrimeAlgebraicNumbersCondition_3 δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem injectiveInProof_107 {r : ℕ} :
    Function.Injective (finProdFinEquivFinFunctionFinEquiv (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem iffRealZMODCondition {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (RealZMODCondition (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [realZMODConditionIffAdd, forall_exists_index, smul_add, mul_smul]

private theorem evalIdentityIdentity_36 {r t : ℕ} {l : FactorialCarrier (Fin g) t} (hl : valuationInteger l = 0)
    (b : FactorialCarrier (Fin g) r) :
    evalIdentity_50 k ζ y l b = evalIdentity_50 k ζ y (0 : FactorialCarrier (Fin g) 1) b := by
  rw [evalIdentity_50, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (DepSubalgebraEndDegreeDepData f)} (h : SpecCommRingCatCondition Z φ) {K : intermediateFieldInProof_5}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → DepSubalgebraEndDegreeDepData f} (hκ : ∀ i, φ (κ i) = β i) {δ : DepSubalgebraEndDegreeDepData f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem valueEqOrigin_2 (k₀ : k ≠ 0) {C : SpacePtsConditionCondition g k m} (e : C = classesTable φ ζ y c v o F) :
    AevalCondition_2 k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, valuationInteger a = 0) ∧ FactorialIooCondition ζ y) ∧
      Submodule.span AlgebraicClosureCarrier (Set.range C.value) = Submodule.span AlgebraicClosureCarrier ((fun b l =>
        C.table l b) '' {b | C.ClassesCondition b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span AlgebraicClosureCarrier {Q | Q ∈ C.formsImpl}) ∧
      (∀ l, valuationInteger l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.AlgebraicNumbersFixedClassesPadic K (2 * φ δ) ∧
        C.AlgebraicNumbersDistIdentityTable K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * denseInProof_2 g k) := ⟨by
    unfold denseInProof_2 denseInProof
    positivity⟩
  refine and_congr .rfl (and_congr ((rangeCardIffSpan h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← submoduleIdentity_132]
    refine congrArg (Submodule.span AlgebraicClosureCarrier <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((sumIffSpan h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [classesTable, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.rangeIff_6 injectiveInProof_107 (ne _) (it _),
    h.iffInjectiveFinFunctionFinEquiv hκ (ne _) (it _), mul,
    rangeIff_14 φ fun _ => realZMODConditionIffAdd, iffRealZMODCondition]
  simp only [realZMODConditionIffAdd, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.distIdentity_20, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [classesTable, evalIdentityIdentity_36 ζ y hl] using b
  · simpa only [classesTable,
      evalIdentityIdentity_36 ζ y (l := (0 : FactorialCarrier _ (16 * k * denseInProof_2 g k))) rfl] using
      b.distIdentity_20 0 rfl

theorem AevalCondition_2.valid (a : AevalCondition_2 k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (mvPolynomialDistinct : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (formallyUnramifiedLocalization : ∀ z ∈ K,
      PrimeAlgebraicNumbersCondition_2 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (classesTable φ ζ y c v o F).IsAdmissibleImpl K ν ∧ (classesTable φ ζ y c v o F).AlgebraicNumbersFixedClassesPadic K (2 * φ δ) ∧
      (classesTable φ ζ y c v o F).AlgebraicNumbersDistIdentityTable K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, genInProof, kernel, origin, two, three⟩ := (valueEqOrigin_2 h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.evalIdentityLtOfLtOfLe (factorialBound_6 g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, genInProof, kernel,
      ⟨mvPolynomialDistinct.1, List.forall_mem_ofFn_iff.2 mvPolynomialDistinct.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.distIdentity_20 a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => formallyUnramifiedLocalization z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [evalIdentityIdentity_36 ζ y hl, evalIdentity_50, evalIdentity_50, e, smul_smul]
  congr 2
  rw [denseInProof_2, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem aevalCondition (null : FactorialIooCondition ζ y) (valid : (classesTable φ ζ y c v o F).IsAdmissibleImpl K ν)
    (two : (classesTable φ ζ y c v o F).AlgebraicNumbersFixedClassesPadic K (2 * φ δ))
      (three : (classesTable φ ζ y c v o F).AlgebraicNumbersDistIdentityTable K (3 * φ δ)) :
    AevalCondition_2 k ζ y Z κ δ c v o F := by
  exact (valueEqOrigin_2 h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.genInProof,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
