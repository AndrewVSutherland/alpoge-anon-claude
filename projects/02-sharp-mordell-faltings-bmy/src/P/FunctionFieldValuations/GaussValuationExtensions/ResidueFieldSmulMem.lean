import P.FunctionFieldValuations.GaussValuationExtensions.IsHomogeneousHomogenizeHomogenize
import P.FunctionFieldValuations.GaussValuationExtensions.NatDegreeLeM
import P.FunctionFieldValuations.GaussValuationExtensions.EvalIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
open AlgebraicFunctionFields.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def submoduleInProof_106 (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ pImpl (n • (natDegreeBound K f)⁻) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(pImpl _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem submoduleIff_35 {n : ℕ} {x : L} : x ∈ submoduleInProof_106 W f n ↔ x ∈ pImpl (n • (natDegreeBound K f)⁻) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V := Iff.rfl

theorem mapAddIntermediateField {x y : L} {p q : K[X]} (hp : TraceAevalCondition f x p) (hq : TraceAevalCondition f y q) : TraceAevalCondition f (x + y) (p + q) := by
  rw [TraceAevalCondition, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem algebraMapAlgebraMapSmul {x : L} {p : K[X]} (hp : TraceAevalCondition f x p) (c : K) : TraceAevalCondition f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [TraceAevalCondition, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem adjoinSimpleGen_3 {x : L} {p : K[X]} (hp : TraceAevalCondition f x p) : TraceAevalCondition f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [TraceAevalCondition, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem arithmeticInProof_349 : TraceAevalCondition f (0 : L) (0 : K[X]) := by simp [TraceAevalCondition]

theorem pEqQ_15 (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : TraceAevalCondition f x p) (hq : TraceAevalCondition f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ submoduleInProof_106 W f n, ∃ P : Fin d → W[X], (∀ a, TraceAevalCondition f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact mapAddIntermediateField f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using arithmeticInProof_349 (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := algebraMapAlgebraMapSmul f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change TraceAevalCondition f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [submoduleInProof_4 K L]

theorem submoduleBound_39 {n : ℕ} (hf : f ≠ 0) : submoduleInProof_106 W f n ≤ submoduleInProof_106 W f (n + 1) := fun x hx =>
  ⟨withZeroExpLeExpLe (fun P => by
    have := (subtypeIdentity_3 (k := K) hf).valueNonneg_3 P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem fMembership_36 (hf : f ≠ 0) : f ∈ pImpl ((natDegreeBound K f)⁻) := withZeroIff.2 fun P => by
  rw [subtypeIdentity_3 hf P]; exact le_max_right _ _

theorem mulMemSubmodule_10 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ isReducedCompleteOrthogonal W f, f ∈ V.V) {x : L} (hx : x ∈ submoduleInProof_106 W f n) :
    f * x ∈ submoduleInProof_106 W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := mulMemAdd_2 (fMembership_36 f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem unfoldContainsSpecialLinearLe {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, submoduleBound_39 W f hf hx, P, hP, rfl⟩

theorem residueFieldMemAdd {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ isReducedCompleteOrthogonal W f, f ∈ V.V) {v} (hvImpl : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := hvImpl
  refine ⟨f * x, mulMemSubmodule_10 W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact adjoinSimpleGen_3 f (hP a)

theorem natDegreeLeAdd (hf : Transcendental K f)
    (hclImpl : ∀ x, x ∈ subringInProof_23 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : valuationSubringInProof K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (htrImpl : ∀ x ∈ subringInProof_23 (⊤ : Subring K) f⁻¹, ∃ q : K[X], TraceAevalCondition f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ pImpl (C • (natDegreeBound K f)⁻)) {n : ℕ} {v} (hvImpl : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := hvImpl
  have hm : x * β a ∈ pImpl ((n + C) • (natDegreeBound K f)⁻) := by
    rw [add_smul]; exact mulMemAdd_2 hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact natDegreeLeM_3 hf hclImpl htrImpl hm (hP a)

end Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
