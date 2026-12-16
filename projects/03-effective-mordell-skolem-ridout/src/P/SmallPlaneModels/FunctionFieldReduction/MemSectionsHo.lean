module
public import P.SmallPlaneModels.FunctionFieldReduction.MemSectionsIsSeparating
public import P.SmallPlaneModels.FunctionFieldReduction.MapRingHomEqAevalAeval

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem MemSectionsMemAlgebraMapMemData.smul {x z h : K} {n : ℕ} (hh : R.MemSectionsMemAlgebraMapMemData F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.MemSectionsMemAlgebraMapMemData F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [submoduleInProof_4 k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem oneIdentity_145 (hx : Transcendental F x) : derivationRatFunc F x x = 1 :=
  (algebraMap K L).injective (by
    rw [algebraMapIdentity_25 k L hx, oneIdentity_3 (algebraMapInProof_13 k L hx), map_one])

theorem algebraMapIff_62 (hx : Transcendental F x) {h : K} :
    R.MemSectionsMemAlgebraMapMemData F x x n h ↔ h ∈ specialisesLeLogHeight F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / derivationRatFunc F x x ^ n = h := by rw [oneIdentity_145 k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem UnivSupCondition_3.algebraMapIff_62 (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = specialisesLeLogHeight F k L x n)
    (ho : R.UnivSupCondition_3 fun a => algebraMap K L (e a)) {h : K} :
    R.MemSectionsMemAlgebraMapMemData F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / derivationRatFunc F x x ^ n = g := fun g =>
    by rw [oneIdentity_145 k L hx, one_pow, div_one]
  have heImpl : ∀ a, e a ∈ specialisesLeLogHeight F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.UnivSupCondition_3 fun a => algebraMap K L (e a / derivationRatFunc F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (UnivSupCondition_3.sumIffAlgebraMap heImpl ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (UnivSupCondition_3.sumIffAlgebraMap heImpl ho' c).2 hc

variable [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

theorem OrthonormalCondition.algebraMapIff_30 (hx : Transcendental F x)
    (hz : R.DependentCondition (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.OrthonormalCondition (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.DependentCondition (algebraMap K L u)) (hy : R.valuationValueGroup (algebraMap K L y) = 1)
    (hh : h ∈ specialisesLeLogHeight F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * derivationRatFunc F x u ^ n = h * y) :
    R.MemSectionsMemAlgebraMapMemData F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [iffKeyAlgebraMap hx hz hu]
  have hd : derivationRatFunc F x u ^ n ≠ 0 := pow_ne_zero _ (hu.valueNeZero_98 hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / derivationRatFunc F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have hvImpl : algebraMap K L (h / derivationRatFunc F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, iffValuationLeOneIff, iffValuationLeOneIff, map_div₀, hy, div_one]
  rw [← hf.algebraMapIff_11 hA, ← hvImpl]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem MemSectionsMemAlgebraMapMemData.algebraMapMemSubmodule_7 {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition} (hspImpl : R.MapDomainCondition sp)
    (hg : R.IsSmoothIsSaturatedCondition) (hx : Transcendental F x) (hz : R.DependentCondition (algebraMap K L z)) {h : K}
    (hh : R.MemSectionsMemAlgebraMapMemData F x z n h) :
    algebraMap K L (h / derivationRatFunc F x z ^ n) ∈ submoduleInProof_62 k (algebraMap K L z) n ∧
      R.existsPresheafStalk (algebraMap K L (h / derivationRatFunc F x z ^ n)) ∈ submoduleInProof_62 cardFactorial (R.existsPresheafStalk (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / derivationRatFunc F x z ^ n) ∈ submoduleInProof_62 k (algebraMap K L z) n :=
    (powIff_7 hx (hz.transcendentalInProof_11 F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [hspImpl.cardFactorialEqMapDomain_2 hg hz n]
  exact hspImpl _ _ h1

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
