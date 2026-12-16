module
public import P.SmallPlaneModels.FunctionFieldReduction.SubmoduleEqMapDomain
public import P.SmallPlaneModels.FunctionFieldReduction.CardFactorialIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsAlgebraMap2
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsQIdentityGenusIdentity
public import P.SmallPlaneModels.ChartEquations.SubmoduleEqAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure MemSectionsMemAlgebraMapMemData (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ specialisesLeLogHeight F k L x n
  mem : algebraMap K L (h / derivationRatFunc F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem MemSectionsMemAlgebraMapMemData.mul {h h' : K} (hh : R.MemSectionsMemAlgebraMapMemData F x z m h)
    (hh' : R.MemSectionsMemAlgebraMapMemData F x z n h') : R.MemSectionsMemAlgebraMapMemData F x z (m + n) (h * h') := by
  refine ⟨mulMemAdd_20 hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / derivationRatFunc F x z ^ (m + n) = h / derivationRatFunc F x z ^ m * (h' / derivationRatFunc F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] [IsGalois F k] [CharZero F] in
variable (F) in
theorem DependentCondition.transcendentalInProof_11 (hz : R.DependentCondition (algebraMap K L z)) : Transcendental F z :=
  (transcendentalIff_2 k L).1 hz.isSeparating.1

omit [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem DependentCondition.valueNeZero_98 (hx : Transcendental F x) (hz : R.DependentCondition (algebraMap K L z)) :
    derivationRatFunc F x z ≠ 0 := by
  intro h0
  have e := algebraMapIdentity_25 k L hx z
  rw [h0, map_zero] at e
  exact (iffMulIdentityOneIdentity (algebraMapInProof_13 k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem powIff_7 (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / derivationRatFunc F x z ^ n ∈ specialisesLeLogHeight F k L z n ↔ h ∈ specialisesLeLogHeight F k L x n := by
  rw [algebraMapIff_8, algebraMapIff_8, map_div₀, map_pow, algebraMapIdentity_25 k L hx]
  exact (powIff_16 (algebraMapInProof_13 k L hx) (algebraMapInProof_13 k L hz) n _).symm

theorem DependentCondition.withZeroIdentity_9 (hx : Transcendental F x) (hz : R.DependentCondition (algebraMap K L z))
    (hz' : R.DependentCondition (algebraMap K L z')) :
    R.valuationValueGroup (algebraMap K L (derivationRatFunc F x z)) = R.valuationValueGroup (algebraMap K L (derivationRatFunc F x z')) := by
  have hX := algebraMapInProof_13 k L hx
  rw [algebraMapIdentity_25 k L hx, algebraMapIdentity_25 k L hx,
    mulIdentity_36 hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.oneIdentity_96 hz'.mem hz'.cardFactorial_10, mul_one]

theorem iffKeyAlgebraMap (hx : Transcendental F x) (hz : R.DependentCondition (algebraMap K L z))
    (hz' : R.DependentCondition (algebraMap K L z')) {h : K} :
    R.MemSectionsMemAlgebraMapMemData F x z n h ↔ R.MemSectionsMemAlgebraMapMemData F x z' n h := by
  have key : algebraMap K L (h / derivationRatFunc F x z ^ n) ∈ R.W ↔ algebraMap K L (h / derivationRatFunc F x z' ^ n) ∈ R.W := by
    simp only [iffValuationLeOneIff, map_div₀, map_pow, DependentCondition.withZeroIdentity_9 hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem UnivSupCondition_3.sumIffAlgebraMap {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ specialisesLeLogHeight F k L x n)
    (ho : R.UnivSupCondition_3 fun a => algebraMap K L (e a / derivationRatFunc F x z ^ n)) (c : ι → F) :
    R.MemSectionsMemAlgebraMapMemData F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / derivationRatFunc F x z ^ n = ∑ a, c a • (e a / derivationRatFunc F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (UnivSupCondition_3.algebraMapIff_21 ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (UnivSupCondition_3.algebraMapIff_21 ho c).2 hc

omit [IsAlgClosed cardFactorial] in
theorem AlgebraMapGenusIdentityGenusSpanEq.sumIffAlgebraMap_2 (h : R.AlgebraMapGenusIdentityGenusSpanEq K) (hx : Transcendental F x)
    (hz : R.DependentCondition (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (specialisesLeLogHeight F k L x n))) F (specialisesLeLogHeight F k L x n),
      (R.UnivSupCondition_3 fun a => algebraMap K L ((e a : K) / derivationRatFunc F x z ^ n)) ∧
      ∀ c : Fin (finrank F (specialisesLeLogHeight F k L x n)) → F,
        R.MemSectionsMemAlgebraMapMemData F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.transcendentalInProof_11 F
  have hw : derivationRatFunc F x z ^ n ≠ 0 := pow_ne_zero _ (hz.valueNeZero_98 hx)
  have := finiteDimensionalInProof_6 k L hzt n
  obtain ⟨e', heImpl⟩ := h.algebraMapGt_12 (specialisesLeLogHeight F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = derivationRatFunc F x z ^ n * g := fun g => rfl
  have hmapImpl : (specialisesLeLogHeight F k L z n).map (φ : K →ₗ[F] K) = specialisesLeLogHeight F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← powIff_7 hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / derivationRatFunc F x z ^ n, (powIff_7 hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ hmapImpl
  have hr : finrank F (specialisesLeLogHeight F k L z n) = finrank F (specialisesLeLogHeight F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / derivationRatFunc F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.UnivSupCondition_3 fun a => algebraMap K L ((e a : K) / derivationRatFunc F x z ^ n) := by
    convert heImpl.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => UnivSupCondition_3.sumIffAlgebraMap (fun a => (e a).2) ho c⟩

theorem AlgebraMapGenusIdentityGenusSpanEq.submoduleIdentity_126 (h : R.AlgebraMapGenusIdentityGenusSpanEq K) (hx : Transcendental F x)
    (hz : R.DependentCondition (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ genusImpl k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.MemSectionsMemAlgebraMapMemData F x z n (e a))
    (hgen : ∀ f, R.MemSectionsMemAlgebraMapMemData F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span cardFactorial (Set.range fun a => R.existsPresheafStalk (algebraMap K L (e a / derivationRatFunc F x z ^ n))) =
      submoduleInProof_62 cardFactorial (R.existsPresheafStalk (algebraMap K L z)) n := by
  obtain ⟨sp, hspImpl⟩ := h.hcommCells.existsQIdentityGenusIdentity
  have hzt := hz.transcendentalInProof_11 F
  have hw : derivationRatFunc F x z ^ n ≠ 0 := pow_ne_zero _ (hz.valueNeZero_98 hx)
  rw [hspImpl.cardFactorialEqMapDomain_2 h.hcommCells hz n]
  refine hspImpl.submoduleEqMapDomain h (D := (n : ℤ) • supportValuationSubring k (algebraMap K L z))
    (E := specialisesLeLogHeight F k L z n) ?_ (submoduleEqAlgebraMap_3 k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := genusLeDegree hz.isSeparating hn hg
    omega
  · exact (powIff_7 hx hzt).2 (he i).mem_sections
  · intro f hf hfW
    have hf' : f * derivationRatFunc F x z ^ n ∈ specialisesLeLogHeight F k L x n := by
      rw [← powIff_7 hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * derivationRatFunc F x z ^ n / derivationRatFunc F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / derivationRatFunc F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
