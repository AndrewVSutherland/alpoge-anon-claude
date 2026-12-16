import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldHeightOneSpectrum

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

section Dual
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ω : Basis ι ℤ (𝓞 F))

private def basisFinrank_6 : Basis ι ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def basisFinrank : Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)

private theorem basisFinrankIdentity (j : ι) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem traceIdentity_29 (k j : ι) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem traceEqBasisFinrank (k : ι) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceIdentity_29, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem traceEqRepr_2 (k : ι) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]

private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankIdentity, basisFinrank]
  congr 1
  ring

private theorem basisFinrankEqRepr (x : 𝓞 F) (k : ι) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankIdentity]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem basisFinrankMemFractionalIdeal (k : ι) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm

private theorem basisFinrankIdentity_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (k : ι) :
    ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

private theorem sumEqRepr (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) :
    ∃ z : ι → 𝓞 F, ∑ k, ω k * z k = δ ∧
      ∀ x : 𝓞 F, ∀ k, x * z k = ∑ j, ω.repr (x * ω j) k • z j := by
  choose z hz using basisFinrankIdentity_2 ω δ hδ
  have hz' : ∀ k, algebraMap (𝓞 F) F (z k) = algebraMap (𝓞 F) F δ * basisFinrank ω k := hz
  refine ⟨z, ?_, fun x k => ?_⟩
  · apply RingOfIntegers.coe_injective
    have h : ∑ j, algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F (ω j) * basisFinrank ω j) =
        algebraMap (𝓞 F) F δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun y : F => (δ : F) * y) (basisFinrankEqOne ω)).trans (mul_one _)
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz']
    ring
  · apply RingOfIntegers.coe_injective
    have h : algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F x * basisFinrank ω k) =
        ∑ j, algebraMap (𝓞 F) F δ * (((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun y : F => (δ : F) * y) (basisFinrankEqRepr ω x k)
    rw [map_sum, map_mul, hz', mul_left_comm, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hz', zsmul_eq_mul]
    ring

end Dual

theorem ringOfIntegersBasis_2 : NumberFieldDifferentIdealCondition_3 := by
  intro F _ _ δ x hδ
  classical
  set ω := RingOfIntegers.basis F
  obtain ⟨z, hsum, hmul⟩ := sumEqRepr ω δ hδ
  have hA : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) + δ • KaehlerDifferential.D ℤ (𝓞 F) x := by
    rw [Finset.smul_sum, ← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_add, smul_smul]
    rw [mul_comm (ω k) x]
  have hB : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) := by
    simp only [hmul, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ k, ω k • (ω.repr (x * ω j) k • KaehlerDifferential.D ℤ (𝓞 F) (z j)) =
        (ω.repr (x * ω j) k • ω k) • KaehlerDifferential.D ℤ (𝓞 F) (z j) := fun k => by
      rw [smul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ω.sum_repr, smul_smul]
  have h := hA.symm.trans hB
  simpa using h

end Arithmetic.AllDegreesForm
