import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial
open scoped TensorProduct

namespace PolyEquivTensorSeparableOfTheory

private theorem valueEqZero_105 {K E M : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Algebra.IsAlgebraic K E] [AddCommGroup M] [Module E M]
    (d : Derivation ℤ E M) (h : ∀ c : K, d (algebraMap K E c) = 0) (f : E) : d f = 0 := by
  have hP : ∀ p : K[X], d (aeval f p) = aeval f (derivative p) • d f := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp [h]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n c _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, h, smul_zero, add_zero,
        Derivation.leibniz_pow, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        map_natCast, Nat.add_sub_cancel, zero_add]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hsep : (minpoly K f).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 := hP (minpoly K f)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K f))

private theorem transcendentalAlgebraMap_5 {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))) {x : F} (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [transcendental_iff_injective] at hx ⊢
  let g : k[X] →ₗ[k] F := (aeval x).toLinearMap
  let Φ : k'[X] → F' := fun p => Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F') (LinearMap.lTensor k' g (polyEquivTensor k k' p))
  have hΦ : Function.Injective Φ :=
    hinj.comp ((Module.Flat.lTensor_preserves_injective_linearMap g hx).comp
      (polyEquivTensor k k').injective)
  have heq : ∀ p, Φ p = aeval (algebraMap F F' x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Φ, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n c =>
      simp [Φ, g, aeval_monomial]
  intro p q hpq
  exact hΦ (by rw [heq, heq]; exact hpq)

private theorem algebraMapIdentity_140 (hAlg : CharZeroIsAlgebraicCondition_3) (dvdTrans_2 : TranscendentalIntermediateField)
    {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IrreducibleSubmoduleCondition k F) (hF' : IrreducibleSubmoduleCondition k' F') (fIdentity : IntermediateFieldAdjoinCondition_13 k F k' F')
    (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k)
    (hab : ∀ c : k, a (algebraMap k F c) = algebraMap k F (b c))
    (algebraMapInProof_182 : ∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) :
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
  obtain ⟨x, hx, hfin⟩ := hF.heightOneSpectrumEqAsIdeal
  have : CharZero k := hF.charZeroInProof
  have : CharZero k' := hF'.charZeroInProof
  set K0 := IntermediateField.adjoin k {x} with hK0
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  set x' := algebraMap F F' x with hx'
  have hTranscendentalEqFIdentity : Transcendental k' x' := transcendentalAlgebraMap_5 fIdentity.2 hx
  set hLNonneg := IntermediateField.adjoin k' {x'} with hL0Impl
  have hmem : x' ∈ hLNonneg := IntermediateField.mem_adjoin_simple_self k' x'
  set xNeZeroIsHomogeneousXNotMem : hLNonneg := ⟨x', hmem⟩ with polyEquivTensorInProof
  have hClosedBallMembership : Transcendental k' xNeZeroIsHomogeneousXNotMem := fun h => hTranscendentalEqFIdentity (h.algHom hLNonneg.val)
  have htop : IntermediateField.adjoin k' {xNeZeroIsHomogeneousXNotMem} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F') ∈ (IntermediateField.adjoin k' {xNeZeroIsHomogeneousXNotMem}).map hLNonneg.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  have : CharZero hLNonneg := charZero_of_injective_algebraMap (algebraMap k' hLNonneg).injective
  have hAlgebraMapEqBy_51 : ∀ c ∈ K0, algebraMap F F' c ∈ hLNonneg := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      exact hmem
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F']
      exact hLNonneg.algebraMap_mem _
    | add c e _ _ hc he => rw [map_add]; exact add_mem hc he
    | inv c _ hc => rw [map_inv₀]; exact inv_mem hc
    | mul c e _ _ hc he => rw [map_mul]; exact mul_mem hc he
  have halg : ∀ f : F, IsAlgebraic hLNonneg (algebraMap F F' f) := by
    intro f
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) f
    let φ : K0 →+* hLNonneg := ((algebraMap F F').comp (algebraMap K0 F)).codRestrict hLNonneg
      (fun c => hAlgebraMapEqBy_51 c c.2)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    have hcomp : (algebraMap hLNonneg F').comp φ = (algebraMap F F').comp (algebraMap K0 F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, hpf, map_zero]
  have : Algebra.IsAlgebraic hLNonneg F' := by
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (algebraicClosure hLNonneg F').restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (halg f)
    refine ⟨fun z => ?_⟩
    have hz : z ∈ (algebraicClosure hLNonneg F').restrictScalars k' := hle (fIdentity.1 ▸ trivial)
    exact mem_algebraicClosure_iff.mp hz
  obtain ⟨A1, hPolyEquivTensor_2, hPolyEquivTensor_4⟩ := dvdTrans_2 k' hLNonneg xNeZeroIsHomogeneousXNotMem hClosedBallMembership htop a' 0
  obtain ⟨hMultiEqMatrix, hPolyEquivTensor_3, hPolyEquivTensor⟩ := dvdTrans_2 k' hLNonneg xNeZeroIsHomogeneousXNotMem hClosedBallMembership htop 0 1
  obtain ⟨A2, hA2, -⟩ := hAlg hLNonneg F' A1
  obtain ⟨hMultiEqPow, hModularFormEqBy_2, -⟩ := hAlg hLNonneg F' hMultiEqMatrix
  set A := A2 + algebraMap F F' (a x) • hMultiEqPow with hA
  have hAlgebraMapIdentity_118 : ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k' hLNonneg F', hA, Derivation.add_apply, Derivation.smul_apply,
      hA2, hModularFormEqBy_2, hPolyEquivTensor_2, hPolyEquivTensor_3, Derivation.zero_apply, map_zero, map_zero, smul_zero, add_zero,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨A, ?_, hAlgebraMapIdentity_118⟩
  set d : Derivation ℤ F F' := A.compAlgebraMap F - (Algebra.linearMap F F').compDer a with hd
  have hAddEqMulNonneg_3 : ∀ c : K0, d (algebraMap K0 F c) = 0 := by
    rintro ⟨c, hc⟩
    show d c = 0
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      have h1 : A x' = algebraMap F F' (a x) := by
        have hx0 : x' = algebraMap hLNonneg F' xNeZeroIsHomogeneousXNotMem := rfl
        rw [hx0, hA, Derivation.add_apply, Derivation.smul_apply, hA2, hModularFormEqBy_2, hPolyEquivTensor_4, hPolyEquivTensor, map_zero,
          map_one, zero_add, smul_eq_mul, mul_one]
      have h2 : A (algebraMap F F' x) = algebraMap F F' (a x) := h1
      simp [hd, Derivation.compAlgebraMap, h2]
    | algebraMap r =>
      have h1 : A (algebraMap F F' (algebraMap k F r)) = algebraMap F F' (a (algebraMap k F r)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F', hAlgebraMapIdentity_118, algebraMapInProof_182,
          hab, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      simp [hd, Derivation.compAlgebraMap, h1]
    | add c e _ _ hc he => rw [map_add, hc, he, add_zero]
    | inv c _ hc => rw [Derivation.leibniz_inv, hc, smul_zero]
    | mul c e _ _ hc he => rw [Derivation.leibniz, hc, he, smul_zero, smul_zero, add_zero]
  intro f
  have := valueEqZero_105 d hAddEqMulNonneg_3 f
  simpa [hd, Derivation.compAlgebraMap, sub_eq_zero] using this

end PolyEquivTensorSeparableOfTheory

theorem hFFIdentity_2 : ArithmeticCondition_388 := by
  intro hAlg dvdTrans_2 k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' fIdentity
  have h2 := fun a a' b hab algebraMapInProof_182 =>
    PolyEquivTensorSeparableOfTheory.algebraMapIdentity_140 hAlg dvdTrans_2 hF hF' fIdentity a a' b hab algebraMapInProof_182
  refine ⟨fun D => ?_, h2⟩
  obtain ⟨A, hAF, hCoefEqSumNonneg⟩ := h2 (D.restrictScalars ℤ) 0 0 (by simp) (by simp)
  have hA0Impl : ∀ c : k', A (algebraMap k' F' c) = 0 := fun c => by simp [hCoefEqSumNonneg c]
  refine ⟨Derivation.mk' ⟨⟨A, A.map_add⟩, fun c z => ?_⟩ (fun u v => A.leibniz u v), ?_⟩
  · simp [Algebra.smul_def, Derivation.leibniz, hA0Impl]
  · intro f
    exact hAF f

end Arithmetic.FunctionFieldCurves
