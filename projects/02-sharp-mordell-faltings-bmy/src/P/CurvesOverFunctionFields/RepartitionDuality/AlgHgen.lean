import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField FieldOfModuli
open scoped Classical

private theorem valueEqZero_895 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem algHgen : CombConditionCondition := by
  intro evalEqPow g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.aevalEqAlgebraMap
  have := hG.alg
  obtain ⟨hHgenToRingHom, hgen', -⟩ := evalEqPow.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : IrreducibleSubmoduleCondition Ω' F' := hHgenToRingHom
  have hgg : genusImpl Ω' F' = g := by rw [hgen', hG.genusIdentity]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d hd0Impl hdy using fun l : ι =>
    ((evalEqPow.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' deriveInProof deriveInProof_2 using fun l : ι =>
    ((evalEqPow.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have hDerive : ∀ l c, d' l (i c) = i (d l c) := fun l c => deriveInProof l c
  have hgateInProof : ∀ l, ProjectiveVarietiesCondition_3 (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, hDerive l, hd0Impl l w]
    simp
  have hnfImpl : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have algebraMapInProof_147 := evalEqPow.atTopAlgebraMap Ω' F' (by omega) _ (by
      intro w
      simp [fun l => hgateInProof l w]) hc
    letI : Algebra (logBound_13 Ω F) Ω' := (i.toRingHom.comp (algebraMap (logBound_13 Ω F) Ω)).toAlgebra
    have : CharZero (logBound_13 Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[logBound_13 Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have hkill : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact valueEqZero_895 (K := logBound_13 Ω F) _
        (fun μ => algebraMapInProof_147 _ (evalEqPow.subringCondition_8 Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := hkill (y m)
    simp [hDerive, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((evalEqPow.pairing Ω' F' X').1 (d' l) 0).exists
  exact (evalEqPow.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 hnfImpl q hq (fun l => h _ _ (ha l).1)

end Arithmetic.FunctionFieldCurves.PointsImpl
