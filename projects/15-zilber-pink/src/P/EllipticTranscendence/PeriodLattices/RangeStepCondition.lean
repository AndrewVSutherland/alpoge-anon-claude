import Mathlib
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory

open Polynomial

noncomputable section

def RangeStepCondition_4 : Type := ℂ

instance instFieldInProof_2 : Field RangeStepCondition_4 := inferInstanceAs (Field ℂ)

instance instIsAlgClosed : IsAlgClosed RangeStepCondition_4 := inferInstanceAs (IsAlgClosed ℂ)

theorem castSuccEqLast {R : Type} [CommRing R] [IsDomain R] (α α' : R →+* ℂ)
    (hα : Function.Injective α) (hα' : Function.Injective α')
    (halg : ∀ z : ℂ, ∃ p : R[X], p ≠ 0 ∧ p.eval₂ α z = 0) :
    ∃ σ : ℂ →+* ℂ, σ.comp α = α' := by
  let _ : Algebra R ℂ := α.toAlgebra
  let _ : Algebra R RangeStepCondition_4 := (show R →+* RangeStepCondition_4 from α').toAlgebra
  have _ : Module.IsTorsionFree R ℂ := (Module.isTorsionFree_iff_algebraMap_injective).2 hα
  have _ : Module.IsTorsionFree R RangeStepCondition_4 := (Module.isTorsionFree_iff_algebraMap_injective).2 hα'
  have _ : Algebra.IsAlgebraic R ℂ := ⟨fun z => by
    obtain ⟨p, hp, h⟩ := halg z
    exact ⟨p, hp, by rw [aeval_def]; exact h⟩⟩
  let L : ℂ →ₐ[R] RangeStepCondition_4 := IsAlgClosed.lift
  refine ⟨(show ℂ →+* ℂ from L.toRingHom), ?_⟩
  ext r
  exact L.commutes r

theorem toRingHomEqZero_2 (K : Type) [Field K] [Algebra K ℂ] (B : Set ℂ)
    (hB : IsTranscendenceBasis K ((↑) : B → ℂ)) (z : ℂ) :
    ∃ p : (MvPolynomial B K)[X], p ≠ 0 ∧
      p.eval₂ (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom z = 0 := by
  obtain ⟨p, hp, hz⟩ := (hB.isAlgebraic).isAlgebraic z
  refine ⟨p.map (hB.1.aevalEquiv.symm : _ →+* MvPolynomial B K), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff hB.1.aevalEquiv.symm.injective).2 hp
  · rw [Polynomial.eval₂_map]
    rw [aeval_def] at hz
    have hc : (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom.comp
        (hB.1.aevalEquiv.symm : _ →+* MvPolynomial B K) =
        algebraMap (Algebra.adjoin K (Set.range ((↑) : B → ℂ))) ℂ := by
      refine RingHom.ext fun a => ?_
      have h1 := hB.1.algebraMap_aevalEquiv (hB.1.aevalEquiv.symm a)
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hc]
    exact hz

theorem algebraicIndepOnAlgebraic_2 : JInvariantUnlikelyIntersections.C.MvPolynomialAlgebraicNumbers := by
  intro K _ _ y hy m
  have hind : AlgebraicIndepOn K id ({y} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (x := fun i : ({y} : Set ℂ) => id (i : ℂ))
      ⟨y, rfl⟩).2 hy
  obtain ⟨B, hyBImpl, hB⟩ := exists_isTranscendenceBasis_superset hind
  let i0 : B := ⟨y, hyBImpl rfl⟩
  let c : B → K := fun i => if i = i0 then (m : K) else 0
  let φ : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i))
  let ψ : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (c i))
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, ψ]
  have hInjectiveEqHahnSeries : Function.Injective φ := fun a b h => by
    have ha := AlgHom.congr_fun hψφ a
    have hb := AlgHom.congr_fun hψφ b
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let α : MvPolynomial B K →+* ℂ := (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom
  have hα : Function.Injective α := fun a b h => hB.1 h
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := castSuccEqLast α (α.comp φ.toRingHom) hα (hα.comp hInjectiveEqHahnSeries) (toRingHomEqZero_2 K B hB)
  refine ⟨{ hValueNonneg_29 with commutes' := fun k => ?_ }, ?_⟩
  · have h := congrArg (fun f => f (MvPolynomial.C k)) algebraMapInProof_146
    simpa [α] using h
  · have h := congrArg (fun f => f (MvPolynomial.X i0)) algebraMapInProof_146
    simpa [α, φ, c, i0] using h

theorem injectiveMvPolynomial_15 (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    [Algebra K ℂ] (ι : F →ₐ[K] ℂ) (B : Set ℂ) (hB : AlgebraicIndependent K ((↑) : B → ℂ)) :
    Function.Injective (MvPolynomial.eval₂Hom (ι : F →+* ℂ) ((↑) : B → ℂ)) := by
  let _ : Algebra F ℂ := (ι : F →+* ℂ).toAlgebra
  have _ : IsScalarTower K F ℂ := IsScalarTower.of_algebraMap_eq (fun k => (ι.commutes k).symm)
  exact hB.extendScalars F

theorem existsIsTranscendenceBasisMv : JInvariantUnlikelyIntersections.C.IsAlgebraicCondition_7 := by
  intro K F _ _ _ _ _ ι ι'
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  let α : MvPolynomial B F →+* ℂ := MvPolynomial.eval₂Hom (ι : F →+* ℂ) ((↑) : B → ℂ)
  let α' : MvPolynomial B F →+* ℂ := MvPolynomial.eval₂Hom (ι' : F →+* ℂ) ((↑) : B → ℂ)
  have hα : Function.Injective α := injectiveMvPolynomial_15 K F ι B hB.1
  have hα' : Function.Injective α' := injectiveMvPolynomial_15 K F ι' B hB.1
  have halg : ∀ z : ℂ, ∃ p : (MvPolynomial B F)[X], p ≠ 0 ∧ p.eval₂ α z = 0 := by
    intro z
    obtain ⟨p, hp, hz⟩ := toRingHomEqZero_2 K B hB z
    let f : MvPolynomial B K →+* MvPolynomial B F := MvPolynomial.map (algebraMap K F)
    have hf : Function.Injective f := MvPolynomial.map_injective _ (algebraMap K F).injective
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : α.comp f = (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [α, f]
      · intro i
        simp [α, f]
    rw [hc]
    exact hz
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := castSuccEqLast α α' hα hα' halg
  refine ⟨{ hValueNonneg_29 with commutes' := fun k => ?_ }, ?_⟩
  · have h := congrArg (fun g => g (MvPolynomial.C (algebraMap K F k))) algebraMapInProof_146
    simpa [α, α'] using h
  · ext f
    have h := congrArg (fun g => g (MvPolynomial.C f)) algebraMapInProof_146
    simpa [α, α'] using h

theorem charZeroAlgebraMap_6 (hA : JInvariantUnlikelyIntersections.C.IsAlgebraicCondition_7) : JInvariantUnlikelyIntersections.C.IsAlgebraicRangeCondition_2 := by
  intro K _ _ y hy hfix
  have _ : CharZero K := ⟨fun a b h => by
    have h' := congrArg (algebraMap K ℂ) h
    simpa using h'⟩
  have hint : IsIntegral K y := hy.isIntegral
  by_contra hNeInProof
  have h2 : 2 ≤ (minpoly K y).natDegree := (minpoly.two_le_natDegree_iff hint).2 hNeInProof
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have hcard : ((minpoly K y).aroots ℂ).card = (minpoly K y).natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  have hnd : ((minpoly K y).aroots ℂ).Nodup := Polynomial.nodup_roots hsep.map
  have _ : FiniteDimensional K (IntermediateField.adjoin K ({y} : Set ℂ)) := IntermediateField.adjoin.finiteDimensional hint
  have hallImpl : ∀ z ∈ (minpoly K y).aroots ℂ, z = y := by
    intro z hz
    let ι' : (IntermediateField.adjoin K ({y} : Set ℂ)) →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hint).symm ⟨z, hz⟩
    obtain ⟨σ, hσ⟩ := hA K (IntermediateField.adjoin K ({y} : Set ℂ)) (IsScalarTower.toAlgHom K (IntermediateField.adjoin K ({y} : Set ℂ)) ℂ) ι'
    have h := congrArg (fun g => g (IntermediateField.AdjoinSimple.gen K y)) hσ
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ι',
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen] at h
    rw [← h]
    simpa using hfix σ
  have hle : (minpoly K y).aroots ℂ ≤ {y} :=
    (Multiset.le_iff_subset hnd).2 (fun z hz => by simp [hallImpl z hz])
  have := Multiset.card_le_card hle
  simp at this
  omega

theorem arootsInProof_4 : JInvariantUnlikelyIntersections.C.EvalEvalCondition := ⟨existsIsTranscendenceBasisMv, charZeroAlgebraMap_6 existsIsTranscendenceBasisMv⟩

end

end JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory

namespace JInvariantUnlikelyIntersections.C

theorem finBasisUniv : JInvariantUnlikelyIntersections.C.MvPolynomialAlgebraicNumbers := JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory.algebraicIndepOnAlgebraic_2

theorem arootsInProof_2 : JInvariantUnlikelyIntersections.C.IsAlgebraicCondition_7 := JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory.existsIsTranscendenceBasisMv

theorem arootsInProof_3 : JInvariantUnlikelyIntersections.C.IsAlgebraicRangeCondition_2 := JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory.charZeroAlgebraMap_6 JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory.existsIsTranscendenceBasisMv

theorem arootsInProof : JInvariantUnlikelyIntersections.C.EvalEvalCondition := JInvariantUnlikelyIntersections.C.CardArootsEqNatDegreeTwoLeNatTheory.arootsInProof_4

end JInvariantUnlikelyIntersections.C
