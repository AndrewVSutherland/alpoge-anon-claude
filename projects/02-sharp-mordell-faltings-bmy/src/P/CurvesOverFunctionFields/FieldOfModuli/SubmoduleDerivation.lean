import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory

open Arithmetic.FunctionFieldCurves

def submoduleDerivation_2 (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | ProjectiveVarietiesCondition_3 d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem dEqZero_35 (hD : IntermediateFieldAdjoinCondition_3) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : ProjectiveVarietiesCondition_3 d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem submoduleDerivationEqS (hD : IntermediateFieldAdjoinCondition_3) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (submoduleDerivation_2 Ω) ∧ Module.finrank Ω (submoduleDerivation_2 Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : submoduleDerivation_2 Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact dEqZero_35 hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, he2Impl⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => he2Impl i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def intermediateFieldInProof_25 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : ProjectiveVarietiesCondition_3 d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivWeierstrassPEqZero (hD : IntermediateFieldAdjoinCondition_3) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : ProjectiveVarietiesCondition_3 d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ intermediateFieldInProof_25 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueEqZero_982 : (0 : EqnLocallyOpensToBaseData k F).asIdealEqP = 0 := by
  simp [EqnLocallyOpensToBaseData.asIdealEqP]

omit [IrreducibleSubmoduleCondition k F] in
private theorem finsuppEqMul (P : PlaceImpl k F) (n : ℤ) :
    EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n) = n := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

theorem finrankEqGenus_6 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * genusImpl k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.saturationInProof k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.ratFunc_7 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, valueEqZero_982, hK] at h
  unfold Frame.R
  linarith

theorem finrankEqGenus_4 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {N : ℕ}
    (hN : 2 * (genusImpl k F : ℤ) - 2 < N) :
    (Module.finrank k (pImpl k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - genusImpl k F := by
  have h := hL.ratFunc_10 k F (Finsupp.single P (N : ℤ)) (by rw [finsuppEqMul]; exact hN)
  rw [finsuppEqMul] at h
  exact h

theorem existsFinsuppSingle (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {N : ℕ} (hN : 2 * genusImpl k F ≤ N + 1) :
    ∃ u ∈ pImpl k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.oneLeFinrank (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.ratFunc_14 k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [finsuppEqMul]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : pImpl k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ pImpl k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.placeCondition k F _ u).mp hu
    rw [hL.placeCondition k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (pImpl k (Finsupp.single P (N : ℤ))) := hL.ratFunc_5 k F _
  have := Submodule.finrank_mono hle
  omega

end Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory
