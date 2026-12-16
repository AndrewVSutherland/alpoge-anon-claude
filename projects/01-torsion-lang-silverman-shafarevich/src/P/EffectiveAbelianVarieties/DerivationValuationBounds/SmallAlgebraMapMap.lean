module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial
open scoped NNReal ENNReal

namespace ZeroEquivZeroEquivTheory

section SubgroupCoreConditionCondition
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem coeffIdentity_5 {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : natDegreeIdentity L φ x = natDegreeIdentity L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [natDegreeIdentity, exteriorPower.zeroEquiv_ιMulti] using this

theorem eMemO {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : RegularOn L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end SubgroupCoreConditionCondition

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem existsRingEquivOfBijective (a : K →+* AlgebraicClosureCarrier) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* AlgebraicClosureCarrier, IsCompositumAlgebraMapCondition a ψ ∧ ValuationSubringRegularOnCondition (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* AlgebraicClosureCarrier := a.comp e.symm.toRingHom
  have hLamMembership_2 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have finsuppSingle_54 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => hLamMembership_2 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap AlgebraicClosureCarrier AlgebraicClosureCarrier).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicClosureCarrier (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicClosureCarrier (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero finsuppSingle_54, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [natDegreeIdentity, inv_mul_cancel₀ finsuppSingle_54]

theorem equivAlgEquivMap (hs : Function.Surjective (algebraMap K E)) : BijectiveOfRealCondition K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem isAlgebraicInProof_114 (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ CoeffEvalCondition_2 w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end ZeroEquivZeroEquivTheory

open ZeroEquivZeroEquivTheory in
public theorem smallAlgebraMapMap : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → SubalgebraIsSmoothPlaceCondition → DimFunctionFieldCondition := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := existsRingEquivOfBijective (algebraMap K AlgebraicClosureCarrier) hs h0 (m.coeff : A.functionField)
    (fun j => (m.coord j : A.functionField)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have actionInProof_13 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K AlgebraicClosureCarrier d := RingHom.congr_fun hψ.1
  let _ : Algebra AlgebraicClosureCarrier ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : MvPolynomialAevalCondition_17 s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap AlgebraicClosureCarrier ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.functionField →+* ℂ := (algebraMap AlgebraicClosureCarrier ℂ).comp ψ
  let B := Subfield.closure (Set.range (algebraMapIdentity K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => isAlgebraicInProof_114 w B y hy)
    A.functionField 0 Fin.elim0 ζ (equivAlgEquivMap hs) (RingHom.ext fun d => by simp [ζ, actionInProof_13])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, actionInProof_13]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.functionField c * m.coeff ∈ O := by
    refine eMemO (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.functionField (m.coord j : A.functionField)) ?_
    simpa [TopFormModel.algebraMapCoeff, smul_smul] using hreg
  have h1 : s.v (algebraMap K AlgebraicClosureCarrier c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, actionInProof_13] using this
  simp only [valuationInProof_3, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨hvImpl, T₀, χ, -, e, rfl⟩ := ht
  have hχ := coeffIdentity_5 h0 e
  have hAlgebraMapIdentity_77 : v χ = s.v χ := by simpa using hvImpl.const χ
  rw [← hχ, map_mul] at *
  rw [hAlgebraMapIdentity_77, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end Arithmetic.AbelianHeights.RelativeForm
