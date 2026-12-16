module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open IntermediateField KaehlerDifferential

namespace Lift

variable {K : Type} [Field K] [CharZero K]

theorem formallyEtaleAlgebraicClosure_2 : Algebra.FormallyEtale K (AlgebraicClosure K) :=
  Algebra.FormallyEtale.of_isSeparable ..

def castSuccEqLast (D : Derivation ℚ K K) : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K) :=
  haveI := formallyEtaleAlgebraicClosure_2 (K := K)
  ((((Algebra.linearMap K (AlgebraicClosure K)).compDer D).liftKaehlerDifferential.liftBaseChange
      (AlgebraicClosure K)) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ (AlgebraicClosure K))

theorem algebraMapIdentity_70 (D : Derivation ℚ K K) (z : K) :
    castSuccEqLast D (algebraMap K (AlgebraicClosure K) z) = algebraMap K (AlgebraicClosure K) (D z) := by
  have := formallyEtaleAlgebraicClosure_2 (K := K)
  simp [castSuccEqLast, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

omit [CharZero K] in
theorem comapEqO (O : ValuationSubring K) :
    ∃ O' : ValuationSubring (AlgebraicClosure K), O'.comap (algebraMap K _) = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxO
  have hx0 : x ≠ 0 := fun h => hxO (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
  obtain ⟨v, hvImpl⟩ := (hloc.map_nonunit (⟨x⁻¹, hinv⟩ : O) (IsUnit.of_mul_eq_one
    (⟨algebraMap K _ x, hx⟩ : A) (Subtype.ext (by simp [hx0])))).exists_right_inv
  have hv' : v.1 = x := by
    have := congrArg Subtype.val hvImpl
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact ((inv_mul_eq_one₀ hx0).1 this).symm
  exact hxO (hv' ▸ v.2)

theorem isAlgebraicGtCoord (P : ComputableIrreducibleCondition K) (z : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) P.x,
      algebraMap K (AlgebraicClosure K) P.y⟯ z := by
  let F := ℚ⟮P.x, P.y⟯
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic F K := ⟨P.isAlgebraicAdjoin⟩
  have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  have hmem : ∀ a : F, φ a ∈ ℚ⟮φ P.x, φ P.y⟯ := by
    intro a
    have h : F.map φ = ℚ⟮φ P.x, φ P.y⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    exact h ▸ ⟨a, a.2, rfl⟩
  let g : F →+* ℚ⟮φ P.x, φ P.y⟯ := (φ.toRingHom.comp F.val.toRingHom).codRestrict _ hmem
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).2 hp, ?_⟩
  exact (Polynomial.eval₂_map g _ z).trans hpz

def finsuppEqAdd (P : ComputableIrreducibleCondition K) : ComputableIrreducibleCondition (AlgebraicClosure K) where
  x := algebraMap K _ P.x
  y := algebraMap K _ P.y
  D₁ := castSuccEqLast P.D₁
  D₂ := castSuccEqLast P.D₂
  independent := by
    convert P.independent.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective using 1
    ext i; fin_cases i <;> rfl
  isAlgebraicAdjoin := isAlgebraicGtCoord P
  dual := by
    obtain ⟨h1, h2, h3, h4⟩ := P.dual
    simp [algebraMapIdentity_70, h1, h2, h3, h4]

end Lift

open Lift in
theorem lift : Lift := by
  intro K _ _ P O
  obtain ⟨O', hO'⟩ := comapEqO O
  exact ⟨finsuppEqAdd P, O', rfl, rfl, hO', fun z => ⟨algebraMapIdentity_70 _ z, algebraMapIdentity_70 _ z⟩⟩

end Arithmetic.Deduction.RationalValues
