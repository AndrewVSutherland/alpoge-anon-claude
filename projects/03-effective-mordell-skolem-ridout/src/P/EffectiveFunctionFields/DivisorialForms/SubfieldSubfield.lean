module
public import P.EffectiveFunctionFields.DivisorialForms.DerivationEqSum
public import P.EffectiveFunctionFields.DivisorialForms.HgoodValuationCondition
public import P.EffectiveFunctionFields.DivisorialForms.AlgOfSizeGt

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private def subalgebraSubalgebraOpens_3 (g M : ℕ) : Subalgebra ℚ (subalgebraOpens g) where
  carrier := {F | algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F ∈ subfieldInProof_36 g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (a * b) ∈ subfieldInProof_36 g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (a + b) ∈ subfieldInProof_36 g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (algebraMap ℚ (subalgebraOpens g) q) ∈ subfieldInProof_36 g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem detMemS_3 {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem subfieldInclusion_2 (h : ArithmeticAbelianHeightsCondition_13 g M) :
    (subalgebraInProof_38 g M : Set (FractionRingSubalgebraOpensCarrier g)) ⊆ subfieldInProof_36 g M := by
  obtain ⟨-, -, -, -, htrImpl, -, -, hradImpl, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := valueNeZero_178 hradImpl
  obtain ⟨D, -, hDmem, hchain⟩ := derivationEqSum_5 htrImpl hf₀
  have hgen : ∀ o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)), algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
      (o.elim (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M))
        (Sum.elim (expInProof_5 M) (Sum.elim (subalgebraOpens_3 M) (subalgebraOpens_4 M)))) ∈ subfieldInProof_36 g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : subalgebraSubalgebraOpens g M ≤ subalgebraSubalgebraOpens_3 g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : arithmeticAbelianHeights_4 g → subalgebraOpens g := Function.update (fun s => expInProof_5 M (f s)) i F
    have hF' : ∀ s, algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F' s) ∈ subfieldInProof_36 g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_5 F') ∈ subfieldInProof_36 g M
    rw [← matrixEqAlgebraMap]
    have hmat : (Matrix.of fun a j : arithmeticAbelianHeights_4 g =>
        derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F' j))) =
        (Matrix.of fun a k : arithmeticAbelianHeights_4 g => derivationInProof_16 a (algebraMapExp M (f₀ k))) *
          Matrix.of fun k j : arithmeticAbelianHeights_4 g => D k (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [hmat, Matrix.det_mul]
    refine mul_mem ?_ (detMemS_3 _ _ fun k j => hDmem k _ (hF' j))
    rw [show (Matrix.of fun a k : arithmeticAbelianHeights_4 g => derivationInProof_16 a (algebraMapExp M (f₀ k))) =
      Matrix.of fun a k => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_5 M (f₀ k))) from rfl,
      matrixEqAlgebraMap]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem subfieldSubfield : SubfieldClosureCondition := by
  intro g M h x hx
  have hK : subfieldInProof_29 g M ≤ subfieldInProof_36 g M :=
    Subfield.closure_le.mpr (subfieldInclusion_2 h)
  have hmapImpl : subfieldInProof_36 g M ≤
      (Subfield.closure (Set.range fun o => submoduleField_2 g M (.inl o))).comap (fractionRingSubalgebraOpens g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change fractionRingSubalgebraOpens g (frameInProof_32 g M o) ∈ Subfield.closure (Set.range fun o => submoduleField_2 g M (.inl o))
    rw [inlIdentity_46]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact hmapImpl (hK hx)

end Arithmetic.AbelianHeights.SizedThetaPresentations
