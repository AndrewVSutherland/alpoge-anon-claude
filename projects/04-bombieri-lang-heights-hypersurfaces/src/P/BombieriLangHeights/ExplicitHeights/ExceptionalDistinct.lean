module
public import P.BombieriLangHeights.ExplicitHeights.BoundedDegreeEqAeval
public import P.BombieriLangHeights.ExplicitHeights.MapProdProdNeZeroIff
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

private theorem aevalIdentity_431 {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem polynomialIdentity_6 {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (aevalIdentity_431 S.val y p).symm

private theorem valueNeZero_437 {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem specialisesInProof (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.SubalgebraPairData f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    Specialises P.x fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩ := by
  intro p hp
  rw [aevalIdentity_431 φ (fun i => (⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [polynomialIdentity_6]
    exact hp
  rw [h0, map_zero]

private theorem mvPolynomialNeZero {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem exceptionalDistinct (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.SubalgebraPairData f) (hLogLeU : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, hLogLeU⟩ ≠ 0 ∧ ¬ Exceptional e fun i => φ ⟨P.x (T i), U.singleMemAntidiagonalTupleMem (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | Bounded e H}
  have hS : S.Finite := mvPolynomialBoundedDegree_3 (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := Arithmetic.V.BoundedDegreeImpl.mapProdProdNeZeroIff_2 P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.localizationAwayMap g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.SubalgebraPairData.insertAeval P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact valueNeZero_437 φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, hH0, hHe, hH⟩
    have hvH : v H ∈ P.localizationAwayMap g := mem _ (Or.inl (Or.inr ⟨H, hHe, rfl⟩))
    have hMemIdentity_3 : (v H)⁻¹ ∈ P.localizationAwayMap g := mem _ (Or.inr ⟨H, hHe, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.subsetAdjoinMemInsertOfMemMem g (T i)⟩ : P.localizationAwayMap g)) H = ⟨v H, hvH⟩ := by
      apply Subtype.val_injective
      rw [polynomialIdentity_6]
      rfl
    refine valueNeZero_437 φ (a := ⟨v H, hvH⟩) (b := ⟨(v H)⁻¹, hMemIdentity_3⟩)
      (Subtype.ext (mul_inv_cancel₀ (mvPolynomialNeZero hT hH0))) ?_
    exact (congrArg φ hy.symm).trans ((aevalIdentity_431 φ _ H).symm.trans hH)

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
