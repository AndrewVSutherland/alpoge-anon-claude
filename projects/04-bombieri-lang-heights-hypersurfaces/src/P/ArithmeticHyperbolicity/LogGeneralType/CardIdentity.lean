import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.LogGeneralType.RepNonzeroIdeal
import P.ArithmeticHyperbolicity.LogGeneralType.IdealIsPrime

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.IsHomogeneousZeroRenameIsTheory

section Spread

variable {σ τ : Type} (ι : τ → σ)

def cardBound {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def mvPolynomialInProof_452 {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (cardBound ι X) P

variable {ι}

theorem cardBoundIdentity {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    cardBound ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem cardBoundEqZero {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    cardBound ι y i = 0 := by
  rw [cardBound, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem cardBoundEqX_2 {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : cardBound ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact cardBoundIdentity hι _ j
  · rw [cardBoundEqZero _ hi, hx i hi]

theorem cardBoundIdentity_6 {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    cardBound ι (c • y) = c • cardBound ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, cardBoundIdentity hι]
  · simp only [Pi.smul_apply, cardBoundEqZero _ hi, smul_zero]

theorem injectiveCardBound {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (cardBound (L := L) ι) := by
  intro y y' h
  funext j
  rw [← cardBoundIdentity hι y j, ← cardBoundIdentity hι y' j, h]

theorem aevalIdentity_383 {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (mvPolynomialInProof_452 ι P) = aeval (cardBound ι y) P := by
  change aeval y (bind₁ (cardBound ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [cardBoundIdentity hι, cardBoundIdentity hι, aeval_X]
  · rw [cardBoundEqZero _ hi, cardBoundEqZero _ hi, map_zero]

theorem mvPolynomialIsHomogeneous_28 {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (mvPolynomialInProof_452 ι P).IsHomogeneous e := by
  have h := hP.aeval (cardBound ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [cardBoundIdentity hι]
      exact isHomogeneous_X R j
    · rw [cardBoundEqZero _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [mvPolynomialInProof_452] using h

theorem mvPolynomialEqG_5 {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    mvPolynomialInProof_452 ι (rename ι G) = G := by
  rw [mvPolynomialInProof_452, aeval_rename]
  have : (cardBound ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => cardBoundIdentity hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : ProjVariety F)

theorem coordIffIdeal (i : Fin (V.M + 1)) : V.coordImpl i = 0 ↔ X i ∈ V.ideal := by
  rw [ProjVariety.coordImpl, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem aevalEqAlgebraMap_7 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coordImpl P = algebraMap _ V.FracFieldInProof (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.FracFieldInProof]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, ProjVariety.coordImpl, map_mul, map_mul]

theorem aevalIffIdeal (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coordImpl P = 0 ↔ P ∈ V.ideal := by
  rw [aevalEqAlgebraMap_7, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def matrixIdentity_3 : Fin (V.M + 1) → V.FracFieldInProof := fun i => V.coordImpl i / V.coordImpl (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem coordNeZero_5 (j : Fin (m + 1)) : V.coordImpl (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((coordIffIdeal V _).1 h)

theorem coordEqZero_3 {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.coordImpl i = 0 :=
  (coordIffIdeal V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem aevalIffIdeal_3 {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (matrixIdentity_3 V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : matrixIdentity_3 V ι = (V.coordImpl (ι 0))⁻¹ • V.coordImpl := funext fun i => by
    simp [matrixIdentity_3, div_eq_inv_mul]
  rw [hr, Decompose'EqInfiniteUnionTheory.aevalEqAlgebraMap_2 hP, mul_eq_zero, aevalIffIdeal]
  simp [coordNeZero_5 V hS 0]

def functionFieldInProof_9 : Fin (m + 1) → V.functionFieldInProof := fun j =>
  ⟨matrixIdentity_3 V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem functionFieldEqMatrixIdentity (j : Fin (m + 1)) : (functionFieldInProof_9 V hS j : V.FracFieldInProof) = matrixIdentity_3 V ι (ι j) := rfl

theorem intermediateFieldEqTop_45 : IntermediateField.adjoin F (Set.range (functionFieldInProof_9 V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (functionFieldInProof_9 V hS)) with hA
  have hle : V.functionFieldInProof ≤ A.map V.functionFieldInProof.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨functionFieldInProof_9 V hS a / functionFieldInProof_9 V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := coordNeZero_5 V hS 0
      have hb := coordNeZero_5 V hS b
      rw [map_div₀]
      change matrixIdentity_3 V ι (ι a) / matrixIdentity_3 V ι (ι b) = _
      simp only [matrixIdentity_3]
      field_simp
    · rw [coordEqZero_3 V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', hyyImpl⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext hyyImpl] at hy'

abbrev cardIdentity : Model F V.functionFieldInProof where
  M := m
  x := functionFieldInProof_9 V hS
  x_zero := by
    apply Subtype.ext
    rw [functionFieldEqMatrixIdentity]
    simp [matrixIdentity_3, coordNeZero_5 V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [functionFieldEqMatrixIdentity, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (coordNeZero_5 V hS b) (coordNeZero_5 V hS 0) h'
  adjoin_x := intermediateFieldEqTop_45 V hS

theorem aevalIdentity_744 (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (cardIdentity V hS).x (mvPolynomialInProof_452 ι P) : V.functionFieldInProof) : V.FracFieldInProof) =
      aeval (matrixIdentity_3 V ι) P := by
  have h := congrArg (fun f => f (mvPolynomialInProof_452 ι P))
    (MvPolynomial.comp_aeval (f := (cardIdentity V hS).x) V.functionFieldInProof.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (matrixIdentity_3 V ι ∘ ι) (mvPolynomialInProof_452 ι P) = _
  rw [aevalIdentity_383 hι, cardBoundEqX_2 hι]
  intro i hi
  simp [matrixIdentity_3, coordEqZero_3 V hS hi]

theorem aevalIffIdeal_2 (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (cardIdentity V hS).x (mvPolynomialInProof_452 ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← aevalIffIdeal_3 V hS hP, ← aevalIdentity_744 V hS hι P]
  simp

theorem aevalIffRename (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (cardIdentity V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← aevalIffIdeal_2 V hS hι hG.rename_isHomogeneous,
    mvPolynomialEqG_5 hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem isPoint_2 {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.IsPointInProof x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem valueEqZero_496 {x : Fin (V.M + 1) → L} (hx : V.IsPointInProof x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem isPointCardBound (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : BombieriLang.AdditiveToMulCondition (cardIdentity V hS) y) : V.IsPointInProof (cardBound ι y) := by
  refine isPoint_2 V (fun h => hy.1 ?_) fun P e hP qParamInProof_5 => ?_
  · funext j
    rw [← cardBoundIdentity hι y j, h]
    rfl
  · rw [← aevalIdentity_383 hι]
    exact hy.2 _ e (mvPolynomialIsHomogeneous_28 hι hP)
      ((aevalIffIdeal_2 V hS hι hP).2 qParamInProof_5)

theorem cardBoundEqX (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.IsPointInProof x) :
    cardBound ι (x ∘ ι) = x :=
  cardBoundEqX_2 hι x fun _ hi => valueEqZero_496 V hS hx hi

theorem cardIdentity_59 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.IsPointInProof x) :
    BombieriLang.AdditiveToMulCondition (cardIdentity V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG hEvalNeZero => ?_⟩
  · rw [← cardBoundEqX V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact cardBoundIdentity hι _ j
    · exact cardBoundEqZero _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((aevalIffRename V hS hι hG).1 hEvalNeZero)

end Model

end Arithmetic.Hyperbolic.Log.IsHomogeneousZeroRenameIsTheory
