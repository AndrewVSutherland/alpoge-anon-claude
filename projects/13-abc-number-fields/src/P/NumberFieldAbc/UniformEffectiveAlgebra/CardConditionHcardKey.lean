import P.NumberFieldAbc.UniformEffectiveAlgebra.Coord
import P.NumberFieldAbc.UniformEffectiveAlgebra.BoundedDegreeMatrixPoly
import P.NumberFieldAbc.UniformEffectiveAlgebra.SurjectiveIffValuation
import P.NumberFieldAbc.UniformEffectiveAlgebra.MvPolynomialCardFin
import P.NumberFieldAbc.UniformEffectiveAlgebra.LeSelfPowTwoNeZero
import P.NumberFieldAbc.UniformEffectiveAlgebra.MapProdProdNeZeroIff

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionEvalCondition

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem evalIdentity_115 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) :
    derivationInProof_2 c (algHomLiftEquiv z) (coordImpl (γ := γ) (φ := φ) l) = z.x l := by
  simp [coordImpl, derivationInProof_2, algHomLiftEquiv]

theorem valuationIdentityIdentity_39 (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (valuationIdentity_2 (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [valuationIdentity_2, derivationInProof_2, algHomLiftEquiv]

theorem sizeIdentity_9 (c : γ → F) (z : IterateClass s r φ F) (hvImpl : z.v false = 1) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, derivationInProof_2, algHomLiftEquiv, hvImpl]

theorem unfoldLe_5 (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_3 (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [polyInProof_3, derivationInProof_2, algHomLiftEquiv, h]
  · simp [polyInProof_3, h, hb q (lt_of_not_ge h)]

theorem unfoldEqInProof_10 (c : γ → F) (z : IterateClass s r φ F) (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_2 (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [polyInProof_2, derivationInProof_2, algHomLiftEquiv, h]
  · simp [polyInProof_2, h, hy h i]

theorem powIdentity_21 [Fintype φ] [DecidableEq φ] (U : ArithmeticFixedDegreeCarrier_2 s r φ → F) (i : ArithmeticFixedDegreeCarrier_2 s r φ)
    (n : ℕ) :
    ∏ i', U i' ^ derivativeEqHahnSeries i n i' = U i ^ n := by
  simp [derivativeEqHahnSeries, pow_ite]

theorem matrixLeAckMembership [DecidableEq φ] (i i' : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) : derivativeEqHahnSeries i n i' ≤ n := by
  unfold derivativeEqHahnSeries; split <;> omega

theorem derivationIdentity_73 [Fintype φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : ArithmeticFixedDegreeCarrier s r φ → F) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ kindInProof g) (hδ : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) ≠ 0) :
    derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) / derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) =
      derivationInProof_2 c x a / ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ k i := by
  have hsplit : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) =
      (∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ (kindInProof g - k i)) *
        ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ k i := by
    rw [polynomialMvPolynomial_5, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [basicOpenEqPresheaf, map_mul, map_prod, mul_comm (derivationInProof_2 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem derivationIdentity_23 [Fintype φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : ArithmeticFixedDegreeCarrier s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) ≠ 0) :
    derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) / derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) = derivationInProof_2 c x a := by
  rw [derivationIdentity_73 P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem iccBound_5 (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.ShiftCondition W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem natAbsBound_2 (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.ShiftCondition W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.valuationEqOne_2 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := iccBound_5 κ W g hκ hW hsr
  unfold DepTauCardDepData.valuationEqOne_2
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end CardConditionEvalCondition

open CardConditionEvalCondition in
theorem dsimpInProof : CardConditionEvalCondition := by
  intro _ hClosedBallCons reflInProof_10 existsMemOfMeasureNeZeroOfAe s r D W T θ e t g φ _ _ P 𝓛 hsetImpl F _ c z elimSym_2 hU hjacImpl
  have hδ := existsMemOfMeasureNeZeroOfAe hClosedBallCons reflInProof_10 s r D W T θ e t g φ P 𝓛 hsetImpl F c z hU hjacImpl
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, hValueNeZero_21, hShape_4, -⟩, -, hsum⟩ := hsetImpl
  obtain ⟨hvImpl, hElimIdentity_2⟩ := elimSym_2
  obtain ⟨hloc, hend, hj⟩ := hElimIdentity_2 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((hValueNeZero_21 f).1 l).trans (by omega)
  have hexpImpl : 3 * (g * g) + 3 * g + 1 ≤ kindInProof g := by unfold kindInProof; nlinarith
  have hfr := fun k a hk => derivationIdentity_73 P 𝓛 g c (algHomLiftEquiv z) k a hk hδ
  have hFinrankIdentity_16 := fun a => derivationIdentity_23 P 𝓛 g c (algHomLiftEquiv z) a hδ
  have hDerivationIdentity_5 : ∀ a, derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_4 P 𝓛 (inrInl_6 a)) = z.u a :=
      fun a => valuationIdentityIdentity_39 c z a
  have hDerivationEqEvalIdentity : ∀ l, derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_4 P 𝓛 (inlInr_21 l)) = z.x l :=
      fun l => evalIdentity_115 c z l
  have hDerivationEqSizeIdentity : derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_4 P 𝓛 inrInl_17) = z.v true := sizeIdentity_9 c z hvImpl true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (valuationIdentity_2 (P.shape f).real)) / derivationInProof_2 c (algHomLiftEquiv z)
          (polynomialMvPolynomial_5 P 𝓛 g) = z.u (P.shape f).real
      rw [hFinrankIdentity_16, valuationIdentityIdentity_39]
    | some l =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g
          (derivativeEqHahnSeries (inrInl_6 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (polyInProof_9 P 𝓛 f l)) / derivationInProof_2 c (algHomLiftEquiv z) (polynomialMvPolynomial_5 P 𝓛 g) = z.u' f l
      have hk : ∀ i : ArithmeticFixedDegreeCarrier_2 s r φ, derivativeEqHahnSeries (inrInl_6 (φ := φ) (P.shape f).real)
          ((P.shape f).e l).toNat i ≤ kindInProof g :=
        fun i => (matrixLeAckMembership _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, powIdentity_21, hDerivationIdentity_5, polyInProof_9, map_mul, map_pow, evalIdentity_115, valuationIdentityIdentity_39,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g
        (derivativeEqHahnSeries (inlInr_21 (φ := φ) l) 1 + derivativeEqHahnSeries (inrInl_6 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (polyInProof_11 P 𝓛 f l)) / derivationInProof_2 c (algHomLiftEquiv z)
          (polynomialMvPolynomial_5 P 𝓛 g) = z.t f l
    have hk : ∀ i : ArithmeticFixedDegreeCarrier_2 s r φ, ((derivativeEqHahnSeries (inlInr_21 l) 1 + derivativeEqHahnSeries (inrInl_6 (P.shape f).real)
        (-(P.shape f).e l).toNat : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ)) i ≤ kindInProof g := fun i => by
      have h1 := matrixLeAckMembership (inlInr_21 l) i 1
      have h2 := matrixLeAckMembership (inrInl_6 (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, powIdentity_21, hDerivationIdentity_5, hDerivationEqEvalIdentity,
      polyInProof_11, map_mul, map_pow, valuationIdentityIdentity_39, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat *
        (hloc l).2
  · show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)) / derivationInProof_2 c (algHomLiftEquiv z)
        (polynomialMvPolynomial_5 P 𝓛 g) = z.y j f (none, i)
    rw [hFinrankIdentity_16, unfoldEqInProof_10 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (size (P.shape f).real)) / derivationInProof_2 c (algHomLiftEquiv z)
          (polynomialMvPolynomial_5 P 𝓛 g) = z.v (P.shape f).real
      rw [hFinrankIdentity_16, sizeIdentity_9 c z hvImpl]
    | some q =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_3 j f q)) / derivationInProof_2 c (algHomLiftEquiv z)
          (polynomialMvPolynomial_5 P 𝓛 g) = z.b j f q
      rw [hFinrankIdentity_16, unfoldLe_5 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_8 P 𝓛 e t f)) / derivationInProof_2 c (algHomLiftEquiv z)
          (polynomialMvPolynomial_5 P 𝓛 g) = z.β none f
      rw [hFinrankIdentity_16, polyInProof_8, map_pow, evalIdentity_115, hend]
    | some j' =>
      show derivationInProof_2 c (algHomLiftEquiv z) (basicOpenEqPresheaf P 𝓛 g (inrInlShape P D W j' f) (polyInProof_10 P 𝓛 D T j' f)) /
          derivationInProof_2 c (algHomLiftEquiv z) (polynomialMvPolynomial_5 P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, hSphereMembership⟩ := hj j'
      have valuationWithZero_4 := natAbsBound_2 (P.shape f) D W g (hValueNeZero_21 f) (by omega) (by omega) (by omega)
      have hG := (hShape_4 j').1
      have hk : ∀ i, inrInlShape P D W j' f i ≤ kindInProof g := fun i => by
        have h1 := matrixLeAckMembership (inrInl_6 (φ := φ) (P.shape f).real) i ((P.shape f).valuationEqOne_2 D W)
        have h2 : (if (P.shape f).real then derivativeEqHahnSeries inrInl_17 (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact matrixLeAckMembership _ _ _
          · exact Nat.zero_le _
        simp only [inrInlShape, Pi.add_apply]
        omega
      have hprodImpl : ∏ i, derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_4 P 𝓛 i) ^ inrInlShape P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).valuationEqOne_2 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold inrInlShape
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, powIdentity_21, hDerivationIdentity_5, hvImpl,
              one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, powIdentity_21,
              hDerivationIdentity_5,
            hDerivationEqSizeIdentity]
      have hnum : derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_10 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [polyInProof_10, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [evalIdentity_115, unfoldLe_5 c z j' f hb']
      rw [hfr _ _ hk, hprodImpl, hnum, ← hSphereMembership, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionEvalCondition_3
variable {s r : ℕ} {φ γ F : Type}

theorem unfoldLe_5 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_3 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold polyInProof_3
  split_ifs <;> simp [derivationInProof_2, algHomLiftEquiv]

theorem valuationIdentityIdentity_39 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (valuationIdentity_2 a) = z.u a := by
  simp [valuationIdentity_2, derivationInProof_2, algHomLiftEquiv]

theorem sizeIdentity_9 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (hvImpl : z.v false = 1) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (size a) = z.v a := by
  cases a <;> simp [size, derivationInProof_2, algHomLiftEquiv, hvImpl]

theorem unfoldEqInProof_10 [CommRing F] (c : γ → F) (P : ShapeKindData s r φ) (z : IterateClass s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_2 P j f i) = z.y j f (none, i) := by
  unfold polyInProof_2
  split_ifs with hk
  · simp [derivationInProof_2, algHomLiftEquiv]
  · simp [h hk]

variable [DecidableEq φ]

theorem powIdentity_21 [Fintype φ] {R : Type} [CommMonoid R] (E : ArithmeticFixedDegreeCarrier_2 s r φ → R)
    (a : ArithmeticFixedDegreeCarrier_2 s r φ) : ∏ i, E i ^ derivativeEqHahnSeries a 1 i = E a := by
  simp [derivativeEqHahnSeries, pow_ite]

theorem prodEqShape [Fintype φ] {R : Type} [CommMonoid R] (P : ShapeKindData s r φ)
    (E : ArithmeticFixedDegreeCarrier_2 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ inrInlShape_2 P j f i = E (inrInl_6 (P.shape f).real) * ∏ k, E (inrInl_16 j f k) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [powIdentity_21, Finset.prod_comm]
  simp only [powIdentity_21]

theorem addBound_136 [Fintype φ] (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ) (i : ArithmeticFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : ArithmeticFixedDegreeCarrier_2 s r φ, derivativeEqHahnSeries a 1 b ≤ 1 := fun a b => by
    unfold derivativeEqHahnSeries; split_ifs <;> omega
  calc inrInlShape_2 P j f i
      = derivativeEqHahnSeries (inrInl_6 (P.shape f).real) 1 i + ∑ k, derivativeEqHahnSeries (inrInl_16 j f k) 1 i := by
        simp [inrInlShape_2, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end CardConditionEvalCondition_3

open CardConditionEvalCondition_3 in
theorem shapeInProof : CardConditionEvalCondition_3 := by
  intro hF hLinearIndependentGt hJImpl hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z elimSym_2 hU hjacImpl ev δ j f l i
  have hδ : δ ≠ 0 := hD hLinearIndependentGt hJImpl s r D W T θ e t g φ P 𝓛 hS F c z hU hjacImpl
  obtain ⟨hvImpl, hElimIdentity_2⟩ := elimSym_2
  obtain ⟨-, -, hj⟩ := hElimIdentity_2 f
  obtain ⟨hradImpl, htriImpl, hfr, -⟩ := hj j
  obtain ⟨-, hUuImpl, hPullEqCover⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let matrixInProof_20 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let matrixInProof_19 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (hLinearIndependentGt s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => by
    simp [polyInProof, derivationInProof_2, algHomLiftEquiv]).1 j
  have hM : (matrixPoly P 𝓛 j f).map ev = matrixInProof_19 * matrixInProof_20 := by
    ext l k
    simp only [Matrix.map_apply, matrixPoly, map_mul, map_pow, valuationIdentityIdentity_39, sizeIdentity_9 c z hvImpl,
      hframe, Matrix.mul_apply, Matrix.of_apply, matrixInProof_19, matrixInProof_20, ev]
    exact hfr l k
  have hB : (matrixPoly_2 𝓛 j f).map ev = matrixInProof_20 := by
    ext i k
    simp only [Matrix.map_apply, matrixPoly_2, Matrix.of_apply, ev, unfoldLe_5, matrixInProof_20]
    split_ifs with hik
    · rfl
    · exact (htriImpl (i, k) (lt_of_not_ge hik)).symm
  have hdetImpl : matrixInProof_20.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => htriImpl (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixPoly_2 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map ev = matrixInProof_20.det • matrixInProof_19 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (polyInProof_13 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [polyInProof_13, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      unfoldEqInProof_10 c P z j f i (hradImpl · i), unfoldLe_5, le_refl, ite_true]
    simp only [Matrix.smul_apply, matrixInProof_19, Matrix.of_apply, hdetImpl, smul_eq_mul]
    ring
  have hN : ∀ k, inrInlShape_2 P j f k ≤ kindInProof g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := addBound_136 P j f k
    unfold kindInProof
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (polyInProof_4 P 𝓛 k) ^ kindInProof g = 1 := by
    have hPolyIdentity : δ = ∏ k, ev (polyInProof_4 P 𝓛 k) ^ kindInProof g := by
      simp only [δ, ev, polynomialMvPolynomial_5, map_prod, map_pow]
    rw [← hPolyIdentity]
    exact inv_mul_cancel₀ hδ
  have hValuationIdentity := hF F _ (fun k => ev (polyInProof_4 P 𝓛 k)) (kindInProof g) (inrInlShape_2 P j f) δ⁻¹
    (ev (polyInProof_13 P 𝓛 j f l i)) hN hinv
  rw [prodEqShape, hnum] at hValuationIdentity
  have hdiag : ∀ k, ev (polyInProof_4 P 𝓛 (inrInl_16 j f k)) = z.b j f (k, k) := fun k => by
    simp [polyInProof_4, inrInl_16, ev, unfoldLe_5]
  have hunif : ev (polyInProof_4 P 𝓛 (inrInl_6 (P.shape f).real)) = u := by
    simp [polyInProof_4, inrInl_6, ev, valuationIdentityIdentity_39, u, κ]
  simp only [hdiag, hunif] at hValuationIdentity
  have hNeInProof : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (hUuImpl _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (hPullEqCover j).2 f k)
  show ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) / δ = _
  have logHeightLeFinrank : ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) =
      ev (polyInProof_13 P 𝓛 j f l i) * ∏ k, ev
          (polyInProof_4 P 𝓛 k) ^ (kindInProof g - inrInlShape_2 P j f k) := by
    simp [basicOpenEqPresheaf, ev]
  rw [div_eq_inv_mul, logHeightLeFinrank, hnum]
  apply mul_right_cancel₀ hNeInProof
  linear_combination hValuationIdentity

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem cardConditionHcardKey : CardConditionLenConditionCondition_2 :=
  cardCondition_15 cardIdentityLeAddRight boundedDegreeMulLeMulRight hsizeBoundedDegree powLePowRightPowBound
      shapeNatAbs boundedDegreeMatrixPoly boundedDegreeCoord hcardKey arithmeticFixedDegree_14 prodIdentityMulOne
          ringHomMapDet matrixDependentRingHom elimMapSum leSelfPowTwoNeZero dsimpHk
              mulCommMapProd keyDerivation oneLePowFree evalIdentityDerivationCoord inrInl_19
                  mapProdProdNeZeroIff dsimpInProof shapeInProof

end Arithmetic.FixedDegree
