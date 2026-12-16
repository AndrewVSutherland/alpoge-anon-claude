import P.NumberFieldAbc.UniformEffectiveAlgebra.Coord
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory

namespace CardConditionDerivationCondition_3

variable {s r : ℕ} {φ : Type}

theorem powIdentity_21 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : ArithmeticFixedDegreeCarrier_2 s r φ → R) (i₀ : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) :
    ∏ i, F i ^ SumAssocPolyTheory.derivativeEqHahnSeries i₀ n i = F i₀ ^ n := by
  simp [SumAssocPolyTheory.derivativeEqHahnSeries, pow_ite]

theorem natAbsBound_2 {ι : Type} [Fintype ι] (κ : DepTauCardDepData ι) (D W : ℕ) :
    κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold DepTauCardDepData.valuationEqOne_2
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem iccBound_5 {κ : DepTauCardDepData (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.ShiftCondition W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem shapeIccBoundLe [Fintype φ] [DecidableEq φ] {P : ShapeKindData s r φ} {D W T θ g : ℕ}
    (hP : P.NumberFieldLogHeightCondition W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : ArithmeticFixedDegreeCarrier_2 s r φ) : inrInlShape P D W j f i ≤ kindInProof g := by
  obtain ⟨-, -, -, hValueNeZero_21, hG, -⟩ := hP
  have h1 := natAbsBound_2 (P.shape f) D W
  have h2 := iccBound_5 (hValueNeZero_21 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : ArithmeticFixedDegreeCarrier_2 s r φ) n, SumAssocPolyTheory.derivativeEqHahnSeries i₀ n i ≤ n := fun i₀ n => by
    unfold SumAssocPolyTheory.derivativeEqHahnSeries
    split_ifs <;> omega
  have hk : inrInlShape P D W j f i ≤ (P.shape f).valuationEqOne_2 D W + P.G j := by
    have h5 := hs (inrInl_6 (P.shape f).real) ((P.shape f).valuationEqOne_2 D W)
    have h6Impl := hs inrInl_17 (P.G j)
    simp only [inrInlShape, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold kindInProof
  nlinarith

theorem prodEqValuationIdentity [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ inrInlShape P D W j f i =
      derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^ (P.shape f).valuationEqOne_2 D W *
        derivationInProof_2 c x (size (P.shape f).real) ^ P.G j := by
  simp only [inrInlShape, Pi.add_apply, pow_add, Finset.prod_mul_distrib, powIdentity_21]
  cases (P.shape f).real
  · simp [polyInProof_4, inrInl_6, size]
  · simp only [↓reduceIte, powIdentity_21]
    simp [polyInProof_4, inrInl_6, inrInl_17, size]

end CardConditionDerivationCondition_3

open CardConditionDerivationCondition_3 in
theorem mulCommMapProd : CardConditionDerivationCondition_3 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 hsetImpl R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := hsetImpl
  have hden : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [mul_comm, ← hE]
    simp [polynomialMvPolynomial_5, map_prod, map_pow]
  have key := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g)
    (inrInlShape P D W j f) E (derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f))
    (fun i => shapeIccBoundLe hP (by omega) j f i) hden
  rw [prodEqValuationIdentity] at key
  calc z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j
      = E * (derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f) * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^
          (kindInProof g - inrInlShape P D W j f i)) * (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^
          (P.shape f).valuationEqOne_2 D W * derivationInProof_2 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, derivationCoord, polyInProof_12, basicOpenEqPresheaf, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f) := key
    _ = _ := by simp [z, derivationCoord, polyInProof_10, map_prod, map_pow]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionBoundedDegreeCondition_3

variable {s r : ℕ} {φ : Type} (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)

private theorem boundedDegree {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded a p) : Bounded b p :=
  (boundedDegree_2 σ σ a b p 0).1 h hp

private theorem boundedDegreeMvPolynomial {σ : Type} (v : σ) : Bounded 1 (X v : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 v

private theorem boundedDegreeMvPolynomial_2 {σ : Type} : Bounded 1 (1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem boundedDegreeMvPolynomial_3 {σ : Type} : Bounded 1 (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.1

private theorem boundedDegreeFieldIdentity (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded 1 (P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j l k) := by
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact boundedDegreeMvPolynomial _
  · exact boundedDegreeMvPolynomial_2
  · exact boundedDegreeMvPolynomial_3

private theorem boundedDegreePoly (j : ℕ) :
    Bounded ((s + r) * (1 + (s + r))) (polyInProof_7 (γ := 𝓛.γ) P j) := by
  have h := (boundedDegree_2 (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => boundedDegreeFieldIdentity P 𝓛 j _ _)
  simpa [polyInProof_7, Fintype.card_fin] using h

private theorem boundedDegree_73 {g : ℕ} (sumAssocInProof : 𝓛.CardNatAbsCondition g) :
    Bounded (r * (2 * g + r)) (matrixMvPolynomial_7 (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (boundedDegree_2 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (sumAssocInProof.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have hdetImpl := (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at hdetImpl
  exact (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 hdetImpl _

private theorem boundedDegreePoly_4 [Fintype φ] {D W T θ e t g : ℕ}
    (hsetImpl : CardCondition_19 D W T θ e t g P 𝓛)
    (i : ArithmeticFixedDegreeCarrier_2 s r φ) : Bounded ((g + 2) ^ 4) (polyInProof_4 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := hsetImpl.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · refine boundedDegree ?_ (boundedDegreePoly P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded _ (polyInProof_3 j f (k, k))
    simp only [polyInProof_3, le_refl, ↓reduceIte]
    exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · refine boundedDegree ?_ (boundedDegree_73 𝓛 hsetImpl.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R)

private theorem derivationIdentity_58 (g : ℕ) :
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) = ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g := by
  simp [polynomialMvPolynomial_5, map_prod, map_pow]

private theorem derivationIdentity_16 (g : ℕ) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) =
      derivationInProof_2 c x a * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ (kindInProof g - k i) := by
  simp [basicOpenEqPresheaf, map_mul, map_prod, map_pow]

private theorem totalDegreeEqDerivation (hFE : ArithmeticFixedDegreeCondition_3) {g : ℕ}
    (hValuationIdentity : ∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      derivationInProof_2 c x a = E * derivationInProof_2 c x A := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [← derivationIdentity_58, mul_comm]; exact hE
  have h := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨basicOpenEqPresheaf P 𝓛 g 0 a, (hValuationIdentity 0 a ha).1, ?_⟩
  rw [derivationIdentity_16]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem derivationEqMvPolynomial_3 [DecidableEq φ] (hFE : ArithmeticFixedDegreeCondition_3) {g : ℕ}
    (hValuationIdentity : ∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (i : ArithmeticFixedDegreeCarrier_2 s r φ) :
    ∃ a', derivationInProof_2 c x (polyInProof_4 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * derivationInProof_2 c x A := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [← derivationIdentity_58, mul_comm]; exact hE
  have hk : ∀ i', derivativeEqHahnSeries i 1 i' ≤ kindInProof g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold derivativeEqHahnSeries kindInProof
    split_ifs <;> omega
  have h := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g)
    (derivativeEqHahnSeries i 1) E 1 hk hEImpl
  have hprodImpl : ∏ i', derivationInProof_2 c x (polyInProof_4 P 𝓛 i') ^ derivativeEqHahnSeries i 1 i' =
      derivationInProof_2 c x (polyInProof_4 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [derivativeEqHahnSeries]
    · intro b _ hb; simp [derivativeEqHahnSeries, hb]
    · simp
  rw [hprodImpl] at h
  refine ⟨E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries i 1) 1), ?_,
    basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries i 1) 1, (hValuationIdentity _ 1
        (boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPolynomial_2)).1, rfl⟩
  rw [derivationIdentity_16, map_one]
  linear_combination h

end CardConditionBoundedDegreeCondition_3

open CardConditionBoundedDegreeCondition_3 in
theorem keyDerivation : CardConditionBoundedDegreeCondition_3 := by
  intro hFE hLinearIndependentGt hJImpl s r D W T θ e t g φ _ _ P 𝓛 hsetImpl hValuationIdentity R _ c x E hE q q' z
  have key : ∀ i, q' (derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) := fun i =>
    ⟨totalDegreeEqDerivation P 𝓛 c x hFE hValuationIdentity E hE _ (boundedDegreePoly_4 P 𝓛 hsetImpl i),
      derivationEqMvPolynomial_3 P 𝓛 c x hFE hValuationIdentity E hE i⟩
  have honeImpl : q' 1 := by
    have h1 : Bounded ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPolynomial_2
    obtain ⟨A, hA, hA'⟩ := totalDegreeEqDerivation P 𝓛 c x hFE hValuationIdentity E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (derivationInProof_2 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact honeImpl
    · exact key (.inr (.inr (.inl ())))
  · rw [← (hLinearIndependentGt s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => derivationInProof_2 c x (coordImpl l)) _)
    rw [hJImpl s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

private lemma boundedDegreeMvPolynomial_25 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma boundedDegreeMvPolynomial_40 {σ : Type} (n : ℕ) : Bounded n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma boundedDegreeSize {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact boundedDegreeMvPolynomial_40 n
  · exact boundedDegreeMvPolynomial_25 hn _

private lemma derivationIdentity_55 (hF : ArithmeticFixedDegreeCondition_3) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : derivationInProof_2 c x a = E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [mul_comm]
    simpa [polynomialMvPolynomial_5, map_prod, map_pow] using hE
  have h := hF R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem oneLePowFree : CardConditionBoundedDegreeCondition_6 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr hNormLeX R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded ((g + 2) ^ 4) a → q (derivationInProof_2 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, derivationIdentity_55 hF P 𝓛 g c x E hE a⟩
  have existsNeZeroInjective : ∀ j f i, q (E * derivationInProof_2 c x (mvPolynomialBase P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (hNormLeX j f i).1, rfl⟩
  have mvPolynomialEqEval : ∀ j f i a, mvPolynomialBase P 𝓛 g j f i = basicOpenEqPresheaf P 𝓛 g 0 a → q (derivationInProof_2 c x a) :=
    fun j f i a h => ⟨_, (hNormLeX j f i).1, by rw [h]; exact derivationIdentity_55 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (boundedDegreeMvPolynomial_25 hpos _), fun k => free _ (boundedDegreeMvPolynomial_25 hpos _)⟩,
    fun a => ⟨free _ (boundedDegreeMvPolynomial_25 hpos _), free _ (boundedDegreeSize hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact mvPolynomialEqEval 0 f (.inl (.inl (.inl none))) _ rfl
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective _ f _
  · exact mvPolynomialEqEval 0 f (.inr none) _ rfl
  · exact mvPolynomialEqEval (j.getD 0) f (.inr (some q')) _ rfl

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionDerivationCondition_4

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem derivationIdentity_23 (hF : ArithmeticFixedDegreeCondition_3) (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R)
    (hden : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) = derivationInProof_2 c x a := by
  have hE : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [polynomialMvPolynomial_5, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [basicOpenEqPresheaf, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end CardConditionDerivationCondition_4

open CardConditionDerivationCondition_4 in
theorem evalIdentityDerivationCoord : CardConditionDerivationCondition_4 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, ShapeKindData.evalIdentity_2, derivationCoord, mvPolynomialBase, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (derivationIdentity_23 hF P 𝓛 c x E hden _).symm

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open SumAssocPolyTheory

theorem inrInl_19 : IterateClassCondition := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionEvalCondition_2

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem derivationCoord_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) :
    derivationInProof_2 c (algHomLiftEquiv z) (coordImpl (γ := γ) (φ := φ) l) = z.x l := by
  simp [derivationInProof_2, coordImpl, algHomLiftEquiv]

theorem derivationPoly_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [derivationInProof_2, polyInProof, algHomLiftEquiv]

theorem derivationValuationIdentity_2 (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (valuationIdentity_2 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [derivationInProof_2, valuationIdentity_2, algHomLiftEquiv]

theorem derivationSize (c : γ → F) (z : IterateClass s r φ F) :
    derivationInProof_2 c (algHomLiftEquiv z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [derivationInProof_2, size, algHomLiftEquiv]

theorem derivationPoly (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_3 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [derivationInProof_2, polyInProof_3, algHomLiftEquiv]

end CardConditionEvalCondition_2

open CardConditionEvalCondition_2 in
theorem mapProdProdNeZeroIff : CardConditionEvalCondition_2 := by
  intro hF hJImpl s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU hjacImpl
  rw [polynomialMvPolynomial_5, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show polyInProof_4 P 𝓛 (.inl l) = coordImpl l from rfl, derivationCoord_2]
    exact hU.1 l
  · rw [show polyInProof_4 P 𝓛 (.inr (.inl a)) = valuationIdentity_2 a from rfl, derivationValuationIdentity_2]
    exact (hU.2.1 a).1
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, derivationSize]
    exact (hU.2.1 true).2
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inl j)))) = polyInProof_7 P j from rfl,
      (hF s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => (derivationPoly_2 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      polyInProof_3 j f (i, i) from rfl, derivationPoly]
    exact (hU.2.2 j).2 f i
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = matrixMvPolynomial_7 𝓛 from rfl,
      ← hJImpl s r φ F 𝓛 c (algHomLiftEquiv z)]
    simpa only [derivationCoord_2] using hjacImpl

end Arithmetic.FixedDegree

end
