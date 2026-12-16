module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

namespace HconjHKTheory

theorem boundedDegree_7 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => MvPolynomialBoundedDegreeCondition.boundedDegree h (hq.2 k)⟩

theorem powLeExp_8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithmeticInProof
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem mulLeMax {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold arithmeticInProof
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem powLeAdd_44 {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem emptyElimGt (oneLeExpExp : PolynomialMvPolynomialCondition_29) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (hsizeInProof_2 : NatDegreeBoundedDegreeCondition b W)
    (hD : NatDegreeBoundedDegreeCondition b D) (hP : NatDegreeBoundedDegreeCondition b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (evalDerivation (algebraMap S S' ∘ c) t ϑ W = 0 →
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    MvPolynomialCardCondition_14 (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := oneLeExpExp γ ι s b W D P hW hsizeInProof_2 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => MvPolynomialBoundedDegreeCondition.boundedDegree hB (MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def AlgebraMapRegularCondition (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.RegularImpl c' t ϑ → ∑ l, aeval (𝒮.coordImpl c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.coordImpl c' t ϑ l * 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) l) = 0

def IntegralAtImpl (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.RegularImpl c' t ϑ → ∀ y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
    let v := 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (cardMvPolynomial u b I l k) * v l ^ (k : ℕ) = 0

def cardCharZero : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (CardCarrier_3 γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), AlgebraMapRegularCondition 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        IntegralAtImpl 𝒮 n b I l S S' c u t ϑ

theorem iffInlInr (S : Type) [Field S] [CharZero S] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S) :
    (∀ j, cardCharZero 𝒮 ρ n j S c u) ↔ RegularAlgebraMapCondition 𝒮 ρ c n (cardInProof_32 u) (cardMvPolynomial u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm hvImpl l => h (.inr (b, I, l)) S' t ϑ hreg y hm hvImpl⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ hvImpl
      exact (h S' t ϑ hreg b).2 I y hm hvImpl l

end HconjHKTheory

open HconjHKTheory in
theorem hsizeHmono : ArithmeticVariantsCondition_52 := by
  intro hframesInProof oneLeExpExp htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, hcongrImpl, hconj⟩ := hframesInProof
  have hW : NatDegreeBoundedDegreeCondition (G g) 𝒮.W :=
    boundedDegree_7 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (powLeExp_8 hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := powLeExp_8 hG (G g)
  have hpiece : ∀ j, MvPolynomialCardCondition_14 (cardCharZero 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact emptyElimGt oneLeExpExp 𝒮.W D P 𝒮.monic hW hD hP hB (AlgebraMapRegularCondition 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact emptyElimGt oneLeExpExp 𝒮.W D P 𝒮.monic hW hD hP hB (IntegralAtImpl 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using powLeAdd_44 hs ha
  exact hcongrImpl _ _ _ _ _ (iffInlInr 𝒮 ρ n) (hmono _ _ _ _ _ (mulLeMax hG hK (G^[2] g)) (hconj _ _ _ _ _ hpiece))

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
