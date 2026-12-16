import P.NumberFieldAbc.RelativeForm.Regular

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One

def MvPolynomialBoundedDegreeCondition_3 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded g h → aeval y h = 0 → aeval w h = 0

abbrev ArithmeticHyperbolicCarrier (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def evalEqUniv {ι S : Type} {s s' r' : ℕ} (z : PrimeSubfieldCondition ι s s' r' S) : ArithmeticHyperbolicCarrier ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvPolynomialInProof_83 (ι : Type) (s s' r' : ℕ) : PrimeSubfieldCondition ι s s' r' (MvPolynomial (ArithmeticHyperbolicCarrier ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def arithmeticVariants_3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def arithmeticAbelianHeights_6 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def arithmeticVariants_2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def arithmeticVariants (N g W D l' : ℕ) : ℕ := 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4)

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

def MvPolynomialQuotOfSizeCondition : Prop := MvPolynomialBoundedDegreeCondition →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → Bounded g P →
      Bounded g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def NumDenCondition : Prop := MvPolynomialBoundedDegreeCondition →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded e (num f) ∧ Bounded e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  MvPolynomialBoundedDegreeCondition_3 (2 * (g + 1) * (card Ψ * e + 1)) y w → MvPolynomialBoundedDegreeCondition_3 g (Sum.elim y q) (Sum.elim w q')

def MatrixMvPolynomialCondition_2 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded g (M i j)) →
  (∀ i, Bounded g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)

def EtaleCoordinatesEvalIdentity : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : EtaleCoordinates σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.mvPolynomialInProof_31 (z.map f) i = f (κ.mvPolynomialInProof_31 z i)) ∧ κ.algebraMapIdentity (z.map f) = f (κ.algebraMapIdentity z) ∧
    (∀ i, κ.evalIdentity_2 (z.map f) i = Prod.map f (Prod.map f id) (κ.evalIdentity_2 z i)) ∧
    κ.mvPolynomialInProof_4 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.mvPolynomialInProof_4 z D W l')

def EtaleCoordinatesCardCondition_2 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : EtaleCoordinates σ s s' r), s' ≤ card σ → κ.ShiftCondition W →
  let z := mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r'
  let b := arithmeticAbelianHeights_6 (card σ + r) W D l'
  (∀ i, Bounded b (κ.mvPolynomialInProof_31 z i)) ∧ Bounded b (κ.algebraMapIdentity z) ∧
    (∀ i, Bounded b (κ.evalIdentity_2 z i).1 ∧ Bounded b (κ.evalIdentity_2 z i).2.1) ∧
    Bounded b (κ.mvPolynomialInProof_4 z D W l').1 ∧ Bounded b (κ.mvPolynomialInProof_4 z D W l').2.1

def EtaleCoordinatesShiftCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W}.Finite ∧
    Set.ncard {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W} ≤ arithmeticVariants_3 (card σ + r) s' W

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

def arithmeticVariants_5 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1)

def arithmeticVariants_4 (N g W D l' : ℕ) : ℕ :=
  100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)

def mvPolynomialInProof_104 {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

namespace Arithmetic.Variants.Toolkit.ChartSizes
open Arithmetic.V.GrowthSteps Arithmetic.One

def arithmeticVariants_6 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def ArithmeticVariantsCondition_3 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithmeticVariants_5 N s' W ≤ arithmeticVariants_6 a g ∧ arithmeticVariants_4 N g W D l' ≤ arithmeticVariants_6 a g ∧
    2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithmeticVariants_6 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        arithmeticVariants_6 a g ∧
    arithmeticVariants_6 a g ≤ arithmeticInProof a g

end Arithmetic.Variants.Toolkit.ChartSizes

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)

namespace EtaleCoordinatesCardCondition_2

section Laws
variable {ι : Type} (hB : MvPolynomialBoundedDegreeCondition)
include hB

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem boundedDegreeMvPolynomial (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_19 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPolynomial_19 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) : Bounded g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem boundedDegreeLead_2 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact boundedDegree hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : MvPolynomialBoundedDegreeCondition)
include hB

theorem boundedDegreeForms (κ : EtaleCoordinates σ s s' r) (hL : κ.ShiftCondition W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded (W + 2) (κ.formsImpl (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded 1 (Fin.append ((mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact boundedDegreeMvPolynomial hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact boundedDegreeMvPolynomial_2 hB 1
      · exact boundedDegreeMvPolynomial_3 hB 1
  have he : ∀ l, Bounded W ((κ.e l : ℤ) : MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    boundedDegreeMvPolynomial_19 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [EtaleCoordinates.formsImpl]
  split_ifs
  · rw [sub_eq_add_neg]
    exact boundedDegree_6 hB (boundedDegree_3 hB (he _) (hcol _))
        (boundedDegree_5 hB (boundedDegree_3 hB (he _) (hcol _)))
  · exact boundedDegree hB (hcol l) (by omega)

theorem boundedDegreeMvPolynomial_32 (κ : EtaleCoordinates σ s s' r) (hL : κ.ShiftCondition W) :
    (∀ i, Bounded ((s + r) * (W + 2 + (s + r))) (κ.mvPolynomialInProof_31 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded ((s + r) * (W + 2 + (s + r)))
        (adjugateEqPerm (κ.formsImpl (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i,
    fun i _ => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem boundedDegree_48 (κ : EtaleCoordinates σ s s' r) :
    Bounded (s' * (1 + s')) (κ.algebraMapIdentity (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        boundedDegreeMvPolynomial hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem boundedDegreeGtSnoc (κ : EtaleCoordinates σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) ((mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').A l')
        ((mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine boundedDegreeLead_2 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact boundedDegreeMvPolynomial hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact boundedDegreeMvPolynomial hB _

theorem sqrtBound [Fintype σ] (κ : EtaleCoordinates σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.ShiftCondition W) :
    let z := mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r'
    let b := arithmeticAbelianHeights_6 (s + r) W D l'
    (∀ i, Bounded b (κ.mvPolynomialInProof_31 z i)) ∧ Bounded b (κ.algebraMapIdentity z) ∧
      (∀ i, Bounded b (κ.evalIdentity_2 z i).1 ∧ Bounded b (κ.evalIdentity_2 z i).2.1) ∧
      Bounded b (κ.mvPolynomialInProof_4 z D W l').1 ∧ Bounded b (κ.mvPolynomialInProof_4 z D W l').2.1 := by
  intro z b
  set N := s + r with hXIdentity_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hAddEqBy_10 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hRealEqTrue : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hSphereMembership : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hSphereMembership
  obtain ⟨sumApply, hminImpl⟩ := boundedDegreeMvPolynomial_32 (r' := r') hB κ hL
  have honeImpl : Bounded b (1 : MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := boundedDegreeMvPolynomial_2 hB b
  have hx : ∀ l, Bounded b (z.x l) := fun l => boundedDegree hB (boundedDegreeMvPolynomial hB _) h1
  refine ⟨fun i => boundedDegree hB (sumApply i) hP, boundedDegree hB (boundedDegree_48 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨honeImpl, honeImpl⟩
    · exact ⟨hx l, honeImpl⟩
    · exact ⟨honeImpl, hx l⟩
    · exact ⟨boundedDegreeMvPolynomial_3 hB b, honeImpl⟩
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoordinates.evalIdentity_2]
      split_ifs
      · exact boundedDegree hB (hminImpl _ _) hP
      · exact boundedDegreeMvPolynomial_3 hB b
    · refine ⟨boundedDegree hB (boundedDegree_3 hB (g := W) ?_ (boundedDegreeGtSnoc hB κ a l)) hAddEqBy_10,
        boundedDegree hB (boundedDegree_48 hB κ) hbase⟩
      split_ifs
      · exact boundedDegreeMvPolynomial_19 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact boundedDegreeMvPolynomial_2 hB W
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoordinates.evalIdentity_2]
      split_ifs
      · exact boundedDegreeMvPolynomial_3 hB b
      · exact boundedDegree hB (hminImpl _ _) hP
    · exact ⟨honeImpl, honeImpl⟩
    · refine ⟨boundedDegree hB (sumApply _) hP,
          boundedDegree hB (boundedDegree_3 hB (g := N) ?_ (sumApply _)) hRealEqTrue⟩
      split_ifs
      · have h := boundedDegreeMvPolynomial_19 hB (ι := ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact boundedDegreeMvPolynomial_2 hB N
  · have hprodImpl := ((hB (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => boundedDegreeMvPolynomial hB _).2
    rw [Finset.card_univ, hN] at hprodImpl
    exact boundedDegree hB (boundedDegree_3 hB (boundedDegree_4 hB hprodImpl D)
        (boundedDegree_4 hB (sumApply _) l')) hSphereMembership
  · exact boundedDegree hB (boundedDegree_4 hB (sumApply _) l') hden

end EtaleCoordinatesCardCondition_2

theorem cardCardCongr : EtaleCoordinatesCardCondition_2 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact EtaleCoordinatesCardCondition_2.sqrtBound hB κ D l' (by omega) hN hL

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Matrix
open Fintype (card)

namespace MatrixMvPolynomialCondition_2

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aevalEqMatrix (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem boundedDegreeUpdateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded g (M i k)) (hb : ∀ i, Bounded g (b i)) (i k : ι) :
    Bounded g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem boundedDegreeCard (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded g (M i k)) :
    Bounded ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem matrixNeZero_4 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hvImpl, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hvImpl (hA v hAv)

theorem detEqUpdateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end MatrixMvPolynomialCondition_2

open MatrixMvPolynomialCondition_2 in
theorem matrixIdentity_53 : MatrixMvPolynomialCondition_2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, boundedDegreeCard hL _ (boundedDegreeUpdateCol M b j hM hb),
      boundedDegreeCard hL M hM, ?_, ?_⟩
  · rw [aevalEqMatrix]
    exact matrixNeZero_4 A hA
  · rw [aevalEqMatrix, aevalEqMatrix, Matrix.map_updateCol]
    exact detEqUpdateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j

end Arithmetic.Variants.Toolkit.ChartSizes

end

end
