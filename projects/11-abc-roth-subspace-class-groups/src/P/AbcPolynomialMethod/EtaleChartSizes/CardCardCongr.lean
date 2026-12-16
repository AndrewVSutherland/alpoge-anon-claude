import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V.EffectiveForm NumberFieldAbc.FinalStage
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
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ)
        ((mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').A l') ((mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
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

end ExplicitBounds.NumberFieldAbc.ChartSizes
