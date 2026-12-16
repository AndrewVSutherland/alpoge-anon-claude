import P.AbcPolynomialMethod.EtaleChartSizes.MatrixCondition
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

namespace MatrixCondition_11

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r}
  {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev MatrixConditionCarrier (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def finrankEqLogHeight (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) {S : Type} (d : 𝓛.γ → S) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    MatrixConditionCarrier 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (evalEqUniv w) t)

open Classical in
def mvPolynomialInProof_325 (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (evalEqUniv 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def mvPolynomialInProof_50 (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : MatrixConditionCarrier 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvPolynomialInProof_325 𝒩 nm) (X ∘ .inr))

theorem matrixConditionEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCondition ι s s' r' S)
    (k : ArithmeticHyperbolicCarrier ι s s' r') :
    evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem boundedDegreeMvPolynomial_24 (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded 1 (mvPolynomialInProof_325 𝒩 nm k) := by
  unfold mvPolynomialInProof_325
  cases evalEqUniv 𝒩.name k with
  | none => exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 1]

theorem aevalEqName_2 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvPolynomialInProof_325 𝒩 nm k) =
        evalEqUniv (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [matrixConditionEq]
  unfold mvPolynomialInProof_325
  cases hk : evalEqUniv 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aevalIdentity_158 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvPolynomialInProof_50 𝒩 nm) H) =
      aeval (finrankEqLogHeight 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvPolynomialInProof_50, finrankEqLogHeight]
  · simp [mvPolynomialInProof_50, finrankEqLogHeight, aevalEqName_2 hn]
  · simp [mvPolynomialInProof_50, finrankEqLogHeight]

theorem addBound_62 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ arithmeticVariants N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ arithmeticVariants N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ} (hP : Bounded b P) (hQ : Bounded b Q)
    (hb : 2 * (b + 1) ≤ arithmeticVariants (card σ + r) g W D l')
    (h0 : aeval (finrankEqLogHeight 𝓛 𝓛.c (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 𝓛.c (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 hP (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5 hQ)
  have hS := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.aevalLeSupportCoeff hB (mvPolynomialInProof_50 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _, boundedDegreeMvPolynomial_24 k,
        JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _]
  have := hI _ (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by rw [mul_one]; omega) hS) (by
    rw [aevalIdentity_158 h.named, h.names, map_sub, h0, sub_self])
  rw [aevalIdentity_158 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def valueIdentity {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → MatrixConditionCarrier 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aevalEqDerivation_2 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (finrankEqLogHeight 𝓛 d w t) (rename (valueIdentity j) P) = mvPolynomialInProof_13 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem evalIdentity_3 (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : Bounded 2 (if a = b then 1 else 0 : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := MatrixConditionCarrier 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)) hC (addBound_62 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab, this]
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [finrankEqLogHeight, evalEqUniv] using h1

theorem tangentImpl (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded g R) (col : κ → ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, mvPolynomialInProof_13 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, mvPolynomialInProof_13 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * evalEqUniv (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (finrankEqLogHeight 𝓛 d w t)
        (∑ l, rename (valueIdentity (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, mvPolynomialInProof_13 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * evalEqUniv w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aevalEqDerivation_2]
    rfl
  have hB := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 hR (.inr l))
        (valueIdentity (s := s) (r' := r') (Ξ := Ξ) j))
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (.inr
          (.inl (.inl (j l))) : MatrixConditionCarrier 𝓛 s r' Ξ))
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (.inr (.inl (col l)) : MatrixConditionCarrier 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _) (addBound_62 g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem isUnitGtElim (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hvImpl : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (finrankEqLogHeight 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _))
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
            (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeCard M fun _ _ =>
                JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _))
    (addBound_62 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hvImpl (nm p)

end MatrixCondition_11

theorem evalIdentityTangent : MatrixCondition_11 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI hvImpl
  refine ⟨fun a b => MatrixCondition_11.evalIdentity_3 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, MatrixCondition_11.isUnitGtElim h hI hvImpl⟩
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.cInProof a).1 i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.cInProof a).2 i hi) fun _ => rfl

end ExplicitBounds.NumberFieldAbc.ChartSizes
