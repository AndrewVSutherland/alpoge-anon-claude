import P.AbcPolynomialMethod.EtaleChartSizes.MatrixCondition
import P.AbcPolynomialMethod.EtaleChartSizes.CardCardCongr

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.FinalStage
open Fintype (card)

namespace MatrixCondition_12

private theorem boundedDegree (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (i : τ) :
    Bounded 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_2 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) :
    Bounded g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) :
    Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem matrixConditionEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCondition ι s s' r' S)
    (k : ArithmeticHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem aevalInProof_14 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : PrimeSubfieldCondition ι s s' r' S) :
    (mvPolynomialInProof_83 ι s s' r').map (aeval (R := ℤ) (evalEqUniv z)).toRingHom = z := by
  cases z
  simp [PrimeSubfieldCondition.map, mvPolynomialInProof_83, evalEqUniv]

private theorem aevalIdentity_143 (hN : EtaleCoordinatesEvalIdentity) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : EtaleCoordinates σ s s' r) {R : Type} [CommRing R] (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.mvPolynomialInProof_31 z i = aeval (evalEqUniv z) (κ.mvPolynomialInProof_31 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.algebraMapIdentity z = aeval (evalEqUniv z) (κ.algebraMapIdentity (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.evalIdentity_2 z i = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.evalIdentity_2 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.mvPolynomialInProof_4 z D W l' = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.mvPolynomialInProof_4 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (evalEqUniv z)).toRingHom
      (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')
  rw [aevalInProof_14] at h
  exact h

open scoped Classical in
def mvPolynomialInProof_338 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : PrimeSubfieldCondition ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ArithmeticHyperbolicCarrier ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, evalEqUniv name k = some (nm p) then X (.inr h.choose) else 0

private theorem boundedDegreeMvPolynomial_29 (hB : MvPolynomialBoundedDegreeCondition) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : PrimeSubfieldCondition ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ArithmeticHyperbolicCarrier ι s s' r') :
    Bounded 1 (mvPolynomialInProof_338 (γ := γ) name nm k) := by
  unfold mvPolynomialInProof_338
  split_ifs
  exacts [boundedDegreeMvPolynomial hB _, boundedDegreeMvPolynomial_3 hB 1]

private theorem aevalEqName {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : PrimeSubfieldCondition ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hRangeMembership_2 : ∀ k φ, evalEqUniv name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ArithmeticHyperbolicCarrier ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvPolynomialInProof_338 name nm k) = evalEqUniv (name.map fun o => o.elim 0 u) k := by
  rw [matrixConditionEq]
  unfold mvPolynomialInProof_338
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : evalEqUniv name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hRangeMembership_2 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {submoduleInProof_25 γ Ξ S : Type} [CommRing S]

private theorem aevalIdentity_15 {R : Type} [CommRing R] (θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : submoduleInProof_25 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial submoduleInProof_25 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : MvPolynomialBoundedDegreeCondition) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 G y w)
    {eyImpl : submoduleInProof_25 → ℚ}
    {vAddRingChar : submoduleInProof_25 → S} (hy : ∀ k, aeval y (θ k) = eyImpl k) (hw : ∀ k, aeval w (θ k) = vAddRingChar k)
    {P Q : MvPolynomial submoduleInProof_25 ℤ}
    (hP : Bounded b P) (hQ : Bounded b Q) (o : Option Ξ)
    (h : aeval eyImpl Q * o.elim 1 (y ∘ .inr) = aeval eyImpl P) :
    aeval vAddRingChar Q * o.elim 1 (w ∘ .inr) = aeval vAddRingChar P := by
  have hP' := (hB submoduleInProof_25 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB submoduleInProof_25 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [boundedDegreeMvPolynomial_2 hB 1, boundedDegreeMvPolynomial hB _]
  have hE : Bounded G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (boundedDegree hB (Nat.le_succ _) hn)
    exact boundedDegree hB (by omega) hs
  have logHeightLeFinrank : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : submoduleInProof_25 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aevalIdentity_15 θ u e he, aevalIdentity_15 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := cardInProof_136 _ hE (by rw [logHeightLeFinrank y eyImpl hy, h, sub_self])
  rwa [logHeightLeFinrank w vAddRingChar hw, sub_eq_zero] at h0

private theorem aevalInProof_11 (hB : MvPolynomialBoundedDegreeCondition) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 G y w) {eyImpl : submoduleInProof_25 → ℚ} {vAddRingChar : submoduleInProof_25 → S} (hy : ∀ k, aeval y (θ k) = eyImpl k)
    (hw : ∀ k, aeval w (θ k) = vAddRingChar k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hvImpl : ∀ p, w (.inr p) = v (nm p)) (optionEquivLeftInProof_2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial submoduleInProof_25 ℤ × MvPolynomial submoduleInProof_25 ℤ × ℤ × ℤ) (h₁ : Bounded b Y.1) (h₂ : Bounded b Y.2.1)
    (h : IdealSpanCondition q optionEquivLeftInProof_2 μ (Prod.map (aeval eyImpl) (Prod.map (aeval eyImpl) id) Y)) :
    IdealSpanCondition v optionEquivLeftInProof_2 μ (Prod.map (aeval vAddRingChar) (Prod.map (aeval vAddRingChar) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eyImpl Y.1 = 0 := h
    have := transfer hB hG hθ cardInProof_136 hy hw h₁ (boundedDegreeMvPolynomial_3 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval vAddRingChar Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ cardInProof_136 hy hw h₁ h₂ (some p)
      (by show aeval eyImpl Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval vAddRingChar Y.2.1 * w (.inr p) = aeval vAddRingChar Y.1 at this
    rwa [hvImpl, hp] at this

end MatrixCondition_12

open MatrixCondition_12 in
theorem hunitCard : MatrixCondition_12 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v elimSym_2 cardInProof_136 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := elimSym_2.chartShiftCondition f
  obtain ⟨sumApply, hbase, hNormLeX, hSphereMembership⟩ := cardCardCongr hB σ s 𝓛.s r r' D W l' (𝒩.chartImpl f) hs hl
  have hG : 2 * arithmeticAbelianHeights_6 (card σ + r) W D l' + 2 ≤ arithmeticVariants (card σ + r) g W D l' := by
    unfold arithmeticVariants
    omega
  have hθ := boundedDegreeMvPolynomial_29 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aevalEqName 𝒩.name nm elimSym_2.named 𝓛.c q
  rw [elimSym_2.names] at hy
  have hw := aevalEqName 𝒩.name nm elimSym_2.named c v
  obtain ⟨hAevalIdentityChart_5, hAevalIdentityChart_8, hAevalIdentityChart_7, hAevalIdentityChart_3⟩ := aevalIdentity_143 hN (𝒩.chartImpl f) (arithmeticRelativeForm 𝒩.ε x V A ν) D W l'
  obtain ⟨hAevalIdentityChart, hAevalIdentityChart_6, hAevalIdentityChart_4, hAevalIdentityChart_2⟩ := aevalIdentity_143 hN (𝒩.chartImpl f) z D W l'
  have unit : ∀ P, Bounded (arithmeticAbelianHeights_6 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν)) P → IsUnit (aeval (evalEqUniv z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ cardInProof_136 hy hw hP (boundedDegreeMvPolynomial_2 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).1
    rw [hAevalIdentityChart_6]
    exact unit _ hbase p (hp.trans hAevalIdentityChart_8)
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).2 i
    rw [hAevalIdentityChart]
    exact unit _ (sumApply i) p (hp.trans (hAevalIdentityChart_5 i))
  · have h := (elimSym_2.addSubgroupInProof_4 f).1
    rw [hAevalIdentityChart_3] at h
    rw [hAevalIdentityChart_2]
    exact aevalInProof_11 hB hG hθ cardInProof_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (elimSym_2.classes f).1) _ hSphereMembership.1 hSphereMembership.2 h
  · have h := (elimSym_2.addSubgroupInProof_4 f).2 i
    rw [hAevalIdentityChart_7] at h
    rw [hAevalIdentityChart_4]
    exact aevalInProof_11 hB hG hθ cardInProof_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((elimSym_2.classes f).2 i) _ (hNormLeX i).1 (hNormLeX i).2 h

end ExplicitBounds.NumberFieldAbc.ChartSizes
