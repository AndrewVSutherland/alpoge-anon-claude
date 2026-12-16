import P.AbcPolynomialMethod.EtaleChartSizes.MatrixConditionCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

namespace MatrixConditionCondition_4

private theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvPolynomialInProof_13 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def zMod_8 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem elimSym (hB : MvPolynomialBoundedDegreeCondition) (hIQ : NumDenCondition) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (algebraMapInProof : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hXIdentity_9 : q ∘ co = x)
    (hsym : ∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ mvPolynomialInProof_13 (Sum.elim algebraMapInProof c') x (den f) ≠
        0 ∧
      mvPolynomialInProof_13 (Sum.elim algebraMapInProof c') x (den f) * q (sym f) = mvPolynomialInProof_13 (Sum.elim algebraMapInProof c') x (num
          f))
    (hunit : ∀ f, IsUnit (mvPolynomialInProof_13 cS (v ∘ co) (den f)) ∧
      v (sym f) * mvPolynomialInProof_13 cS (v ∘ co) (den f) = mvPolynomialInProof_13 cS (v ∘ co) (num f))
    (cardInProof_136 : ∀ h, Bounded (2 * (F + 1) * (card Ψ * e + 1)) h → mvPolynomialInProof_13 (Sum.elim algebraMapInProof c') x h =
        0 →
      mvPolynomialInProof_13 cS (v ∘ co) h = 0) :
    MvPolynomialBoundedDegreeCondition_3 F (Sum.elim algebraMapInProof (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim algebraMapInProof c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← derivationEqAeval] at h0 ⊢
      exact cardInProof_136 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim algebraMapInProof c') x) (q ∘ sym) ∘ zMod_8 =
      Sum.elim algebraMapInProof (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hXIdentity_9 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ zMod_8 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded F (rename (zMod_8 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem nameIdentity_2 (hB : MvPolynomialBoundedDegreeCondition) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (elimSym_2 : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hXIdentity_9 : q ∘ co = x)
    (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := arithmeticVariants (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, arithmeticVariants]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded a P →
      Bounded b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x elimSym_2.names) l
  have algebraMapInProof_162 : q (co l) = x l := congrFun hXIdentity_9 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact algebraMapInProof_162.trans hx.symm
    have := cardInProof_136 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := elimSym_2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have haddImpl : Bounded 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF haddImpl
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans algebraMapInProof_162.symm)
    have := cardInProof_136 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end MatrixConditionCondition_4

open MatrixConditionCondition_4 in
theorem numDen : MatrixConditionCondition_4 := by
  intro hB hIQ hE hC pderivInProof_11 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' matrixMvPolynomial x V A ν q num den
      co sym hM
    hXIdentity_9 elimSym_2 hsym S _ c T Θ v hI hP hT hunit cardInProof_136
  have hElimSymIdentity := elimSym hB hIQ (arithmeticVariants (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ matrixMvPolynomial) q v co sym num den
    hXIdentity_9 hsym hunit cardInProof_136
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameIdentity_2 hB elimSym_2 hXIdentity_9 hElimSymIdentity (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) T v elimSym_2 hElimSymIdentity hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) v elimSym_2 hElimSymIdentity hu,
    pderivInProof_11 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) v elimSym_2 hElimSymIdentity hu⟩

end ExplicitBounds.NumberFieldAbc.ChartSizes
