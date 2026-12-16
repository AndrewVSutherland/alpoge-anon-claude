import P.TranscendenceValuations.ComputableDegreeBounds.BinaryPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints.NatPairUnusedSectionVarsTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl LeadInlCarrier SubmonoidMatrixSubmoduleIdealData MvPolynomialSubmoduleSubgroupData arithmeticEqMvPolynomial factorialBound)

theorem evalIff_8 {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : EncArrTopEncData} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem pairGt (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : PrimrecPredEncCondition Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem nonnegativeTraceBoundLt (hn : PrimrecPredEncCondition Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i, PrimrecPredEncCondition Δ i → MatrixPderivGtNotAndCases Δ fun z => Φ (σ z) (i z)) : MatrixPderivGtNotAndCases Γ fun a => ∀ i < n a, Φ a i := by
  refine continuousAtGt (nonnegativeInProof K (traceBound K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := oneLtValuation K μ hn
  have a1 := le K (succLeMul hi) n₁
  have a2 := nonnegativeInProof K (h Δ σ μ i hi)
  exact (analyticAtGtPolynomial K a1 a2 :)
theorem preGt (he : MatrixMvPolynomialCondition Γ e) : MatrixMvPolynomialCondition Γ fun a => pre (e a) (n a) :=
  mvPolynomialMorGt K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : PrimrecPredEncCondition Δ fun z => (i z).1 := (iffNumGt K (n := fun z => n (σ z))).1 hi
    have a := matrixGt_9 K (ι := fun _ => ℕ) μ he i'
    exact a
theorem idealSpanPairGtGt (hC : PrimrecPredEncCondition Γ C) (hκ : MatrixMvPolynomialCondition Γ κ) (he : MatrixMvPolynomialCondition Γ e) (hu : PrimrecPredEncCondition Γ u) : MatrixMvPolynomialCondition Γ fun a => mvPolynomialEqAeval (N a) (κ a) (e a) (u a) := by
  have y := smoothHypersurfacesEffectiveFormGt K hC
  refine mvPolynomialMorGt K (x := fun a => mvPolynomialEqAeval (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := idealSpan_4 K μ y
  have j' : PrimrecPredEncCondition Δ fun z => (j z).1 := (iffNumGt K (n := fun z => N (σ z))).1 hj
  have u₁ := oneLtValuation K μ hu
  have w := pairGt K u₁ j'
  refine contDiffAtGt K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := renameEqCoeff K μ μ'
  have l' : PrimrecPredEncCondition Θ fun z => (l z).1 := (iffNumGt K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := oneLtValuation K μ' w
  have w₃ := pairGt K w₂ l'
  have b1Impl := matrixGt_9 K M hκ hl
  have b2Impl := matrixGt_9 K (ι := fun _ => ℕ) M he w₃
  exact (measureUnitAddTorus K b1Impl b2Impl :)
theorem nonnegativeGt (hm : PrimrecPredEncCondition Γ m) (hC : PrimrecPredEncCondition Γ C) (hN : PrimrecPredEncCondition Γ N) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) (hκ : MatrixMvPolynomialCondition Γ κ) (hξ : MatrixMvPolynomialCondition Γ ξ) (hη : MatrixMvPolynomialCondition Γ η) (hf : MatrixMvPolynomialCondition Γ f) :
    MatrixPderivGtNotAndCases Γ fun a => filterInProof_5 (m a) (κ a) (ξ a) (η a) (f a) := by
  have ofApplyExtIffEq_2 := smoothHypersurfacesEffectiveFormGt K hC
  have computableGtMatrix := smoothHypersurfacesEffectiveFormGt K hN
  have yr := smoothHypersurfacesEffectiveFormGt K hr
  have ye := smImpl K (smoothHypersurfacesEffectiveFormGt K hs) yr
  have a1 := nonnegativeInProof K (tendstoGtAtTop_2 K (matrixGt_18 K hf (matrixGt_29 K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := algGt K (smImpl K ofApplyExtIffEq_2 yr) ye hC (analyticAtIdentity K ofApplyExtIffEq_2 hκ (inrGt_3 K hη)) hη
  have a3 := idealSpanMatrixGtGt K (smImpl K ofApplyExtIffEq_2 computableGtMatrix) ye hC (analyticAtIdentity K ofApplyExtIffEq_2 hκ hξ) hη
  have a4Impl := idealSpanMatrixGtGt K (smImpl K ofApplyExtIffEq_2 ye) (smoothHypersurfacesEffectiveFormGt_2 K yr) hC (analyticAtIdentity K ofApplyExtIffEq_2 hκ hη) hf
  have ackBound_2 := continuousAtGt (analyticAtGtPolynomial K a2 a3) fun _ => forall_and.symm
  have a := analyticAtGtPolynomial K (succLeIffNumGtLt K hr) (analyticAtGtPolynomial K (succLeIffNumGtLt K hm) (analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K ackBound_2 a4Impl)))
  exact a
theorem addSubgroupDistinct_2 {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : PrimrecPredEncCondition Γ n) (he : MatrixMvPolynomialCondition Γ e) : MatrixPderivGtNotAndCases Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ addSubgroupInProof (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := smoothHypersurfacesEffectiveFormGt K hn
  have p := preGt K (n := n) he
  refine traceBound K hn fun Δ σ μ b hb => ?_
  have y₁ := idealSpan_4 K μ y
  have n₁ := oneLtValuation K μ hn
  have p₁ := comapIffValuation_3 K μ p
  have v : PrimrecPredEncCondition Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : PrimrecPredEncCondition Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (coeffEqSupport 1)).1 _ Primrec.nat_sub
  have a1 := nonnegativeInProof K (natTheorGt K (ι := fun _ => ℕ) v (coeffEqSupport 0))
  have a2 := addSubgroupGt_2 K y₁ w hb n₁ p₁
  exact (analyticAtGtPolynomial K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) (hn : PrimrecPredEncCondition Γ n) {y : ∀ a, ι a → ℂ} (hy : MatrixMvPolynomialCondition Γ y)
include t hn hy
theorem evalDistinct_18 (hr : PrimrecPredEncCondition Γ r) (hf : MatrixMvPolynomialCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => ∃ A ≠ 0, subringMvPolynomial_2 (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := smoothHypersurfacesEffectiveFormGt K hr
  have d := matrixGt_18 K hf (matrixGt_29 K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : MatrixMvPolynomialCondition Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    mvPolynomialMorGt K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := matrixSubmoduleZModGt K hi
      have b1Impl := matrixGt_9 K μ hf j
      have b2Impl := matrixGtEval K μ d
      exact (matrixGt_42 K b1Impl b2Impl :)
  refine continuousAtGt (algMvPolynomialGt K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(evalIff_8 A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (evalIff_8 A).2 h.1, h.2.2⟩⟩
  have y₁ := idealSpan_4 K μ yr
  have v₁ := comapIffValuation_3 K μ v
  have a1 : MatrixPderivGtNotAndCases Δ fun z => ∀ x, eval x (A z) = 0 :=
    coeffGtMorGtGt K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := idealSpan_4 K μ' y₁
      have A₂ := pyImpl K μ' hA
      have b := mvPolynomialInProof_124 K y₂ A₂ hx
      exact (tendstoGtAtTop_2 K b :)
  have a2 := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K y₁ hA v₁)
  exact (analyticAtGtPolynomial K (nonnegativeInProof K a1) a2 :)
theorem idealSpanGt (hm : PrimrecPredEncCondition Γ m) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) (hη : MatrixMvPolynomialCondition Γ η) (hf : MatrixMvPolynomialCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => ∃ o, PbImpl (n a) (y a) (η a) (m a) (f a o) := by
  have yo := smoothHypersurfacesEffectiveFormGt_2 K (smoothHypersurfacesEffectiveFormGt K hr)
  refine nonnegativeNotForallNotGt K yo (Φ := fun a o => PbImpl (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := idealSpan_4 K μ t
  have n₁ := oneLtValuation K μ hn
  have m₁ := oneLtValuation K μ hm
  have s₁ := oneLtValuation K μ hs
  have r₁ := oneLtValuation K μ hr
  have y₁ := comapIffValuation_3 K μ hy
  have η₁ := comapIffValuation_3 K μ hη
  have f₁ := matrixGt_9 K μ hf ho
  have a := idealSpanGt_2 K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem evalGt_41 (hC : PrimrecPredEncCondition Γ C) (hN : PrimrecPredEncCondition Γ N) (hκ : MatrixMvPolynomialCondition Γ κ) (he : MatrixMvPolynomialCondition Γ e) (hξ : MatrixMvPolynomialCondition Γ ξ) : MatrixPderivGtNotAndCases Γ fun a => ∃ P, subringMvPolynomial_2 (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (mvPolynomialEqAeval (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (mvPolynomialEqAeval (N a) (κ a) (e a) i) P = 0) := by
  have computableGtMatrix := smoothHypersurfacesEffectiveFormGt K hN
  have b : PrimrecPredEncCondition Γ fun a => (N a + 2) ^ (n a + 1) := (powGt_20 K (addGt_35 K hN (coeffEqSupport 2)) (succLeMul hn) :)
  refine algMvPolynomialGt K t computableGtMatrix hn hy fun Δ σ μ P hP => ?_
  have y₁ := idealSpan_4 K μ computableGtMatrix
  have n₁ := oneLtValuation K μ hn
  have b₁ := oneLtValuation K μ b
  have ξ₁ := comapIffValuation_3 K μ hξ
  have a1 := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K y₁ hP ξ₁)
  have w : ∀ Θ θ, EncPrimrecCondition Δ Θ θ → ∀ i, PrimrecPredEncCondition Θ i → MatrixPderivGtNotAndCases Θ fun z => eval (mvPolynomialEqAeval (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := renameEqCoeff K μ μ'
    have y₂ := idealSpan_4 K M computableGtMatrix
    have C₂ := oneLtValuation K M hC
    have κ₂ := comapIffValuation_3 K M hκ
    have e₂ := comapIffValuation_3 K (ι := fun _ => ℕ) M he
    have P₂ := pyImpl K μ' hP
    have x := idealSpanPairGtGt K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := mvPolynomialInProof_124 K y₂ P₂ x
    exact (tendstoGtAtTop_2 K v :)
  have a2 := traceBound K n₁ (Φ := fun z i => eval (mvPolynomialEqAeval (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => nonnegativeInProof K (w Θ θ μ' i hi)
  have a3 := nonnegativeTraceBoundLt K b₁ (Φ := fun z i => eval (mvPolynomialEqAeval (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := nonnegativeOrIffNotImpLeftGt K (analyticAtGtPolynomial K a1 a2) (analyticAtGtPolynomial K (nonnegativeInProof K a1) a3)
  exact a
end
end UniformPoints.NatPairUnusedSectionVarsTheory

open SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory UniformPoints.NatPairUnusedSectionVarsTheory in
theorem UniformPoints.NatPairUnusedSectionVarsTheory.uniformPoints_76 (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : UniformPoints.PrimrecCondition_2 := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have ofApplyExtIffEq_2 := smoothHypersurfacesEffectiveFormGt evalEqPow hC
  have t := smImpl evalEqPow ofApplyExtIffEq_2 (smoothHypersurfacesEffectiveFormGt evalEqPow hn)
  have y := analyticAtIdentity evalEqPow ofApplyExtIffEq_2 hκ (preGt evalEqPow (n := n) he)
  have a0 := nonnegativeGt evalEqPow hm hC hN hs hr hκ hξ hη hf
  have a1 := evalDistinct_18 evalEqPow t hn y hr hf
  have a2 := idealSpanGt evalEqPow t hn y hm hs hr hη hf
  have a3 := evalGt_41 evalEqPow t hn y hC hN hκ he hξ
  have a4Impl := addSubgroupDistinct_2 evalEqPow hR hn he
  have a := integrableGtNorm evalEqPow a0 (nonnegativeOrIffNotImpLeftGt evalEqPow a1 (nonnegativeOrIffNotImpLeftGt evalEqPow a2 (nonnegativeOrIffNotImpLeftGt evalEqPow a3 a4Impl)))
  exact a
