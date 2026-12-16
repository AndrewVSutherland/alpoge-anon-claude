import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MorHl

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
attribute [local irreducible] SubalgebraCondition adjugateEqPerm Pt TotalDegreeMatrixCondition matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition EncPrimrecCondition

theorem CardMvPolynomialCondition_2.isHomogeneousInProof_96 (K : SchemeBranchSmoothCurveIntegralData) (memSupportIffCoeffSum : MvPolynomialCoeffCondition) {Γ : EncArrTopEncData} {J : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] (t : PrimrecPrimrecRelCondition Γ J) {N b : Γ.α → ℕ} (hN : PrimrecPredEncCondition Γ N) (hb : PrimrecPredEncCondition Γ b)
    (Φ : ∀ a, (J a → AddSubmonoidSubmoduleCarrier (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → AddSubmonoidSubmoduleCarrier (N (σ z)) ℂ), EncPrimrecCondition Γ Δ σ → filterInProof Δ q → MatrixPderivGtNotAndCases Δ fun z => Φ (σ z) (q z)) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ g : J a → AddSubmonoidSubmoduleCarrier (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := memSupportIffCoeffSum.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    analyticAtGtPolynomial K (algebraicIndependentElim K (pYImpl K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((memSupportIffCoeffSum.1 Θ (fun z => Fin (N (σ (τ z)))) (fractionRingSubring K (oneLtValuation K (renameEqCoeff K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (CardMvPolynomialCondition_2.univMembership_4 K Θ)
        (CardMvPolynomialCondition_2.natDegreeEqEval K m' (G := q) hq hl :) (oneLtValuation K (renameEqCoeff K m m') hb :)).2.2.1) (notAevalOneNeZero K (h Δ σ q m hq))
  exact continuousAtGt (notAevalOneNeZero K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : SchemeBranchSmoothCurveIntegralData) (memSupportIffCoeffSum : MvPolynomialCoeffCondition) (pf : MatrixMvPolynomialCondition_4) {Γ : EncArrTopEncData} {J : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] (t : PrimrecPrimrecRelCondition Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hN : PrimrecPredEncCondition Γ N) (hG : filterInProof Γ G)
include K t hN hG
include memSupportIffCoeffSum in
theorem CardMvPolynomialCondition_2.subalgebraConditionGt_3 {J' : Γ.α → Type} [∀ a, subalgebraEnd_2 (J' a)] [∀ a, Fintype (J' a)] (t' : PrimrecPrimrecRelCondition Γ J') (H : ∀ a, J' a → AddSubmonoidSubmoduleCarrier (N a) ℂ) (hH : filterInProof Γ H) (he : PrimrecPredEncCondition Γ e) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ j, SubalgebraCondition Set.univ (e a) (H a) (G a j) := by
  have m := sigmaInProof_2 K Γ J
  have a1 := memSupportIffCoeffSum.2.1 (Γ.ixImpl J) (fun z => J' z.1) (pYImpl K m t') (fun z => N z.1) (fun z => H z.1) (oneLtValuation K m hN) (CardMvPolynomialCondition_2.morMvPolynomialGt K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (CardMvPolynomialCondition_2.univMembership_4 K _) (oneLtValuation K m he) hG
  exact (natGt K t a1 :)
include memSupportIffCoeffSum pf in
theorem CardMvPolynomialCondition_2.prodGt_2 (hc : PrimrecPredEncCondition Γ c) (hd : PrimrecPredEncCondition Γ d) (he : PrimrecPredEncCondition Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : MatrixMvPolynomialCondition Γ x) (hι : Dt Γ ι)
    (hκ : Dt Γ κ) : MatrixPderivGtNotAndCases Γ fun a => eval (x a) (adjugateEqPerm (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, SubalgebraCondition Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := fractionRingSubring K hN
  have d1 := CardMvPolynomialCondition_2.inrGt K (J := J) (derivationSubmodule K hι hκ)
  have p1 := CardMvPolynomialCondition_2.morSelGt K (G := fun a => elimInProof_7 (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := algebraMapNeZero K (aevalEqEval K (x := x) y p1 hx)
  have s1 : filterInProof Γ fun a => G a ∘ ι a := (CardMvPolynomialCondition_2.selImpl K (G := G) hG hι :)
  have s2 : filterInProof Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : AddSubmonoidSubmoduleCarrier (N a) ℂ) := (CardMvPolynomialCondition_2.isMaximalIffAlgebraMap K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (fractionRingSubring K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : AddSubmonoidSubmoduleCarrier (N a) ℂ)) s2
  have y2 := derivationGtGt_2 K (fractionRingSubring K hc) (derivationGt K y he)
  have a3 := CardMvPolynomialCondition_2.subalgebraConditionGt_3 K memSupportIffCoeffSum t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (addGt_3 K he hd)
  exact continuousAtGt (analyticAtGtPolynomial K p2 a3) fun a => and_congr (by rw [elimInProof_7, Sum.elim_inr]) Iff.rfl
include memSupportIffCoeffSum pf in
theorem CardMvPolynomialCondition_2.contDiffAtInProof_2 (hc : PrimrecPredEncCondition Γ c) (hd : PrimrecPredEncCondition Γ d) (he : PrimrecPredEncCondition Γ e) : MatrixPderivGtNotAndCases Γ fun z => EvalSubalgebraConditionCondition (c z) (d z) (e z) (G z) := by
  have y := fractionRingSubring K hN
  refine CardMvPolynomialCondition_2.mvPolynomialInlIdentityMem K y (S := fun a => {x | Pt (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (adjugateEqPerm (G a) ι κ) ≠ 0 ∧ ∀ j, SubalgebraCondition Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine CardMvPolynomialCondition_2.xiImpl K (pYImpl K m (derivationGt K t hc)) fun Θ τ m₁ ι hι => CardMvPolynomialCondition_2.xiImpl K (pYImpl K (renameEqCoeff K m m₁) (derivationGt K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := renameEqCoeff K (renameEqCoeff K m m₁) m₂
  have x2Impl := pV K (x := x) (renameEqCoeff K m₁ m₂) hx
  have i2Impl := sumInProof K m₂ hι
  have g2 := CardMvPolynomialCondition_2.morMvPolynomialGt K M (G := G) hG
  exact (CardMvPolynomialCondition_2.prodGt_2 K memSupportIffCoeffSum pf (pYImpl K M t) (G := fun z => G (σ (τ (ρ z)))) (oneLtValuation K M hN) g2 (oneLtValuation K M hc) (oneLtValuation K M hd) (oneLtValuation K M he) (x := fun z => x (τ (ρ z))) x2Impl i2Impl hκ :)
include memSupportIffCoeffSum pf in
theorem CardMvPolynomialCondition_2.inlEqMvPolynomial (hd : PrimrecPredEncCondition Γ d) (he : PrimrecPredEncCondition Γ e) : MatrixPderivGtNotAndCases Γ fun z => IsHomogeneousEvalCondition_7 (d z) (e z) (G z) := by
  have y := fractionRingSubring K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := CardMvPolynomialCondition_2.isHomogeneousInProof_96 K memSupportIffCoeffSum y hN (addGt_3 K he (coeffEqSupport 1)) (fun a g => (∀ x, Pt (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, Pt (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (CardMvPolynomialCondition_2.natDegreeNeEval K (S := fun z => {x | Pt (G (σ z)) x}) (pYImpl K m y) (pS K m (S := fun a => {x | Pt (G a) x}) s) (oneLtValuation K m he) (g := q) hq :)
  have a2 := CardMvPolynomialCondition_2.isHomogeneousInProof_96 K memSupportIffCoeffSum (unitGt K Γ) hN hd (fun a g => (∀ x, Pt (G a) x → eval x (g ()) = 0) → SubalgebraCondition Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := CardMvPolynomialCondition_2.morSelGt K (G := q) hq (supportEqUpdate Δ ())
    have b1Impl := CardMvPolynomialCondition_2.valuationBound_4 K (S := fun z => {x | Pt (G (σ z)) x}) (pYImpl K m y) (pS K m (S := fun a => {x | Pt (G a) x}) s) q0
    have b2Impl := memSupportIffCoeffSum.2.1 Δ (fun z => J (σ z)) (pYImpl K m t) (fun z => N (σ z)) (fun z => G (σ z)) (oneLtValuation K m hN) (CardMvPolynomialCondition_2.morMvPolynomialGt K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (CardMvPolynomialCondition_2.univMembership_4 K Δ) (coeffEqSupport 0) q0
    exact (integrableGtNorm K b1Impl b2Impl :)
  have a0 := CardMvPolynomialCondition_2.aevalEqSpan K y (S := fun a => {x | Pt (G a) x}) s
  exact continuousAtGt (analyticAtGtPolynomial K a0 (analyticAtGtPolynomial K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem projectiveVarietiesMap_13 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_24 := fun f memSupportIffCoeffSum pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨CardMvPolynomialCondition_2.contDiffAtInProof_2 f.toSchemeBranchSmoothCurveIntegralData memSupportIffCoeffSum pf t hN hG hc hd he, CardMvPolynomialCondition_2.inlEqMvPolynomial f.toSchemeBranchSmoothCurveIntegralData memSupportIffCoeffSum pf t hN hG hd he⟩

end ProjectiveVarieties.E
