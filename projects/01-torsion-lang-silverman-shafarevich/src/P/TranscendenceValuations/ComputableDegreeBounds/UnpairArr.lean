import P.TranscendenceValuations.ComputableDegreeBounds.ScalarColumnImage
import P.TranscendenceValuations.ComputableDegreeBounds.UniformPoints11
import P.TranscendenceValuations.ComputableDegreeBounds.AevalIdentitySubmoduleSystem
set_option autoImplicit false

noncomputable section
namespace UniformPoints.CoeffSuccCCurryUncurryTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory UniformPoints.NatPairUnusedSectionVarsTheory
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl)
open SmoothHypersurfaces.EffectiveFormImpl.hMap_32 (notBallCountable pm)
def NumberFieldIsCMCondition {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, AlgImpl n y (a l)) ∧ ∀ o, ValCondition n (Sum.elim a u) (v o) ∧ ValCondition n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, subringMvPolynomial_2 n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def LamAlgebraicNumbersCondition {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ filterInProof_5 m (scalarColumnImage C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, subringMvPolynomial_2 n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, PbImpl n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ NumberFieldIsCMCondition n (pre e n) (η i) (η j)
section
variable {Γ : EncArrTopEncData} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem algElimGt {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : PrimrecPredEncCondition Γ n) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) (hy : MatrixMvPolynomialCondition Γ y) (hu : MatrixMvPolynomialCondition Γ u) (hvImpl : MatrixMvPolynomialCondition Γ v) :
    MatrixPderivGtNotAndCases Γ fun a => NumberFieldIsCMCondition (n a) (y a) (u a) (v a) := by
  have dimForAllData := smoothHypersurfacesEffectiveFormGt K hn
  have ye := smImpl K (smoothHypersurfacesEffectiveFormGt K hs) (smoothHypersurfacesEffectiveFormGt K hr)
  have a1 := existsIsNoetherianNoetherian K dimForAllData (Φ := fun a c => (∀ l, AlgImpl (n a) (y a) (c l)) ∧ ∀ o, ValCondition (n a) (Sum.elim c (u a)) (v a o) ∧ ValCondition (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := oneLtValuation K μ hn
    have t₁ := idealSpan_4 K μ dimForAllData
    have t₂ := idealSpan_4 K μ ye
    have y₁ := comapIffValuation_3 K μ hy
    have u₁ := comapIffValuation_3 K μ hu
    have v₁ := comapIffValuation_3 K μ hvImpl
    have b1Impl := algGt K t₁ t₁ n₁ y₁ hc
    have b2Impl := idealSpanMatrixGtGt K (smImpl K t₁ t₂) t₂ n₁ (analyticAtIdentity K t₁ hc u₁) v₁
    have b3Impl := idealSpanMatrixGtGt K (smImpl K t₁ t₂) t₂ n₁ (analyticAtIdentity K t₁ hc v₁) u₁
    have b := analyticAtGtPolynomial K b1Impl (analyticAtGtPolynomial K b2Impl b3Impl)
    exact continuousAtGt b fun _ => and_congr_right' forall_and.symm
  have a2 := matrixInProof_91 K ye hu hvImpl
  have a3 := algMvPolynomialGt K dimForAllData ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := idealSpan_4 K μ ye
    have u₁ := comapIffValuation_3 K μ hu
    have v₁ := comapIffValuation_3 K μ hvImpl
    have b := analyticAtGtPolynomial K (tendstoGtAtTop_2 K (mvPolynomialInProof_124 K t₂ hP u₁)) (nonnegativeInProof K (tendstoGtAtTop_2 K (mvPolynomialInProof_124 K t₂ hP v₁)))
    exact b
  have a := analyticAtGtPolynomial K a1 (nonnegativeOrIffNotImpLeftGt K a2 a3)
  exact a
theorem scalarColumnImageGt (he : MatrixMvPolynomialCondition Γ e) (hi : PrimrecPredEncCondition Γ i) : MatrixMvPolynomialCondition Γ fun a => scalarColumnImage (C a) (e a) (i a) :=
  mvPolynomialMorGt K (x := fun a => scalarColumnImage (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : PrimrecPredEncCondition Δ fun z => (l z).1 := (iffNumGt K (n := fun z => C (σ z))).1 hl
    have p := pairGt K (oneLtValuation K μ hi) l'
    have a := matrixGt_9 K μ he p
    exact a
variable (hn : PrimrecPredEncCondition Γ n) (hm : PrimrecPredEncCondition Γ m) (hC : PrimrecPredEncCondition Γ C) (hN : PrimrecPredEncCondition Γ N) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) (he : MatrixMvPolynomialCondition Γ e) (hξ : MatrixMvPolynomialCondition Γ ξ) (hη : PrimrecConstCondition Γ η) (hf : PrimrecConstCondition Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem nonnegativeNonnegativeGtGt (hi : PrimrecPredEncCondition Γ i) : MatrixPderivGtNotAndCases Γ fun a => LamAlgebraicNumbersCondition (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := smoothHypersurfacesEffectiveFormGt K hn
  have y := preGt K (n := n) he
  have u := unfoldMatrixGtGt K hη hi
  have g := unfoldMatrixGtGt K hf hi
  have a0 := nonnegativeInProof K (nonnegativeGt K hm hC hN hs hr (scalarColumnImageGt K he hi) hξ u g)
  have a1 := evalDistinct_18 K t hn y hr g
  have a2 := idealSpanGt K t hn y hm hs hr u g
  have a3 := traceBound K hn (Φ := fun a j => j ≠ i a ∧ NumberFieldIsCMCondition (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := oneLtValuation K μ hi
    have y₁ := comapIffValuation_3 K μ y
    have u₁ := comapIffValuation_3 K μ u
    have η₁ := unfoldMatrixGtGt_2 K μ hη
    have v₁ := unfoldMatrixGtGt K η₁ hj
    have b1Impl := nonnegativeInProof K (natTheorGt K hj i₁)
    have b2Impl := algElimGt K (oneLtValuation K μ hn) (oneLtValuation K μ hs) (oneLtValuation K μ hr) y₁ u₁ v₁
    have b := analyticAtGtPolynomial K b1Impl b2Impl
    exact b
  have a := nonnegativeOrIffNotImpLeftGt K a0 (nonnegativeOrIffNotImpLeftGt K a1 (nonnegativeOrIffNotImpLeftGt K a2 a3))
  exact a
theorem traceBoundGt : MatrixPderivGtNotAndCases Γ fun a => PreFilterCondition (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := traceBound K hn (Φ := fun a i => LamAlgebraicNumbersCondition (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := comapIffValuation_3 K μ he
    have ξ₁ := comapIffValuation_3 K μ hξ
    have η₁ := unfoldMatrixGtGt_2 K μ hη
    have f₁ := unfoldMatrixGtGt_2 K μ hf
    have b := nonnegativeNonnegativeGtGt K (oneLtValuation K μ hn) (oneLtValuation K μ hm) (oneLtValuation K μ hC) (oneLtValuation K μ hN) (oneLtValuation K μ hs) (oneLtValuation K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def submoduleSubgroup_2 (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  PreFilterCondition n m C (finiteDimensionalNeIsIntegral 0 t ℕ) (finiteDimensionalNeIsIntegral 1 t (Fin N)) (Function.curry (finiteDimensionalNeIsIntegral 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (finiteDimensionalNeIsIntegral 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  submoduleSubgroup_2 c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem pairEqSubmoduleSubgroup (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = submoduleSubgroup_2 m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem submoduleSubgroupGt (K : SchemeBranchSmoothCurveIntegralData) (Γ : EncArrTopEncData) {n m C N s r : Γ.α → ℕ} (hn : PrimrecPredEncCondition Γ n) (hm : PrimrecPredEncCondition Γ m) (hC : PrimrecPredEncCondition Γ C) (hN : PrimrecPredEncCondition Γ N) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) :
    MatrixPderivGtNotAndCases Γ fun a => submoduleSubgroup_2 (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : PrimrecConstCondition Γ fun a => Function.curry (finiteDimensionalNeIsIntegral 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := arrGt_3 K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : PrimrecConstCondition Γ fun a => Function.curry (finiteDimensionalNeIsIntegral 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := arrGt_3 K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := traceBoundGt K hn hm hC hN hs hr (arrGt_3 K Γ 0 fun _ => ℕ) (arrGt_3 K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem arrGt_5 (K : SchemeBranchSmoothCurveIntegralData) (Γ : EncArrTopEncData) {c n : Γ.α → ℕ} (hc : PrimrecPredEncCondition Γ c) (hn : PrimrecPredEncCondition Γ n) : MatrixPderivGtNotAndCases Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrecGtUnpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := notBallCountable primrecGtUnpair hc
  have c2 := notBallCountable primrecGtUnpair c1
  have c3Impl := notBallCountable primrecGtUnpair c2
  have a := submoduleSubgroupGt K Γ hn (notBallCountable u1 hc) (notBallCountable u1 c1) (notBallCountable u1 c2) (notBallCountable u1 c3Impl) (notBallCountable primrecGtUnpair c3Impl)
  exact a
theorem uniformPoints_147 (log : EffectiveDefinability.subalgebraInProof_5.EncArrCondition) (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) (pairUnpair : EffectiveDefinability.subalgebraInProof_5.PrimrecTopCondition) : UniformPoints.IntermediateFieldCondition_5 := by
  intro mvPolynomialInProof_9
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := arrGt_5 evalEqPow _ k (evalEqPow.mor ((top L).ixImpl fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (evalEqPow.bdd ((top L).ixImpl fun _ => ℕ) (fun _ => Unit) (evalEqPow.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (evalEqPow.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, submoduleSubgroup_2 m C N s r t n := fun m C N s r t => mvPolynomialInProof_9 m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := pairUnpair L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend subalgebraEnd_2.cd e 0 ∧ W 1 = Function.extend subalgebraEnd_2.cd ξ 0 ∧ W 2 = Function.extend subalgebraEnd_2.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend subalgebraEnd_2.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend subalgebraEnd_2.cd e 0, Function.extend subalgebraEnd_2.cd ξ 0, Function.extend subalgebraEnd_2.cd (Function.uncurry η) 0, Function.extend subalgebraEnd_2.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [pairEqSubmoduleSubgroup, submoduleSubgroup_2, unpairEqX W 0 e finsuppStrictBound, unpairEqX W 1 ξ w1Impl, unpairEqX W 2 _ w2Impl, unpairEqX W 3 _ submoduleExpSym, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end UniformPoints.CoeffSuccCCurryUncurryTheory
