import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.UnpairPrimrec
set_option autoImplicit false

noncomputable section
namespace UniformPoints.NatPairUnusedSectionVarsTheory
open EffectiveDefinability.subalgebraInProof_5
open SmoothHypersurfaces.EffectiveFormImpl.hMap_32 (notBallCountable pm)

def finiteDimensionalNeIsIntegral (k : ℕ) (t : ℕ → ℂ) (T : Type) [subalgebraEnd_2 T] (i : T) : ℂ := t (k.pair (subalgebraEnd_2.cd i))
def FilterCondition_12 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  filterInProof_5 m (finiteDimensionalNeIsIntegral 0 t (Fin C)) (finiteDimensionalNeIsIntegral 2 t (Fin N)) (finiteDimensionalNeIsIntegral 3 t (Fin s ⊕ Fin r)) (finiteDimensionalNeIsIntegral 4 t (Option (Fin r))) →
    PostCarrier R n m (finiteDimensionalNeIsIntegral 0 t (Fin C)) (finiteDimensionalNeIsIntegral 1 t ℕ) (finiteDimensionalNeIsIntegral 2 t (Fin N)) (finiteDimensionalNeIsIntegral 3 t (Fin s ⊕ Fin r)) (finiteDimensionalNeIsIntegral 4 t (Option (Fin r)))
def AevalIdentitySubmoduleSystem (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  FilterCondition_12 R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem pairEqFilterCondition (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : AevalIdentitySubmoduleSystem R (m.pair (C.pair (N.pair (s.pair r)))) = FilterCondition_12 R m C N s r := by
  simp only [AevalIdentitySubmoduleSystem, Nat.unpair_pair]
theorem unpairEqX (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [subalgebraEnd_2 T] (x : T → ℂ) (h : W k = Function.extend subalgebraEnd_2.cd x 0) : finiteDimensionalNeIsIntegral k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [finiteDimensionalNeIsIntegral, Nat.unpair_pair]
    rw [h]
    exact subalgebraEnd_2.inj.extend_apply x 0 i
theorem arrGt_3 (K : SchemeBranchSmoothCurveIntegralData) (Γ : EncArrTopEncData) (k : ℕ) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : MatrixMvPolynomialCondition Γ fun a => finiteDimensionalNeIsIntegral k (Γ.arr a) (ι a) := by
  have i : PrimrecPredEncCondition (Γ.ixImpl ι) fun z => subalgebraEnd_2.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := notBallCountable (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.matrixGtCoeff.2.2.1 (Γ.ixImpl ι) _ j
  exact a
theorem arrGt_4 (K : SchemeBranchSmoothCurveIntegralData) (uniformPoints_76 : PrimrecCondition_2) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : EncArrTopEncData) {c n : Γ.α → ℕ} (hc : PrimrecPredEncCondition Γ c) (hn : PrimrecPredEncCondition Γ n) : MatrixPderivGtNotAndCases Γ fun a => AevalIdentitySubmoduleSystem R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrecGtUnpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := notBallCountable primrecGtUnpair hc
  have c2 := notBallCountable primrecGtUnpair c1
  have c3Impl := notBallCountable primrecGtUnpair c2
  have a := uniformPoints_76 Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (notBallCountable u1 hc) (notBallCountable u1 c1) (notBallCountable u1 c2) (notBallCountable u1 c3Impl) (notBallCountable primrecGtUnpair c3Impl) (arrGt_3 K Γ 0 _) (arrGt_3 K Γ 1 fun _ => ℕ) (arrGt_3 K Γ 2 _) (arrGt_3 K Γ 3 _) (arrGt_3 K Γ 4 _)
  exact a

theorem uniformPoints_107 (log : EffectiveDefinability.subalgebraInProof_5.EncArrCondition) (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) (pairUnpair : EffectiveDefinability.subalgebraInProof_5.PrimrecTopCondition) (uniformPoints_76 : UniformPoints.PrimrecCondition_2) : UniformPoints.UniformPointsCondition_5 := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := arrGt_4 evalEqPow uniformPoints_76 kl.1 _ k (evalEqPow.mor ((top L).ixImpl fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (evalEqPow.bdd ((top L).ixImpl fun _ => ℕ) (fun _ => Unit) (evalEqPow.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (evalEqPow.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => AevalIdentitySubmoduleSystem R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, FilterCondition_12 R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (finiteDimensionalNeIsIntegral 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := pairUnpair L (fun a M => ∃ b ≤ M, AevalIdentitySubmoduleSystem R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend subalgebraEnd_2.cd κ 0 ∧ W 1 = Function.extend subalgebraEnd_2.cd e 0 ∧ W 2 = Function.extend subalgebraEnd_2.cd ξ 0 ∧
      W 3 = Function.extend subalgebraEnd_2.cd η 0 ∧ W 4 = Function.extend subalgebraEnd_2.cd v 0 :=
    ⟨fun j => [Function.extend subalgebraEnd_2.cd κ 0, Function.extend subalgebraEnd_2.cd e 0, Function.extend subalgebraEnd_2.cd ξ 0, Function.extend subalgebraEnd_2.cd η 0, Function.extend subalgebraEnd_2.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : AevalIdentitySubmoduleSystem R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [pairEqFilterCondition, FilterCondition_12, unpairEqX W 0 κ finsuppStrictBound, unpairEqX W 1 e w1Impl, unpairEqX W 2 ξ w2Impl, unpairEqX W 3 η submoduleExpSym, unpairEqX W 4 v submoduleInProof_20] at q'
  exact ⟨b, lb, q' hy⟩

end UniformPoints.NatPairUnusedSectionVarsTheory
