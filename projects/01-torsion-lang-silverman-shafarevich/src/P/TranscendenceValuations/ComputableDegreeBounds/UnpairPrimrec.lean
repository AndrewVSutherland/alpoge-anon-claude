import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
set_option autoImplicit false

noncomputable section
open EffectiveDefinability.subalgebraInProof_5
namespace SmoothHypersurfaces.EffectiveFormImpl
namespace hMap_32
def matrixInProof_43 (n d N : ℕ) (t : ℕ → ℂ) (i : toLexInProof n d N) : ℂ := t (subalgebraEnd_2.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → CompletionCondition (matrixInProof_43 n d N t) → MatrixAlgCondition_2 (E b) b (submoduleSubfieldZMod_3 (matrixInProof_43 n d N t)) (matrixInProof_43 n d N t)
theorem notBallCountable {Γ : EncArrTopEncData} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : PrimrecPredEncCondition Γ k) : PrimrecPredEncCondition Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem arrGt (K : SchemeBranchSmoothCurveIntegralData) (m : GroundNumberFieldCondition_2) (existsNumberFieldFinrank : ToLexCompletionConditionCondition) (rangeIdentity_3 : MvPolynomialCondition_21) {E : ℕ → ℕ} (hE : Primrec E) (Γ : EncArrTopEncData) {n d N b : Γ.α → ℕ} (hn : PrimrecPredEncCondition Γ n) (hd : PrimrecPredEncCondition Γ d) (hN : PrimrecPredEncCondition Γ N) (hb : PrimrecPredEncCondition Γ b) :
    MatrixPderivGtNotAndCases Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => toLexInProof (n a) (d a) (N a)).2.2.2.1
  have v := K.matrixGtCoeff.2.2.1 (Γ.ixImpl fun a => toLexInProof (n a) (d a) (N a)) (fun z => subalgebraEnd_2.cd z.2) i
  obtain ⟨t, p, u⟩ := existsNumberFieldFinrank Γ n d N (fun a => matrixInProof_43 (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := rangeIdentity_3 Γ (fun a => toLexInProof (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => matrixInProof_43 (n a) (d a) (N a) (Γ.arr a)) _ (notBallCountable hE hb) hb hn v p
  have l := K.natInProof.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (notBallCountable (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end hMap_32
open hMap_32 in
theorem zModMaxMap : EncArrCondition → SchemeBranchSmoothCurveIntegralData → PrimrecTopCondition → GroundNumberFieldCondition_2 → ToLexCompletionConditionCondition → MvPolynomialCondition_21 → SubMonotoneRelRelMapData → ComputableConditionCondition := by
  rintro ⟨L⟩ K s m existsNumberFieldFinrank rangeIdentity_3 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrecGtUnpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := arrGt K m existsNumberFieldFinrank rangeIdentity_3 hE _ (notBallCountable u1 k) (notBallCountable u1 (notBallCountable primrecGtUnpair k)) (notBallCountable primrecGtUnpair (notBallCountable primrecGtUnpair k)) (K.mor ((top L).ixImpl fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).ixImpl fun _ => ℕ) (fun _ => Unit) (K.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d l2Impl N expLeNorm y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend subalgebraEnd_2.cd y 0) (pm l1 (pm l2Impl expLeNorm))
  simp only [Nat.unpair_pair] at q
  rw [Q, show matrixInProof_43 n d N (Function.extend subalgebraEnd_2.cd y 0) = y from funext fun i => subalgebraEnd_2.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end SmoothHypersurfaces.EffectiveFormImpl
