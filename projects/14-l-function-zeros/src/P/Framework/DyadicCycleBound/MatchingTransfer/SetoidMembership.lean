module

public import P.Framework.DyadicCycleBound.MatchingTransfer.GrindRole

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J submoduleSubmonoidEnd L : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : submoduleSubmonoidEnd ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def heightTransfer (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev heightTransfer_7 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma submoduleGtIdealSpan {κ : Type} (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (hvImpl : ∀ j, CompCondition (v · j)) (hu : CompCondition u) (ψ : heightTransfer_7 D → F) :
    submoduleInProof_14 (8 * 2 ^ heightTransfer D) fun z => adjoinEqTop (z o = ψ ((FinrankIdentityCondition_2 g (idealSpan_4 fun p => z (ρ p)) D y,
      fun s => v z ((valuationStrictBound g D s)⁻¹ y)), idealSpan_4 (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, CompCondition f → MvPolynomialInlCarrier 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact MvPolynomialInlCarrier.ackMembership i φ
  have intermediateFieldAdjoin_54 (j : J) : MvPolynomialInlCarrier 2 fun z : κ → F => idealSpan_4 (fun p => z (ρ p)) j :=
    (MvPolynomialInlCarrier.existsArithmeticAbelianHeights (ρ (j, .inl true))).starIdentity (MvPolynomialInlCarrier.existsArithmeticAbelianHeights (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (powGtFinrankIdentity g intermediateFieldAdjoin_54 r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have hHiLeMul := cardGt_11 fun r => (hfr r ((valuationStrictBound g D r)⁻¹ y)).starIdentity (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := cardGt_11 fun s : Fin (D + 1) => lit _ (hvImpl ((valuationStrictBound g D s)⁻¹ y))
  refine submoduleSubmoduleCard_2 (((MvPolynomialInlCarrier.existsArithmeticAbelianHeights o).starIdentity ((hHiLeMul.starIdentity hvs Prod.mk).starIdentity ((intermediateFieldAdjoin_54 y).starIdentity
    ((lit _ (hvImpl y)).starIdentity (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => adjoinEqTop (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [heightTransfer]; ring)

def heightTransfer_7.finiteDimensionalAdjoin {D : ℕ} (b : Bool) (p : heightTransfer_7 D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def heightTransfer_7.valuationLtOne_5 {D : ℕ} (b : Bool) (p : heightTransfer_7 D) : F :=
  cond b (adjoinEqTop (p.2.1 true) * p.2.2.1) (selImpl p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → ι) (ρ' : J × L → ι)

lemma submoduleCard_14 : submoduleInProof_4 (card (Bool × J) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : Bool × J) => adjoinEqTop (finiteDimensionalAdjoin g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aevalEqZero_2
  exact submoduleInProof_40 (submoduleGt fun p : Bool × J => submoduleGtIdealSpan g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => adjoinEqTop (heightTransfer_7.finiteDimensionalAdjoin p.1 w))
    fun x => propextExactsEq funext_iff

lemma cardGtAddBound (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    submoduleInProof_4 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      valuationLeOne n (addBound_2 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aevalEqZero_2
  refine submoduleInProof_40 (submoduleGt fun b => submoduleGtAddBound (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _)
    fun x => propextExactsEq ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg normedFieldEqNorm (funext (h b t))).trans
      (kIdentity ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (aIdentity_2 (h b t)) k⟩

def setoidMembership (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    submoduleInProof_23 (t + 1) L → F :=
  Sum.elim (comapIdentity g D e₄ e₅ c ν j) fun p => valuationLtOne_5 g D c (fun y => z (y, p.2)) p.1 j

lemma submoduleGtSetoidMembership (r : Bool → J → Fin n → ι) : submoduleInProof_4 (card (J × submoduleInProof_23 (t + 1) L) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : J × submoduleInProof_23 (t + 1) L) =>
      setoidMembership g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aevalEqZero_2
  refine submoduleInProof_40 (submoduleGt fun p => ?_) fun x => propextExactsEq funext_iff
  have idealSpan := submoduleGtIdealSpan g D (κ := ι ⊕ J × submoduleInProof_23 (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact idealSpan _ j (fun _ => .const 0) (.const 0)
      fun w => adjoinEqTop (w.2.1 true ∨ heightTransfer_7.finiteDimensionalAdjoin true w)
  · cases i using Fin.cases with
    | zero =>
      exact idealSpan _ j (fun _ => .const 0) (.const 0)
        fun w => adjoinEqTop (heightTransfer_7.finiteDimensionalAdjoin b w)
    | succ i =>
      exact idealSpan _ j (fun y => extendGt e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (extendGt e₅ (fun k => .inl (r b j k)) i)
        fun w => if heightTransfer_7.finiteDimensionalAdjoin b w then w.2.2.2 else heightTransfer_7.valuationLtOne_5 b w
  · exact idealSpan _ j (fun y => CompCondition.existsArithmeticAbelianHeights (.inl (ρ' (y, l)))) (CompCondition.existsArithmeticAbelianHeights (.inr (j, .inr (b, l))))
      (heightTransfer_7.valuationLtOne_5 b)

lemma elimGt_8 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × submoduleInProof_23 (t + 1) L → F) → submoduleInProof_3}
    (h : submoduleInProof_14 s Φ) : submoduleInProof_14 (card J * (50 * 2 ^ heightTransfer D * (n + card (submoduleInProof_23 (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => setoidMembership g D e₄ e₅ (fun p => z (ρ p))
        (finrankIdentity_2 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((submoduleCard_14 g D ρ).use <| (cardGtAddBound hk fun q => .inr q).use <|
    (submoduleGtSetoidMembership g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    submoduleGt_5 h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [finrankIdentity_2, addBound_2, finrankLeMinpoly, pIff]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := heightTransfer D))
    rw [hc, hm]
    ring_nf
    omega

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
