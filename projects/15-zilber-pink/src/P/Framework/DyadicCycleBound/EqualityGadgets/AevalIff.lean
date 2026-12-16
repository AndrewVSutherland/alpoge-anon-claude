module
public import P.Framework.DyadicCycleBound.EqualityGadgets.SumsOverCutAndInteriorCoordinates

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : AddMonoidAlgebraData}

def elimInl_16 (e : Fin (2 ^ l) ≃ zMod l) (a : elimInProof_6 → submoduleInProof_6 l) :
    Fin (2 ^ l) ⊕ addSubgroupInProof 4 (2 ^ l) ⊕ Bool × addSubgroupInProof (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sumIdentity_363 (e : Fin (2 ^ l) ≃ zMod l) (f : (Fin (2 ^ l) → F) → submoduleInProof_3) :
    ∑ θ, f θ = ∑ θ : submoduleInProof_6 l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma sumEquivGt (e : Fin (2 ^ l) ≃ zMod l) (f : (Fin 4 → addSubgroupInProof (4 + 1) (2 ^ l) → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → submoduleInProof_6 l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma inrEqElim_3 (h : arithmeticAbelianHeights_3 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (G : Bool → (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3),
      (∀ c v, GateCondition D j s (A c v)) ∧ (∀ b, GateCondition D j s fun a : Fin 4 × Fin 4 → submoduleInProof_6 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, ConstVarSaturationData D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, isPullbackSpec_2 (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ zMod l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, hPolynomialDvdG, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (elimInl_16 e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨submoduleGt_5 (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).epImpl (some b), hPolynomialDvdG b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [elimInl_16] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact submoduleInProof_40 (submoduleGt_5 (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [isPullbackSpec_2, sumIdentity_363 e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [sumEquivGt e]
      rfl
    · rfl

def aevalIff_3 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma cardIdentity_91 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aevalIff_3 hi p.2} = card (Fin (elimRow hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [aevalIff_3, elimRow]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [aevalIff_3, elimRow]

lemma inrEqElim_2 (h : arithmeticAbelianHeights_3 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (G : Bool → (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3),
      (∀ hi v, GateCondition D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, GateCondition D j s fun a : Fin 4 × Fin 4 → submoduleInProof_6 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ aevalIff_3 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, ConstVarSaturationData D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (isPullbackSpec_2 (B false) x + isPullbackSpec_2 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := inrEqElim_3 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (GateCondition.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [aevalIff_3] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [aevalIff_3] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, isPullbackSpec_2 (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : submoduleInProof_6 l, ∑ u : Fin 4 → Fin 5 → submoduleInProof_6 l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (idealSpan θ (x v) fun c' => u (condInProof_2 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              prod_sum_eq_sum_prod_of_unique_support (fun c v => A c.castSucc v (idealSpan θ (x v) fun c' => u (condInProof_2 v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (idealSpan θ (x v) fun b => u (condInProof_2 v b)) (idealSpan θ (x v') fun b => u (condInProof_2 v' b)) h1 h2 rfl)
        _ = ∑ θ : submoduleInProof_6 l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → submoduleInProof_6 l,
              ∏ v, A c.castSucc v (idealSpan θ (x v) fun c' => u (condInProof_2 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem existsRowSide (h : arithmeticAbelianHeights_3 D j p 4 (2 ^ l) s) :
    ∃ A : IsCompactIsOpenCondition (submoduleInProof_6 l), SubmoduleElimCondition_3 D j p A ∧ ∀ row st side, GateCondition D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := inrEqElim_2 h
  have cut : ∀ hi, ElimRowCondition D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (elimRow hi (.inl hi))) (isPullbackSpec_2 (B hi)) :=
    fun hi => ElimRowCondition.aevalEqRange (hB hi) (aevalIff_3 hi) (h0 hi) (cardIdentity_91 hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3 := fun st => st.elim (fun hi => isPullbackSpec_2 (B hi)) G
  have hR : ∀ row st, ElimRowCondition D j (1000 * (s + 2 ^ l)) row (Fin (elimRow row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (ElimRowCondition.rowInProof_3 (cut hi).inlGt (by simp [elimRow, hr])).mono ?_
        cases hi <;> simp [elimRow] <;> omega
    · exact (ElimRowCondition.rowInProof_3 (hG b) (by simp [elimRow])).mono (by omega)
  unfold ElimRowCondition at hR
  choose A hA hMvPolynomialIdentity_6 using hR
  exact ⟨A, ⟨ψ, ht, hMvPolynomialIdentity_6⟩, hA⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
