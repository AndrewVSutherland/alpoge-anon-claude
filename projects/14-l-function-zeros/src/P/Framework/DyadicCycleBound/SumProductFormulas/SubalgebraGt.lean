module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import P.Framework.DyadicCycleBound.SumProductFormulas.ConsToNat
import P.Framework.DyadicCycleBound.SumProductFormulas.ComapSubmodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.subalgebraGt (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (normedFieldEqNorm (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem valSubalgebraGt {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (hV : V.SubringLamCondition D 0 r)
    (h1 : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @StarCastGtCondition V _ _ _ s α Φ) :
    @StarCastGtCondition (Val.subalgebraGt r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  StarCastGtCondition.sizeLeSelfPow (W := Val.subalgebraGt r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.subalgebraGt (r + 1) b D) (0 : Fin (r + 1))) (enc := consToNat b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => signTypeEqP h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma inrEqAddMonoidAlgebra {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @MatrixOverCondition (Val.subalgebraGt (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      SubmoduleValCondition 1 (fun x => (sg x : submoduleInProof_3)) ∧
      (∀ k, SubmoduleValCondition 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => adjoinEqTop (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, normedFieldEqNorm (nb x) ≤ 2 ^ b) ∧ ∀ x, @MatrixOverCondition.ev (Val.subalgebraGt (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((normedFieldEqNorm (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have hvImpl : normedFieldEqNorm (valuationLeOne (b + 1) D) = D := kIdentity (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : submoduleInProof_3) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => valuationLeOne (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq hvImpl).trans h4, fun x => ?_⟩
    · exact submoduleInProof_40 (V₀ := Val.aevalEqZero_2) (submoduleInProof_14.val (V₀ := Val.aevalEqZero_2) (ι := Fin 3 ⊕ Fin (b + 2)) (CompCondition.existsArithmeticAbelianHeights (.inl 0))
        (CompCondition.existsArithmeticAbelianHeights (.inl 1)) (CompCondition.existsArithmeticAbelianHeights (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : submoduleInProof_3)) fun x =>
          congrArg (fun v => ((s v : SignType) : submoduleInProof_3)) (funext fun i => by fin_cases i <;> rfl)
    · exact submoduleGt_2 (V₀ := Val.aevalEqZero_2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (CompCondition.existsArithmeticAbelianHeights (.inr ()))
        (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.existsArithmeticAbelianHeights (.inr ())) fun a _ _ => a = valuationLeOne (b + 1) D k
    · show ((s _ : SignType) : submoduleInProof_3) = _
      rw [hvImpl, sub_self, Finsupp.single_zero, hc]
  · let subringCondition_16 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => subringCondition_16 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then mvPolynomialIdentity_6 (b + 1) (bits y) k else valuationLeOne (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact submoduleInProof_14.val (V₀ := Val.aevalEqZero_2) (ι := Fin 3 ⊕ Fin (b + 2)) (CompCondition.existsArithmeticAbelianHeights (.inl 0)) (CompCondition.existsArithmeticAbelianHeights (.inr 0))
        (CompCondition.existsArithmeticAbelianHeights (.inr 1)) fun a c d => ((subringCondition_16 a c d : SignType) : submoduleInProof_3)
    · exact submoduleGt_2 (V₀ := Val.aevalEqZero_2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (CompCondition.existsArithmeticAbelianHeights (.inr ()))
        (CompCondition.existsArithmeticAbelianHeights (.inl (.inl 0)))
        (@constGt Val.aevalEqZero_2 _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (CompCondition.existsArithmeticAbelianHeights (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else valuationLeOne (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@sumFinEqSumRangeSumSubsetEq Val.aevalEqZero_2 _ _ (by omega)]
        exact (powStrictBound _).le
      · simp only [hg, ite_false]
        exact (le_of_eq hvImpl).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@sumFinEqSumRangeSumSubsetEq Val.aevalEqZero_2 _ _ (by omega)]
        simp only [MatrixOverCondition.ev, Sum.elim_inr, hg, ite_true, mono, subringCondition_16]
        rfl
      · simp only [hg, ite_false]
        rw [hvImpl, sub_self, Finsupp.single_zero]
        simp only [MatrixOverCondition.ev, Sum.elim_inr, hg, ite_false, subringCondition_16]
        simp [AddMonoidAlgebra.one_def]

theorem valEqFinsupp {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @StarCastGtCondition (Val.subalgebraGt r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (zMod T → ι → F) → ℤ, @StarCastGtCondition Val.aevalEqZero_2 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : submoduleInProof_3)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * comapBoundZeroLeOneLe H r (normEqCastGt (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle logHeightLeFinrank using fun f => inrEqAddMonoidAlgebra (r := r) h4 f
  let K : NormedAddCommGroupNormedSpace_2.SubmoduleMonoCondition (@MatrixOverCondition (Val.subalgebraGt (r + 1) b D)) (@NumberFieldFinrankCondition_4 (Val.subalgebraGt (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := NormedAddCommGroupNormedSpace_2.valEqFinsupp_2 (V := Val.subalgebraGt (r + 1) b D) (w := w) h1 h0 hw hm h4 K logHeightLeFinrank h
  refine ⟨Ψ, StarCastGtCondition.mono (V := Val.aevalEqZero_2) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end ArithmeticProofFramework.DyadicCycleBound
