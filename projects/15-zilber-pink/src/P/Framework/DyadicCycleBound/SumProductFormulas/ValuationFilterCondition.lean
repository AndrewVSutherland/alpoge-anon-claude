module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable {𝓛 : MatrixSubmoduleSrcData}

abbrev matrixInProof_398 (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T → zMod (𝓛.l + 1) × Fin 𝓛.matrixInProof_10 → F

def valuationSubringInProof_27 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : zMod 𝓛.T → 𝓛.valuationSubringInProof → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else ofRealMulVec) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def uniformMordellCountSharpEqRoot (δ : matrixInProof_398 𝓛) (a : zMod 𝓛.T × Fin 𝓛.matrixInProof_10) : submoduleInProof_6 (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma submoduleIdentity_57 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : (fun a => 𝓛.submoduleInProof_127 (valuationSubringInProof_27 δ xl ofRealMulVec) (a.1, .inr a.2)) = uniformMordellCountSharpEqRoot δ := rfl

lemma valuationSubringIdentity_9 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) (s : F) : 𝓛.mulMemOfReal s (valuationSubringInProof_27 δ xl ofRealMulVec) = if s = 0 then xl else ofRealMulVec := by
  funext g p
  by_cases hs : s = 0 <;> simp [MatrixSubmoduleSrcData.mulMemOfReal, MatrixSubmoduleSrcData.submoduleInProof_127, valuationSubringInProof_27, hs]

def ValuationFilterCondition_2 (x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) : Prop :=
  ∀ g (p : zMod (𝓛.l + 1) × 𝓛.matrixSubmodule), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma singleIdentity_137 (g : zMod 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma tailIdentity_7 {n : ℕ} (j : zMod (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma valuationSubringIff_6 (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : ValuationFilterCondition_2 (valuationSubringInProof_27 δ xl ofRealMulVec) ↔ xl = ofRealMulVec := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [valuationSubringInProof_27, singleIdentity_137, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, tailIdentity_7] using this
  · rintro rfl g p
    simp [valuationSubringInProof_27, singleIdentity_137, tailIdentity_7]

lemma valCard : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ (card 𝓛.valuationSubringInProof) fun x : zMod 𝓛.T → 𝓛.valuationSubringInProof → F => adjoinEqTop (ValuationFilterCondition_2 x) := by
  let _ : Val := Val.aevalEqZero_2
  have h := prodGt_3 (T := 𝓛.T) (ι := 𝓛.valuationSubringInProof) <| submoduleGt (J := zMod (𝓛.l + 1) × 𝓛.matrixSubmodule) fun p =>
    submoduleGt_2 (f := fun y : zMod 𝓛.T × 𝓛.valuationSubringInProof → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) fun a b _ => a = b
  refine submoduleArg h ?_ fun x => ?_
  · simp only [MatrixSubmoduleSrcData.valuationSubringInProof, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [prodIdentity]; exact propextExactsEq (by simp [ValuationFilterCondition_2])

lemma valGtPow {T s h₀ : ℕ} {ι : Type} {Θ : (zMod T → ι → F) → submoduleInProof_3} (H : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ s Θ) :
    @subalgebraInProof_7 Val.aevalEqZero_2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.aevalEqZero_2
  have h := elimGt_2 (B := Fin h₀) (argRelGt (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => CompCondition.existsArithmeticAbelianHeights _)
  refine submoduleArg h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma integralBound_3 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → ℤ}
    (H : @StarCastGtCondition Val.aevalEqZero_2 _ _ _ s α fun i x => (Ψ i x : submoduleInProof_3)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixInProof_10)
    (hy : 10 * (h₀ + card 𝓛.valuationSubringInProof + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y U ∧ ∀ i, ∃ δ : matrixInProof_398 𝓛, ∀ xl ofRealMulVec, U (valuationSubringInProof_27 δ xl ofRealMulVec) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * adjoinEqTop (xl = ofRealMulVec) + Ψ i (valuationSubringInProof_27 δ xl ofRealMulVec) : ℤ) : submoduleInProof_3) := by
  let _ : Val := Val.aevalEqZero_2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := zMod (𝓛.l + 1) × Fin 𝓛.matrixInProof_10)
    (hD.trans (by simpa using hα))
  let f : (𝓛.valuationSubringInProof → F) → D ⊕ 𝓛.valuationSubringInProof → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, CompCondition (f · j) := by rintro (a | p) <;> exact CompCondition.existsArithmeticAbelianHeights _
  refine ⟨_, submoduleArg (addGt_13 (valGtPow (h₀ := h₀) valCard) (argRelGt hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl ofRealMulVec => ?_⟩
  have hinImpl : (fun g => f (valuationSubringInProof_27 (fun g => Function.extend e (d i g) 0) xl ofRealMulVec g)) =
      fun g => Sum.elim (d i g) (valuationSubringInProof_27 (fun g => Function.extend e (d i g) 0) xl ofRealMulVec g) := by
    funext g a; rcases a with a | p
    · simp [f, valuationSubringInProof_27, e.injective.extend_apply]
    · rfl
  simp only [hinImpl, hd, propextExactsEq (valuationSubringIff_6 _ xl ofRealMulVec)]
  by_cases h : xl = ofRealMulVec <;> simp [h]

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
