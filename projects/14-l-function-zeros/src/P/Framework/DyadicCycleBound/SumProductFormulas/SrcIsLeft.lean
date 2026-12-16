module
public import P.Framework.DyadicCycleBound.SumProductFormulas.ElimCenterInvariant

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

def MatrixSubmoduleSrcData.matrixNeNatAbs (𝓛 : MatrixSubmoduleSrcData) (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1))
    (y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1)) (n : 𝓛.matrixInProof_2) : submoduleInProof_6 (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛) (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1))
  (y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1))

def matrixSubmodule_8 (j : zMod (𝓛.l + 1)) : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) → F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) fun o => w (o.1, .inl o.2) j
def matrixEqAeval_2 (s : F) : 𝓛.subringMvPolynomial := fun g k => p.matrixSubmodule_8 w (Fin.cons s k.2) (g, .inl k.1)
def limUnderAtTop (g : zMod 𝓛.T) (k : 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.matrixSubmodule_8 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def subInProof (j : 𝓛.matrixSubmodule_2) : 𝓛.submoduleInProof_38 → F := Sum.elim (p.leCiSupBddAboveRangeLe j) fun s => (p.src j s.1).elim 0 (𝓛.matrixNeNatAbs w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.subalgebraInProof_8}

lemma matrixSubmoduleEqInl (hψ : p.InjCenterInvariantInjectiveIsLeft) (j : zMod (𝓛.l + 1)) (o : zMod 𝓛.T × 𝓛.matrixSubmodule) :
    p.matrixSubmodule_8 w j (𝓛.ψ p.centerInvariant o) = w (o.1, .inl o.2) j :=
  trueAndEqIffGt hψ.inj _ o

lemma elimExtendIdentity (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) {g : zMod 𝓛.T} {i : 𝓛.ValuationSubringValuationCondition} {n : 𝓛.matrixInProof_2}
    (hi : p.submoduleInProof_110 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.elimExtend (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1) g) sl i = 𝓛.matrixNeNatAbs w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (inrIffCenterInvariant_2 hψ).1 hi
    funext j
    have e : ∀ s, p.matrixSubmodule_8 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, matrixSubmoduleEqInl hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @aIdentity_3 Val.aevalEqZero_2 (j 0) with h | h <;> simp [MatrixSubmoduleSrcData.elimExtend, ShapeKindData.comapIffValuation, MatrixSubmoduleSrcData.toFunSuccAbove, matrixEqAeval_2, MatrixSubmoduleSrcData.matrixNeNatAbs, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (inrIffCenterInvariant hψ).1 hi
    funext j
    simp [MatrixSubmoduleSrcData.elimExtend, ShapeKindData.comapIffValuation, hγ, limUnderAtTop, MatrixSubmoduleSrcData.matrixNeNatAbs, ← ho, matrixSubmoduleEqInl hψ]
  · obtain ⟨-, rfl⟩ := inrIff_5.1 hi
    funext j
    rcases u with u | a <;> simp [MatrixSubmoduleSrcData.elimExtend, ShapeKindData.comapIffValuation, hγ, limUnderAtTop, MatrixSubmoduleSrcData.matrixNeNatAbs]

lemma submoduleElim_4 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) {x : zMod 𝓛.T → 𝓛.submonoidEnd_2 → F}
    (hx : x = p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) :
    submoduleInProof_93 (fun g (k : 𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ zMod (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.elimExtend (x g) (sl g) k.1)) =
    adjoinEqTop (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matrixNeNatAbs w y n) := by
  subst hx
  rw [submoduleInProof_93, @inlIdentity_3 Val.aevalEqZero_2]
  apply propextExactsEq
  refine (iffStatementEqProofTypeNeNoneIff (fun i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition => p.submoduleInProof_110 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.encodeBound_2
    𝓛.injectiveInProof_28 (𝓛.matrixNeNatAbs w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.submoduleInProof_110 c i.1 i.2 = none <;> simp [ShapeKindData.comapIffValuation, ShapeKindData.valuationBound_20, h]
  · intro i n hn; simp [ShapeKindData.comapIffValuation, ShapeKindData.valuationBound_20, hn]
  · intro i n hn; funext k; simp [ShapeKindData.comapIffValuation, ShapeKindData.valuationBound_20, hn]
  · exact fun i k n hi hk e => iEqK hp hψ i k hi hk e
  · exact fun i n hi => isLeftIdentity_2 hp hψ i hi
  · exact fun i n hi li => elimExtendIdentity hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma submoduleSrcGt (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (Φ : (zMod 𝓛.T → 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F) → submoduleInProof_3) :
    𝓛.oneLeValuation Φ (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) =
      Φ fun g k => p.subInProof w y (g, c, k.1) k.2 := by
  set submoduleInProof_689 : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.matrixNeNatAbs w y) s.2 with srcElim
  unfold MatrixSubmoduleSrcData.oneLeValuation
  calc _ = ∑ sl : zMod 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F, adjoinEqTop (sl = submoduleInProof_689) *
        Φ (fun g q => q.2.elim (fun k => p.leCiSupBddAboveRangeLe (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [submoduleElim_4 hp hψ hγ sl rfl, ← mul_assoc, mulIdentity_11]
        congr 1
        apply propextExactsEq
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [srcElim, hs] using h0 g s j (by simp [ShapeKindData.comapIffValuation, ShapeKindData.valuationBound_20, inlEqSrc, hs])
          | some n => simpa [srcElim, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [srcElim, hs]
            | some n => simp [ShapeKindData.comapIffValuation, ShapeKindData.valuationBound_20, inlEqSrc, hs] at h
          · funext j; simp [srcElim, hs]
    _ = _ := by rw [sumIdentity_4]; rfl
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
