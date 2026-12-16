module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
public import P.Framework.DyadicCycleBound.SumProductFormulas.ElimCenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

lemma valueEqZero_798 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    existsMatrixFull (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [valueEqZero_9 fun hj => h ⟨j, hj.2⟩, zero_mul]

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev SubfieldExplicitInequalities := 𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10
abbrev submoduleValuationSubring_2 := (Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕ 𝓛.SubfieldExplicitInequalities × Option (Fin 𝓛.b)
abbrev valuationSubringInProof_8 := Option (Fin 𝓛.b) ⊕ 𝓛.submoduleSubmonoidEnd
abbrev matrixSubmoduleValuationSubring := (𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8

def valuationSubringInProof_36 (rw : 𝓛.submoduleValuationSubring_2 → F) (ad : zMod 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) : 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.encodeBound_2 (ad, u))
def valuationSubringInProof_63 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (s : 𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) : 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (valuationLeOne 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def valuationSubringInProof_37 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (ad : zMod 𝓛.T) (ar : 𝓛.matrixSubmoduleValuationSubring → F) : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (𝓛.valuationSubringInProof_63 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.valuationSubringInProof_36 rw ad (.inr u)))
def ClosedAppSubAppData (c : Fin (𝓛.H + 1)) (d : 𝓛.valuationSubringInProof_8 → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = valuationLeOne 𝓛.b c
def NullCondition (c : Fin (𝓛.H + 1)) (d : 𝓛.valuationSubringInProof_8 → F) (n : Option 𝓛.matrixInProof_2) : Prop :=
  (𝓛.ClosedAppSubAppData c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.encodeBound_2 m k
def elimInl_6 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (d : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F) (y : 𝓛.Cc → F) : 𝓛.Cc → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (adjoinEqTop (𝓛.ClosedAppSubAppData c (d k.1))) (adjoinEqTop k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛)

def algebraMapIdentity_15 (g : zMod 𝓛.T) (k : 𝓛.matrixSubmoduleValuationSubring) : F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => 𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma elimInlIffValuationBound {c : Fin (𝓛.H + 1)} {g : zMod 𝓛.T} {d : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F}
    (h : ∀ i, 𝓛.NullCondition c (d i) (p.submoduleInProof_110 c g i)) (y : 𝓛.Cc → F) :
    (∀ k, y k = 𝓛.elimInl_6 c (p.submoduleMatrixSubmodule g) d y k) ↔ ∀ k, y k = p.valuationBound_20 c g k := by
  have key : ∀ y : 𝓛.Cc → F, (∀ i, y (.inr (i, .inl true)) = p.valuationBound_20 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.elimInl_6 c (p.submoduleMatrixSubmodule g) d y k = p.valuationBound_20 c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [ShapeKindData.valuationBound_20, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [MatrixSubmoduleSrcData.elimInl_6, ShapeKindData.valuationBound_20, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, mulIdentity_11]
        exact propextExactsEq (by simp [and_comm])
      · simp only [MatrixSubmoduleSrcData.elimInl_6, ShapeKindData.valuationBound_20, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact propextExactsEq (by simpa using (h i).1)
    · have e := hy i
      simp only [ShapeKindData.valuationBound_20, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [MatrixSubmoduleSrcData.elimInl_6, ShapeKindData.valuationBound_20, Sum.elim_inr, e]
      rcases hi : p.submoduleInProof_110 c g i with _ | m
      · simp [valueEqZero_9]
      · simp [oneIdentity_2, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.valuationBound_20 c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [MatrixSubmoduleSrcData.elimInl_6, ShapeKindData.valuationBound_20, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact propextExactsEq (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma cIdentity_26 (c : Fin (𝓛.H + 1)) : normedFieldEqNorm (valuationLeOne 𝓛.b c) = c :=
  kIdentity (c.2.trans_le hb)

lemma valuationSubringIff_7 (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) :
    𝓛.ClosedAppSubAppData c (𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule g) g u) ↔ p.matrixSubmoduleSubmodule (g, u) = some c := by
  unfold MatrixSubmoduleSrcData.ClosedAppSubAppData MatrixSubmoduleSrcData.valuationSubringInProof_36
  rcases e : p.matrixSubmoduleSubmodule (g, u) with _ | c'
  · simp [ShapeKindData.submoduleMatrixSubmodule, e]
  · simp only [ShapeKindData.submoduleMatrixSubmodule, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg normedFieldEqNorm h
      rw [cIdentity_26 hb, cIdentity_26 hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.SubringLamCondition)
include ok

omit hb in
lemma inrEqCenterInvariant (g : zMod 𝓛.T) (q : 𝓛.matrixSubmodule) (t : Fin 𝓛.b) : p.submoduleMatrixSubmodule g (.inr (.inl q, some t)) = p.centerInvariant (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [ShapeKindData.submoduleMatrixSubmodule, ShapeKindData.centerInvariant, hc]

lemma matrixSubmoduleLePow (c : Fin (𝓛.H + 1)) : #{o | normedFieldEqNorm (p.centerInvariant o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [centerInvariantIffInl ok hb] using ok.2.2.2.2 c
lemma centerInvariantLtAdd (o : zMod 𝓛.T × 𝓛.matrixSubmodule) : normedFieldEqNorm (p.centerInvariant o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(centerInvariantIffInl ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.InjectiveInlCondition)
include hψ

lemma nullConditionGtInl (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (a : 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) {S : zMod 𝓛.T × 𝓛.matrixSubmodule → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.centerInvariant o = (g, a) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c) :
    𝓛.NullCondition c (fun k => p.algebraMapIdentity_15 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (centerInvariantNeNoneIffExists ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.centerInvariant o = (g, a) →
      (fun k => p.algebraMapIdentity_15 g (a, k)) = 𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [ShapeKindData.algebraMapIdentity_15, ← ho, trueAndEqIffGt inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (valuationSubringIff_7 p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases hitImpl : ∃ o, 𝓛.ψ p.centerInvariant o = (g, a)
    · obtain ⟨o, ho⟩ := hitImpl
      rw [hrec o ho, valuationSubringIff_7 p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [ShapeKindData.algebraMapIdentity_15, valueEqZero_798 _ hitImpl] at this
      exact (zero_ne_one this).elim

lemma nullConditionValuationSubring (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (i : 𝓛.ValuationSubringValuationCondition) :
    𝓛.NullCondition c (𝓛.valuationSubringInProof_37 c (p.submoduleMatrixSubmodule g) g (p.algebraMapIdentity_15 g) i) (p.submoduleInProof_110 c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringInProof_37, MatrixSubmoduleSrcData.valuationSubringInProof_63, ShapeKindData.submoduleMatrixSubmodule, ShapeKindData.submoduleInProof_110, hs]
    · simp [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringInProof_37, MatrixSubmoduleSrcData.valuationSubringInProof_63, ShapeKindData.submoduleMatrixSubmodule, ShapeKindData.submoduleInProof_110, hs]
  · exact nullConditionGtInl hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (centerInvariantNeNoneIffExists ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact nullConditionGtInl hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.valuationSubringInProof_37, ShapeKindData.submoduleInProof_110, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (valuationSubringIff_7 p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (valuationSubringIff_7 p hb c g (.inr u)).1, fun m h => nomatch h⟩
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
