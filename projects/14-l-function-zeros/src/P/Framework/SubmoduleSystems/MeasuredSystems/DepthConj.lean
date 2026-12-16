module

public import P.Framework.SubmoduleSystems.MeasuredSystems.Pull

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u

variable {R : Type} [CommRing R]

inductive elimInr (M : SubmoduleSystem.{u} R) : Type u
  | elimBound (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → elimInr M) (j : Fin m) : elimInr M

structure SubmoduleSystemSubElimInrDepthData (M : SubmoduleSystem.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → elimInr M

variable {M : SubmoduleSystem.{u} R}

def elimInr.depth : elimInr M → ℕ
  | .elimBound _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def elimInr.elimInr_49 : elimInr M → SubmoduleSystemSubElimInrDepthData M
  | .elimBound n m T x _ => ⟨n, m, T, x⟩

namespace SubmoduleSystemSubElimInrDepthData
variable (g : SubmoduleSystemSubElimInrDepthData M)

def elimBound (j : Fin g.m) : elimInr M := .elimBound g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

private theorem elimInrEqDepth (v : elimInr M) : v.elimInr_49.depth + 1 = v.depth := by
  cases v; rfl

def natDegreeIdentity : Submodule R (elimInr M → M.W) := pull (Sum.elim g.x g.elimBound) g.T

def pre : Submodule R (elimInr M → M.W) := pull g.x (g.T.map (selImpl R Sum.inl))

@[simp] theorem elimBoundEqG (j : Fin g.m) : (g.elimBound j).elimInr_49 = g := rfl

theorem injectiveElimBound : Injective g.elimBound := by
  intro a b hab
  simpa [elimBound] using hab

theorem elimInrLtDepth (i : Fin g.n) : (g.x i).elimInr_49.depth < g.depth :=
  (elimInrEqDepth (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def elimInr_4 : Set (elimInr M) := {a | a.elimInr_49 ≠ g}

variable {g} {h : SubmoduleSystemSubElimInrDepthData M}

theorem rangeSubsetElimInr (hd : h.depth ≤ g.depth) : range h.x ⊆ g.elimInr_4 := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ elimInrLtDepth h i)).false

theorem subringElimInr (hd : h.depth ≤ g.depth) (hNeInProof : h ≠ g) : subringInProof_3 M g.elimInr_4 h.natDegreeIdentity :=
  subringPull (by rintro _ ⟨i | j, rfl⟩; exacts [rangeSubsetElimInr hd ⟨i, rfl⟩, hNeInProof]) _

end SubmoduleSystemSubElimInrDepthData

variable (c : M.RealZMODCondition)

def conj (G : Finset (SubmoduleSystemSubElimInrDepthData M)) : Submodule R (elimInr M → M.W) := G.inf SubmoduleSystemSubElimInrDepthData.natDegreeIdentity

theorem conjBound {G H : Finset (SubmoduleSystemSubElimInrDepthData M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def ValuationCondition (G : Finset (SubmoduleSystemSubElimInrDepthData M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (SubmoduleSystemSubElimInrDepthData M)} {A B : Submodule R (elimInr M → M.W)}

theorem ValuationCondition.mvPolynomialNeAeval_2 [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) (hH : ValuationCondition c H) :
    ValuationCondition c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).relBound_17
    (conjBound (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).relBound_17
    (conjBound (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem ValuationCondition.insertUpdate [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) {g : SubmoduleSystemSubElimInrDepthData M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : ValuationCondition c (insert g G) := by
  intro k hk
  have hs := conjBound (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.relBound_17 hs, (hG k hk).relBound_17 hs]

theorem ValuationCondition.valuationCondition_3 (hG : ValuationCondition c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : ValuationCondition c H := by
  intro g hg
  refine (hG g (hHG hg)).relBound_17 (conjBound fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun hkH => not_le.2 hlt (hd k hk hkH g hg), hlt⟩

theorem ValuationCondition.conjErase [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) {g : SubmoduleSystemSubElimInrDepthData M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : subringInProof_3 M g.elimInr_4 A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : subringInProof_3 M g.elimInr_4 (conj (G.erase g)) :=
    subringInf _ fun k hk => SubmoduleSystemSubElimInrDepthData.subringElimInr (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (SubmoduleSystemSubElimInrDepthData.rangeSubsetElimInr le_rfl) g.injectiveElimBound
    (fun j (hj : (g.elimBound j).elimInr_49 ≠ g) => hj rfl) (h.relBound_17 (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.natDegreeIdentity) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).relBound_17 (conjBound fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.pullOfLe.degreeOfLeN hpre).trans he

theorem ValuationCondition.conjInProof_60 (hG : ValuationCondition c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → subringInProof_3 M g.elimInr_4 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.relBound_17 (conjBound hn)
  | succ n ih =>
    obtain ⟨g, hDiscrEqOne, hmax⟩ :=
      Finset.exists_max_image (G \ H) SubmoduleSystemSubElimInrDepthData.depth (Finset.card_pos.1 (by omega))
    obtain ⟨hDerivativeIdentity_2, hMulEqMulNonneg⟩ := Finset.mem_sdiff.1 hDiscrEqOne
    have torsionPoints : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if hkH : k ∈ H then hd g hDerivativeIdentity_2 hMulEqMulNonneg k hkH else hmax k (Finset.mem_sdiff.2 ⟨hk, hkH⟩)
    have hE : ValuationCondition c (G.erase g) := hG.valuationCondition_3 (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact torsionPoints l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, hMulEqMulNonneg⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.conjErase hDerivativeIdentity_2 torsionPoints (hA g hDerivativeIdentity_2 hMulEqMulNonneg) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hDiscrEqOne, hn]

def ValuationConditionConjCondition (c : M.RealZMODCondition) (A : Submodule R (elimInr M → M.W)) : Prop :=
  ∃ G, ValuationCondition c G ∧ Le c (conj G) A

theorem valuationSubringInProof_33 : ValuationConditionConjCondition c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, subringTopUniv⟩

theorem ValuationConditionConjCondition.depthInProof_13 (h : ValuationConditionConjCondition c A) (hAB : Le c A B) : ValuationConditionConjCondition c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem ValuationConditionConjCondition.mono (h : ValuationConditionConjCondition c A) (hAB : A ≤ B) : ValuationConditionConjCondition c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.pullInProof hAB⟩

theorem ValuationConditionConjCondition.degreeOfLeN (hA : ValuationConditionConjCondition c A) (hB : ValuationConditionConjCondition c B) : ValuationConditionConjCondition c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, encodeInProof_10⟩ := hA
  obtain ⟨H, hH, independentInProof_2⟩ := hB
  exact ⟨G ∪ H, hG.mvPolynomialNeAeval_2 hH, (encodeInProof_10.relBound_17 (conjBound Finset.subset_union_left)).degreeOfLeN
    (independentInProof_2.relBound_17 (conjBound Finset.subset_union_right))⟩

theorem conjInProof_49 {g : SubmoduleSystemSubElimInrDepthData M} (hg : g ∈ G) : Le c (conj G) g.natDegreeIdentity :=
  (subringInProof_3.pullOfLe (subringPull (s := range (Sum.elim g.x g.elimBound)) subset_rfl g.T)).relBound_17
    (Finset.inf_le hg)

theorem ValuationConditionConjCondition.natDegreeIdentity {g : SubmoduleSystemSubElimInrDepthData M} (h : ValuationConditionConjCondition c g.pre) : ValuationConditionConjCondition c g.natDegreeIdentity := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have hgeImpl : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk hkH =>
    not_lt.1 fun e => hkH (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk hkH l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (hgeImpl k hk hkH)
  refine ⟨insert g F, (hG.valuationCondition_3 (Finset.filter_subset _ _) hd).insertUpdate ?_,
    conjInProof_49 (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, SubmoduleSystemSubElimInrDepthData.pre] using
    hG.conjInProof_60 (Finset.filter_subset _ _) hd
      (fun k hk hkH => subringPull (SubmoduleSystemSubElimInrDepthData.rangeSubsetElimInr (hgeImpl k hk hkH)) _) hle

theorem ValuationConditionConjCondition.aevalIdentity_74 {g : SubmoduleSystemSubElimInrDepthData M} (hg : g.n = 0) (hA : subringInProof_3 M (range g.elimBound) A) (h : ValuationConditionConjCondition c A) :
    Le c g.natDegreeIdentity A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [SubmoduleSystemSubElimInrDepthData.pre, frameIff, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.insertUpdate (hpre ▸ subringTopUniv)).conjInProof_60
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.relBound_17 (conjBound (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end ArithmeticProofFramework.ElimCompMapPullTheory
