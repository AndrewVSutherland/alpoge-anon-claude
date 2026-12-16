module
public import P.Framework.DyadicCycleBound.SortingByKeys.CondExacts

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

structure MatrixMvPolynomialMatrixZeroLocus (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma decideEqDecideInjEq {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (MatrixMvPolynomialMatrixZeroLocus T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev encodeBoundElim_2 (T η : ℕ) := zMod T × zMod η
abbrev encodeBoundElim (T η : ℕ) := zMod T × F × zMod η
def encodeBound_2 {η : ℕ} (n : F × zMod η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma injectiveEncodeBound {η : ℕ} : Function.Injective (encodeBound_2 (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma addEqA_3 {T : ℕ} (a b : zMod T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

namespace MatrixMvPolynomialMatrixZeroLocus
variable {T η : ℕ} {submoduleSubmonoidEnd : Type} (G : MatrixMvPolynomialMatrixZeroLocus T η)

def mvPolynomialPolynomial_2 (s : Bool) (d : zMod η) : zMod T := fun t => if G.H t = s then d (G.φ t) else 0
def zMemRange (s : Bool) (g : zMod T) : zMod η := valuationStrictBound (G.H · = s) G.φ g
def elimBind (s : Bool) (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) : zMod η := m i + G.zMemRange s i.1
def mid (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) : zMod T := i.1 + G.mvPolynomialPolynomial_2 false (G.elimBind false m i)
def numMemSpan (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : zMod T := cond s (G.mid (m false) i) i.1
def instIntermediateFieldDist (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : zMod T := G.numMemSpan m s i + G.mvPolynomialPolynomial_2 s (G.elimBind s (m s) i)
def evalEqUniv (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : encodeBoundElim T η :=
  (G.numMemSpan m s i, inlSubDep c i, G.elimBind s (m s) i)
def valuationBound_20 (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) : encodeBoundElim T η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) fun i =>
    elimInProof_40 (condExacts (cond s (G.elimBind false (m false) i) i.2) (lead c (G.elimBind true (m true)) i))
def charTwo {V : Type} (s : Bool) (u : encodeBoundElim T η → V) (g : zMod T) (n : F × zMod η) : V := u (g + G.mvPolynomialPolynomial_2 s n.2, n)

variable {G} {c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F} {m : Bool → encodeBoundElim_2 T η → zMod η}

lemma injUnfoldEq {s : Bool} {t : Fin T} (h : G.H t = s) (g : zMod T) : G.zMemRange s g (G.φ t) = g t :=
  diteEqLeftDiteEqRightEq (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma unfoldExactsEq_3 {s : Bool} {g g' : zMod T} (h : ∀ t, G.H t = s → g t = g' t) : G.zMemRange s g = G.zMemRange s g' := by
  funext d; unfold zMemRange valuationStrictBound; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma midIdentity_7 (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mvPolynomialPolynomial_2, elimBind, Pi.add_apply]
  split_ifs with h
  · rw [injUnfoldEq h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma condTrueAddApplyEq (i : encodeBoundElim_2 T η) (t : Fin T) : G.instIntermediateFieldDist m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.mvPolynomialPolynomial_2 true (G.elimBind true (m true) i) t = _
  rw [midIdentity_7]
  cases hH : G.H t
  · simp [mvPolynomialPolynomial_2, hH]
  · simp only [mvPolynomialPolynomial_2, hH, elimBind, Pi.add_apply, injUnfoldEq hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma elimBindIdentity {V : Type} (s : Bool) (u : encodeBoundElim T η → V) (i : encodeBoundElim_2 T η) :
    G.charTwo s u (G.instIntermediateFieldDist m s i) (inlSubDep c i, G.elimBind s (m s) i) = u (G.evalEqUniv c m s i) := by
  simp only [charTwo, instIntermediateFieldDist, evalEqUniv, addEqA_3]
lemma addIffElimBind (s : Bool) (i : encodeBoundElim_2 T η) (g : zMod T) (n : F × zMod η) : G.evalEqUniv c m s i = (g + G.mvPolynomialPolynomial_2 s n.2, n) ↔
    G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (inlSubDep c i, G.elimBind s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.numMemSpan m s i = g + G.mvPolynomialPolynomial_2 s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [instIntermediateFieldDist, h1, addEqA_3]
  · rintro ⟨rfl, rfl⟩
    simp only [evalEqUniv, instIntermediateFieldDist, addEqA_3]

lemma midElimBind {m : encodeBoundElim_2 T η → zMod η} (h : NameSpanChartKindData c Prod.fst m) : NameSpanChartKindData c (G.mid m) (G.elimBind false m) := by
  intro i j a b e1 e2 e3Impl
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [e3Impl] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold elimBind at e3Impl; rw [h1] at e3Impl; exact add_right_cancel e3Impl

structure SubringLamCondition (G : MatrixMvPolynomialMatrixZeroLocus T η) (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) : Prop where
  fderivIdentityInl : ∀ s i, ClosedAppSubAppData c i → m s (subDep c i) = m s i
  names : ∀ s, NameSpanChartKindData c (G.numMemSpan m s) (m s)

lemma SubringLamCondition.rowInjective (h : G.SubringLamCondition c m) (s : Bool) (i j : encodeBoundElim_2 T η) (a : ClosedAppSubAppData c i) (b : ClosedAppSubAppData c j)
    (e : G.evalEqUniv c m s i = G.evalEqUniv c m s j) : i = j := by
  simp only [evalEqUniv, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3Impl⟩ := e
  have hp : G.zMemRange s i.1 = G.zMemRange s j.1 := unfoldExactsEq_3 fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [numMemSpan, midIdentity_7, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold elimBind at e3Impl; rw [hp] at e3Impl; exact add_right_cancel e3Impl

lemma elimIdentity_19 {V : Type} [Zero V] (h : rangeRenaming c) (ok : G.SubringLamCondition c m) (v : encodeBoundElim_2 T η → V) (u : Bool → encodeBoundElim T η → V) :
    ((∀ s p, G.valuationBound_20 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n : F × zMod η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.valuationBound_20 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => G.valuationBound_20 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n => G.charTwo false (G.valuationBound_20 c m false) g n none)
          (fun n => G.valuationBound_20 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (n.1, fun t => G.valuationBound_20 c m true (g, n) (some (false, t))))
        (Sum.elim (G.charTwo false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, InlIdentityInlCondition (fun n : (F × zMod η) ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => G.charTwo true (G.valuationBound_20 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => G.charTwo true (G.valuationBound_20 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.charTwo true (u true) g))) ↔
    (∀ s, u s = valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) v) ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have fl : ∀ s p, G.valuationBound_20 c m s p none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ G.evalEqUniv c m s i = p := fun s p => by
    unfold MatrixMvPolynomialMatrixZeroLocus.valuationBound_20; exact iffUnfold (v := fun i => elimInProof_40 (condExacts (cond s (G.elimBind false (m false) i) i.2)
      (lead c (G.elimBind true (m true)) i))) (fun i => rfl) p
  have polynomialInProof : ∀ s i, ClosedAppSubAppData c i → G.valuationBound_20 c m s (G.evalEqUniv c m s i) =
      elimInProof_40 (condExacts (cond s (G.elimBind false (m false) i) i.2) (lead c (G.elimBind true (m true)) i)) := fun s i a => by
    unfold MatrixMvPolynomialMatrixZeroLocus.valuationBound_20; exact diteEqLeftDiteEqRightEq (fun i j a b e => ok.rowInjective s i j a b e) a
  have fr : ∀ s g n, G.charTwo s (G.valuationBound_20 c m s) g n none = 1 ↔
      ∃ i, ClosedAppSubAppData c i ∧ G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := fun s g n => by
    show G.valuationBound_20 c m s (g + G.mvPolynomialPolynomial_2 s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [addIffElimBind]
  have fs : ∀ s g n, G.valuationBound_20 c m s (g, n) none = 1 ↔
      ∃ i, ClosedAppSubAppData c i ∧ G.numMemSpan m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [evalEqUniv, Prod.mk.injEq]
  have det : ∀ s i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → G.instIntermediateFieldDist m s i = G.instIntermediateFieldDist m s j → inlSubDep c i = inlSubDep c j →
      G.elimBind s (m s) i = G.elimBind s (m s) j → i = j := fun s i j a b e1 e2 e3Impl => ok.rowInjective s i j a b <| by
    have hj : G.evalEqUniv c m s j = (G.instIntermediateFieldDist m s j + G.mvPolynomialPolynomial_2 s (G.elimBind s (m s) j), (inlSubDep c j, G.elimBind s (m s) j)) :=
      (addIffElimBind s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (addIffElimBind s i _ (inlSubDep c j, G.elimBind s (m s) j)).2 ⟨e1, by rw [e2, e3Impl]⟩
  have mvs : ∀ s, u s = valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) v ↔ (∀ i, ClosedAppSubAppData c i → u s (G.evalEqUniv c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, ClosedAppSubAppData c i ∧ G.evalEqUniv c m s i = p) → u s p = 0 := fun s =>
    valueEqZero_74 (fun i j a b e => ok.rowInjective s i j a b e)
  have tendstoGtAtTop : ∀ i, G.charTwo false (u false) (G.instIntermediateFieldDist m false i) (inlSubDep c i, G.elimBind false (m false) i) =
      u false (G.evalEqUniv c m false i) := fun i => elimBindIdentity false (u false) i
  have r1 : ∀ i, G.charTwo true (u true) (G.instIntermediateFieldDist m true i) (inlSubDep c i, G.elimBind true (m true) i) =
      u true (G.evalEqUniv c m true i) := fun i => elimBindIdentity true (u true) i
  have hB := cardFactorialIdentity (ac := ClosedAppSubAppData c) Prod.fst (fun i : encodeBoundElim_2 T η => ((0 : F), i.2))
    (fun i => (inlSubDep c i, G.elimBind false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.valuationBound_20 c m false (g, n) none)
    (ta := fun _ => encodeBound_2) (tb := fun g n => encodeBound_2 (0, fun t => G.valuationBound_20 c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show encodeBound_2 (0, fun t => G.valuationBound_20 c m false (G.evalEqUniv c m false i) (some (false, t))) = encodeBound_2 (0, i.2)
      rw [polynomialInProof false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (injectiveEncodeBound e2)).2)
  have hC := cardFactorialIdentity (ac := ClosedAppSubAppData c) (fun i => G.instIntermediateFieldDist m false i) (fun i => (inlSubDep c i, G.elimBind false (m false) i))
    (fun i => (inlSubDep c i, G.elimBind true (m true) i))
    (fa := fun g n => G.charTwo false (G.valuationBound_20 c m false) g n none) (fb := fun g n => G.valuationBound_20 c m true (g, n) none)
    (ta := fun _ => encodeBound_2) (tb := fun g n => encodeBound_2 (n.1, fun t => G.valuationBound_20 c m true (g, n) (some (false, t))))
    (va := fun g => G.charTwo false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show encodeBound_2 (inlSubDep c i, fun t => G.valuationBound_20 c m true (G.evalEqUniv c m true i) (some (false, t))) = _
      rw [polynomialInProof true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := injectiveEncodeBound e2
      exact midElimBind (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := subDepIdentity h (fun i => G.instIntermediateFieldDist m true i) (fun i => G.elimBind true (m true) i)
    (fun i => encodeBound_2 (0, G.elimBind true (m true) i))
    (fb := fun g n => G.charTwo true (G.valuationBound_20 c m true) g n none) (ta := fun _ => encodeBound_2)
    (tb := fun g n => encodeBound_2 (0, fun t => G.charTwo true (G.valuationBound_20 c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.charTwo true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [condTrueAddApplyEq, condTrueAddApplyEq, ok.fderivIdentityInl _ i a])
    (fun i a => by
      show encodeBound_2 (0, fun t => G.charTwo true (G.valuationBound_20 c m true) (G.instIntermediateFieldDist m true i) (inlSubDep c i, G.elimBind true (m true) i)
        (some (true, t))) = _
      rw [elimBindIdentity, polynomialInProof true i a]
      simp only [lead, elimInProof_40, condExacts, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 e3Impl => det true i j a b e1 e2 (congrArg Prod.snd (injectiveEncodeBound e3Impl)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have pairIdentity : ∀ i, ClosedAppSubAppData c i → u false (G.evalEqUniv c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, ClosedAppSubAppData c i → u true (G.evalEqUniv c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((tendstoGtAtTop i).trans (pairIdentity i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact pairIdentity
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (subDep_4 h a)))))
  · rintro ⟨hu, hvImpl⟩
    have E : ∀ s i, ClosedAppSubAppData c i → u s (G.evalEqUniv c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (tendstoGtAtTop i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((hvImpl i a).trans ((E true _ (subDep_4 h a)).symm.trans (r1 _).symm)))

end MatrixMvPolynomialMatrixZeroLocus

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
