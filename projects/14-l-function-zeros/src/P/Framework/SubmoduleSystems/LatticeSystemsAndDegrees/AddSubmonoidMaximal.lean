module

public import Mathlib

@[expose] public section

namespace ArithmeticProofFramework.AddSubmonoidNsmulMemTheory

variable {V : Type*} [AddCommGroup V]

def AddSubmonoidCondition_3 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem AddSubmonoidCondition_3.indepNotMem {S : AddSubmonoid (V × ℝ)} (hS : AddSubmonoidCondition_3 S) :
    ∃ M, S ≤ M ∧ Maximal AddSubmonoidCondition_3 M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | AddSubmonoidCondition_3 M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem addIdentity_372 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ AddSubmonoidCondition_3 (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [AddSubmonoidCondition_3, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem xMembership_27 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := addIdentity_372 hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := addIdentity_372 hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have hk1Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2Impl : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos hk2Impl hε, mul_pos hk1Impl hε']

theorem AddSubmonoidCondition_3.addNonpos {M : AddSubmonoid (V × ℝ)} (hM : AddSubmonoidCondition_3 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : AddSubmonoidCondition_3 M) (hallImpl : ∀ v, ∃ t, (v, t) ∈ M)
include hM hallImpl

theorem eRealLeTop {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := hallImpl (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.addNonpos hs ht']⟩ h

omit hM in
theorem topLeR {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := hallImpl v
  obtain ⟨b, hb⟩ := hallImpl w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem topBound_16 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  topLeR hallImpl fun _ _ ht ht' => eRealLeTop hM hallImpl (add_mem ht ht')

end Top

theorem topIdentity_43 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M)
    (hallImpl : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    topLeR hallImpl fun _ _ ht ht' => hM.1.addNonpos ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases xMembership_27 hM (v, t) with h | h
  · linarith [eRealLeTop hM.1 hallImpl h]
  · linarith [eRealLeTop hM.1 hallImpl (show (-v, -t) ∈ M from h)]

theorem AddSubmonoidCondition_3.existsLogLogPos {S : AddSubmonoid (V × ℝ)} (hS : AddSubmonoidCondition_3 S)
    (hallImpl : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.indepNotMem
  have hAlgebraMapEqBy_5 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (hallImpl v).imp fun _ h => hSM h
  have haddImpl : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := topBound_16 hM.1 hAlgebraMapEqBy_5 v w
    have h2 := topBound_16 hM.1 hAlgebraMapEqBy_5 (-v) (-w)
    rw [← neg_add, topIdentity_43 hM hAlgebraMapEqBy_5, topIdentity_43 hM hAlgebraMapEqBy_5, topIdentity_43 hM hAlgebraMapEqBy_5] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) haddImpl, fun v t h => eRealLeTop hM.1 hAlgebraMapEqBy_5 (hSM h)⟩

end ArithmeticProofFramework.AddSubmonoidNsmulMemTheory
