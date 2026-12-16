module

public import P.Framework.GaussianModelRealization.FlatEvaluations.TellIteEqLeft

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

variable (F : Flat) {q : ℕ}

abbrev CMFieldPropertiesLogCastSuccFinSum (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem logIdentity_56 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

open Classical in
def recElim (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : mvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  hFinitePlaceIdentity := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  finsuppStrictBound := c

variable {n : Fin q → ℕ}

def recElim_3 (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : CMFieldPropertiesLogCastSuccFinSum n) : ∀ l, (recElim n p₀ p c).X l :=
  Option.rec ω ω

theorem recElim_2 (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HaveIPropDecidableCondition_2 (recElim n p₀ p c) (recElim_3 p₀ p c) := by
  refine notNotInProof (fun ω => by simp [recElim, recElim_3]) fun ω z h => ?_
  simp only [recElim] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem recElimEqC (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (x) : (recElim n p₀ p c).supportLeUniv x = c := by
  simp [mvPolynomialMatrix.supportLeUniv, recElim]

private theorem leAntisymmEq_5 {S : Type} [Fintype S] {μ : S → ℚ} {a b : kroneckerMapTraceEnd} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : HaveIPropDecidableCondition a μ φ) (hb : HaveIPropDecidableCondition b μ ψ)
    (hab : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) (hba : ∀ v, LabCondition a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.supportLeUniv (φ s) = b.supportLeUniv (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.sumLeCard hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.sumLeCard ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem valueEqZero_773 {a : kroneckerMapTraceEnd} (hw : ∀ v x, a.wt v x = 0) (h0 : a.finsuppStrictBound = 0) (x) : a.supportLeUniv x = 0 := by
  simp [kroneckerMapTraceEnd.supportLeUniv, hw, h0]

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def sumEqSubmodule (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : kroneckerMapTraceEnd where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : CMFieldPropertiesLogCastSuccFinSum n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  finsuppStrictBound := 0

theorem tailGt_4 (y : Fin q → U → EuclideanPlane) :
    HaveIPropDecidableCondition (sumEqSubmodule n y) (fun _ : CMFieldPropertiesLogCastSuccFinSum n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem valueEqZero_652 (y : Fin q → U → EuclideanPlane) (x) : (sumEqSubmodule n y).supportLeUniv x = 0 := by
  simp [kroneckerMapTraceEnd.supportLeUniv, sumEqSubmodule]

theorem expIdentity_40 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlane) (G : ℝ) :
    (kroneckerMapTraceEnd.mvPolynomialIdentity M y).ex F G = Real.exp (Vleft y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (kroneckerMapTraceEnd.mvPolynomialIdentity M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [kroneckerMapTraceEnd.mvPolynomialIdentity] at this
    exact one_ne_zero this
  rw [kroneckerMapTraceEnd.expIdentity_20 F G hT, kroneckerMapTraceEnd.zModEqVleft]

theorem oneIdentity_181 (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (sumEqSubmodule n y).ex F G = 1 := by
  have hb := (mGt Unit fun _ : Unit => (0 : EuclideanPlane)).reindexImpl (Equiv.ofUnique (CMFieldPropertiesLogCastSuccFinSum n) Unit)
  rw [leAntisymmEq_5 F (tailGt_4 y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (valueEqZero_773 (fun _ _ => rfl) rfl _).trans (valueEqZero_773 (fun _ _ => rfl) rfl _).symm) hG,
    expIdentity_40]
  simp

theorem tailIdentity_3 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlane) {G : ℝ}
    (hG : 0 < G) : (sumEqSubmodule n y).ex F G =
      (kroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n 0)) (y 0)).ex F G * (sumEqSubmodule (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (mGt (Fin (n 0)) (y 0)).mul (tailGt_4 (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (tailGt_4 (n := n) y).reindexImpl (Fin.consEquiv fun r => Fin (n r))
  rw [← kroneckerMapTraceEnd.mulIdentity_46, leAntisymmEq_5 F ha hb ?_ ?_ (fun _ => (valueEqZero_773 (fun _ _ => rfl) rfl _).trans
    (valueEqZero_773 (by rintro (v | v) x <;> rfl) (by simp [kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.mvPolynomialIdentity, sumEqSubmodule]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem expIdentity_113 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (sumEqSubmodule n y).ex F G = Real.exp ((∑ r, Vleft (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [oneIdentity_181 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [tailIdentity_3 F n y hG, expIdentity_40, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem recElimEqExp (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q → EuclideanPlane) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (evalEqZero s (recElim n p₀' p' c') (recElim n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (Vleft ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := recGt_4 s (recElim_2 (n := n) p₀' p' c') (recElim_2 p₀ p c)
  have hb := (tailGt_4 (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)))
  rw [leAntisymmEq_5 F ha hb ?_ ?_ ?_ hG, kroneckerMapTraceEnd.expIdentity_8, expIdentity_113 F hn _ hG, logIdentity_56 hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [recEqLog, recElimEqC, recElimEqC]
    simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.up, sumEqSubmodule]

theorem adjoinIdentityBound_9 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : EuclideanPlane) (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity s (fun k => recElim n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => recElim n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (adjoinIdentity s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (adjoinIdentity s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := adjoinIdentity s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m
  let P' := adjoinIdentity s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m
  convert kroneckerMapTraceEnd.addLePow_11 F P P.y P'.y P.wt P'.wt P.finsuppStrictBound P'.finsuppStrictBound hθ hG using 3
  · simp only [P, P', adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.leftInvSourceEq]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, mvPolynomialMatrix.detEqFromCols, recElim, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [mvPolynomialMatrix.detEqFromCols]
      ring
  · rfl
  · rfl

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
