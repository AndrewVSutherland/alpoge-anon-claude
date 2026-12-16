module
public import P.Framework.DyadicCycleBound.SortingByKeys.Shift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def SubmoduleCondition (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → normedFieldEqNorm (fun t => c o (some t)) < B

lemma SubmoduleCondition.rangeEqD {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : SubmoduleCondition B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : PlaceCondition_4 Ψ) : SubmoduleCondition B (rangeEqD Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := existsPlace ho
  rw [placeEq_2 hΨ c e] at ho ⊢
  exact h o' ho

lemma distBoundIdentity_12 (σ : J ≃ J) (p : J → Prop) : distBound_5 (fun s => p (σ s)) = distBound_5 p := by
  unfold distBound_5
  exact Finset.card_equiv σ (by simp)

lemma distBoundIdentity_20 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, distBound_5 (fun a => p (g, a)) = distBound_5 p := by
  simp only [distBound_5, Finset.card_filter, Fintype.sum_prod_type]

def arithmeticActionInProof_13 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticActionImpl (valuationLeOne b s.1)

lemma distBoundEqArithmeticAction {π : ℕ} {γ : Fin b → F} (h : normedFieldEqNorm γ < B) :
    π ≤ distBound_5 fun s : Fin B × Fin π => arithmeticActionInProof_13 b s = arithmeticActionImpl γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | arithmeticActionInProof_13 b s = arithmeticActionImpl γ}) (fun p => ((⟨normedFieldEqNorm γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg arithmeticActionImpl (aIdentity_2 rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [distBound_5] using this

lemma injectiveArithmeticAction {γ γ' : Fin b → F} (h : arithmeticActionImpl γ = arithmeticActionImpl γ') : γ = γ' := by
  funext t
  simpa [arithmeticActionImpl] using congrFun h (some t)

section
variable {ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def inlBound (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → zMod T) (c : zMod T × J → Option (Fin b) → F) :
    zMod T × J → Option (zMod T × (J ⊕ J')) :=
  addGtCard d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma noneDistinct {k : zMod T → J → Option (Fin b) → F} {c : zMod T × J → Option (Fin b) → F}
    {φ : zMod T → J → Option (J ⊕ J')} (h : ∀ g, MatrixAlgCondition (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → zMod T)
    (o : zMod T × J) (e : c o none = 1) : addGtCard d φ o ≠ none := by
  simpa [addGtCard] using (h o.1).total o.2 e

lemma inlBoundNeDistBound (h1 : ∀ k c, DistBoundArithmeticActionCondition B q k c → ValuationCondition k c) (h2 : ∀ k c, ValuationCondition k c → MatrixAlgCondition k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, SCondition e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → zMod T)
    {c : zMod T × J → Option (Fin b) → F} (hc : SubmoduleCondition B c) :
    (∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ PlaceCondition_4 (inlBound φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → inlBound φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * distBound_5 (fun s => rangeEqD (inlBound φ σ (shift e m ι) c) c (g, s) = arithmeticActionImpl γ) ≤
      ∑ j ∈ range m, distBound_5 (fun a => c (g - ι j, a) = arithmeticActionImpl γ) + m * m := by
  have hg : ∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [distBoundIdentity_12 (σ fun a => c (g, a)) (fun a => c (g, a) = arithmeticActionImpl γ)]; omega⟩
  have algebraMapInProof_147 := fun g => h2 _ _ (hg g)
  refine ⟨hg, PlaceCondition_4.addGtCard fun g => (algebraMapInProof_147 g).inj, fun o => noneDistinct algebraMapInProof_147 _ o, fun γ g => ?_⟩
  have := distBoundLeRange e hm ι c _ _ algebraMapInProof_147 (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => distBoundIdentity_12 (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = arithmeticActionImpl γ)] at this
end

abbrev PostCarrier (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem aevalIdentity_8 {c₁ : ℕ} (hM : SubalgebraCondition_6 c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (ValuationCondition : (zMod T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (zMod T × Fin B × Fin π → Option (Fin b) → F) → zMod T × Fin B × Fin π →
        Option (zMod T × PostCarrier (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : zMod T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, normedFieldEqNorm (k o) < B) → ValuationCondition (fun o => arithmeticActionImpl (k o)) ∧ PlaceCondition_4 (Ψ fun o => arithmeticActionImpl (k o)) ∧
          (∀ o, Ψ (fun o => arithmeticActionImpl (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arithmeticActionImpl (k o)) o = some (g, .inl (.inl (.inl s))) → normedFieldEqNorm (k o) = s.1) ∧
      ValuationConditionInlCondition (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) ValuationCondition Ψ := by
  obtain ⟨c₀, hc₀⟩ := dataAt hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB hBBound_6 hbT hKaehlerDifferential numberFieldHouse_2 => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have realInProof_60 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) hKaehlerDifferential
  have hcoordEach_2 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, ValuationCondition, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using realInProof_60) (by simpa using numberFieldHouse_2) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, hSortEqMvPolynomial⟩ := existsSConditionSubmodule (C := Option (Fin b)) e (T := T) (hn ▸ numberFieldHouse_2) (by simpa using hbT)
  obtain ⟨ι₁, ι₂, hι⟩ := iIdentity_2 (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted hSortEqMvPolynomial).addGtCard (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → zMod T))
  have hB' := ((hst.sorted hSortEqMvPolynomial).addGtCard (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → zMod T))
  have hC := (hst.isLocalRingIdentity (arithmeticActionInProof_13 (π := π) b)).addGtCard (0 : _ ⊕ J' → zMod T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.aevalIdentity_5 (hB'.aevalIdentity_5 hC)).mono ?_⟩
  · intro k hcnt hk
    set c0 : zMod T × (Fin B × Fin π) → Option (Fin b) → F := fun o => arithmeticActionImpl (k o) with hc0
    have hL0Impl : SubmoduleCondition B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := inlBoundNeDistBound h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ hL0Impl
    have hL1Impl := hL0Impl.rangeEqD p1
    obtain ⟨g2, p2, t2, n2Impl⟩ := inlBoundNeDistBound h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ hL1Impl
    have hL2 := hL1Impl.rangeEqD p2
    set c1 := rangeEqD (inlBound φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := rangeEqD (inlBound φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with hc2Impl
    have h8Impl : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have continuousLinearMapInProof : ∀ g, ValuationCondition (arithmeticActionInProof_13 b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, distBound_5 (fun a => c0 (g, a) = arithmeticActionImpl γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [distBoundIdentity_20 (fun o => c0 o = arithmeticActionImpl γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (hcnt ⟨normedFieldEqNorm γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg normedFieldEqNorm (injectiveArithmeticAction h)
      have h9Impl := addBound_162 (by positivity) (by positivity) ι₁ ι₂ hι (fun g => distBound_5 fun a => c0 (g, a) = arithmeticActionImpl γ)
        (fun g => distBound_5 fun a => c1 (g, a) = arithmeticActionImpl γ) (fun g => distBound_5 fun a => c2 (g, a) = arithmeticActionImpl γ) hsum (fun g => n1 γ g)
        (fun g => n2Impl γ g) g
      have hP := distBoundEqArithmeticAction (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have k1Impl := Nat.mul_le_mul_left q h9Impl
      have k2Impl := Nat.mul_le_mul_left q hP
      have k3 := Nat.mul_le_mul_left q h8Impl
      have k4 : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (k1Impl.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add k2Impl ((k3.trans k4).trans hKaehlerDifferential))
    have hM3 := fun g => h2 _ _ (continuousLinearMapInProof g)
    refine ⟨⟨g1, g2, continuousLinearMapInProof⟩, PlaceCondition_4.aevalIdentity_5 p1 (PlaceCondition_4.aevalIdentity_5 p2 (PlaceCondition_4.addGtCard fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine aevalIdentityNeNone (t1 o rfl) fun p hp => aevalIdentityNeNone (t2 p ?_) fun p' hp' => noneDistinct hM3 0 p' ?_
      · rw [hc1, placeEq_2 p1 c0 hp]; rfl
      · rw [hc2Impl, placeEq_2 p2 c1 hp', hc1, placeEq_2 p1 c0 hp]; rfl
    · rw [aevalIdentityIffBind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [aevalIdentityIffBind, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [latticeEqPeriodPair] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = arithmeticActionInProof_13 b s at hk'
      rw [hc2Impl, placeEq_2 p2 c1 hp', hc1, placeEq_2 p1 c0 hp] at hk'
      rw [injectiveArithmeticAction hk', kIdentity (s.1.isLt.trans_le hBBound_6)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have k1Impl : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have k2Impl : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have k3 : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at k1Impl k2Impl k3 ⊢
    generalize (T + 1) ^ 4 = Y at k1Impl k2Impl k3 ⊢
    generalize (T + 1) ^ 3 = Z at k1Impl k2Impl k3 ⊢
    generalize q ^ 2 = Q at k1Impl k2Impl k3 ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
