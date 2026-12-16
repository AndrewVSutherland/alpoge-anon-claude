import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

lemma powBoundInProof_1109 (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma powBoundInProof_1421 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := powBoundInProof_1109 δ hδ

lemma powBoundInProof_1201 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (powBoundInProof_1421 δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma powBoundInProof_1530 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (powBoundInProof_1201 δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def submoduleInProof_22 {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomialCarrier_2) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → TotalDegreeCondition_2 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def LamMatrixCondition (z A matrixInProof_20 : ℕ) (lam mu m : Fin 10 → MvPolynomialCarrier_2) : Prop :=
  (∀ i, l1InProof_2 (lam i) ≤ A ∧ l1InProof_2 (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ matrixInProof_20

lemma submoduleLam_4 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvPolynomialCarrier_2} (h : LamAevalCondition x z δ ξ lam mu m) : submoduleInProof_22 x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, hi2Impl⟩, hx, hT, hvImpl⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, hi2Impl, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (hvImpl j hj).1, (hvImpl j hj).2⟩⟩

lemma lamInProof_75 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvPolynomialCarrier_2} (h : submoduleInProof_22 x z δ ξ lam mu m) (hn : LamMatrixCondition z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    LamAevalCondition x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, hi2Impl, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, hi2Impl⟩, hx,
    fun j iooCarrier_5 => ⟨(hj j iooCarrier_5).1, (hj j iooCarrier_5).2.1, hn.2 j iooCarrier_5⟩,
    fun j iooCarrier_5 => ⟨(hj j iooCarrier_5).2.2.1, (hj j iooCarrier_5).2.2.2⟩⟩

lemma bindIdentity_13 (h1b : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (mvPolynomialInProof_72 j c) (mvPolynomialDvdAeval j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma bindIdentity_14 (h1b : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (mvPolynomialDvdAeval j c) (mvPolynomialInProof_72 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aevalIdentity_565 {F : Type} [Field F] (h1b : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomialCarrier_2) :
    aeval (aevalMvPolynomial_7 j c ξ) (bind₁ (mvPolynomialDvdAeval j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (aevalMvPolynomial_7 j c ξ) (mvPolynomialDvdAeval j c i)) = ξ := by
    funext i
    have e1 : aeval (aevalMvPolynomial_7 j c ξ) (mvPolynomialDvdAeval j c i) = aeval ξ (bind₁ (mvPolynomialInProof_72 j c) (mvPolynomialDvdAeval j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, bindIdentity_13 h1b j c b hb i, aeval_X]
  rw [e]

lemma bindIsHomogeneous_6 (f : Fin 10 → MvPolynomialCarrier_2) (hf : ∀ i, (f i).IsHomogeneous 1) (P : MvPolynomialCarrier_2) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma isHomogeneousInProof_87 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (mvPolynomialDvdAeval j c i).IsHomogeneous 1 := by
  unfold mvPolynomialDvdAeval
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma mvPolynomialIsHomogeneous_80 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (mvPolynomialInProof_72 j c i).IsHomogeneous 1 := by
  unfold mvPolynomialInProof_72
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma submoduleBind_2 {F : Type} [Field F] (h1b : MvPolynomialBindCondition) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvPolynomialCarrier_2} (h : submoduleInProof_22 x z δ ξ lam mu m) (j0Impl : Fin 10) (hj0 : j0Impl.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    submoduleInProof_22 x z δ (aevalMvPolynomial_7 j0Impl c ξ) (bindInProof_3 j0Impl c lam) (bindMvPolynomial_2 j0Impl c mu) (bindInProof_3 j0Impl c m) := by
  obtain ⟨hz, hh, hi1, hi2Impl, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨bindIsHomogeneous_6 _ (isHomogeneousInProof_87 j0Impl c) _ (hh i).1,
    bindIsHomogeneous_6 _ (fun k => (hh k).2) _ (mvPolynomialIsHomogeneous_80 j0Impl c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [bindMvPolynomial_2]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (bindInProof_3 j0Impl c lam) (mu k)) = mvPolynomialDvdAeval j0Impl c := by
      funext k
      show bind₁ (fun i' => bind₁ (mvPolynomialDvdAeval j0Impl c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, bindIdentity_14 h1b j0Impl c b hb i]
  · intro i
    simp only [bindInProof_3]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (bindMvPolynomial_2 j0Impl c mu) (mvPolynomialDvdAeval j0Impl c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (mvPolynomialInProof_72 j0Impl c i')) (mvPolynomialDvdAeval j0Impl c k) = mu k
      rw [← bind₁_bind₁, bindIdentity_13 h1b j0Impl c b hb k, bind₁_X_right]
    rw [e, hi2Impl i]
  · intro i
    simp only [bindInProof_3]
    rw [aevalIdentity_565 h1b j0Impl c b hb, hx i]
  · intro j iooCarrier_5
    obtain ⟨hL, hd, h0, hp⟩ := hj j iooCarrier_5
    have hlt : j0Impl < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 j0Impl c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [bindInProof_3]; rw [E.1]; exact hL.2
    · simp only [bindInProof_3]; rw [E.1]; exact hd
    · simp only [bindInProof_3]; rw [aevalIdentity_565 h1b j0Impl c b hb, h0]
    · simp only [bindInProof_3]; rw [(E.2.2.2.2.2.2 j hlt).2, aevalIdentity_565 h1b j0Impl c b hb]; exact hp

lemma oneIdentity_351 (i : Fin 10) : l1InProof_2 (X i : MvPolynomialCarrier_2) = 1 := by
  have := IsogenyEstimates.G.MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2 (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma matrixBind_2 {F : Type} [Field F] (h1b : MvPolynomialBindCondition) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvPolynomialCarrier_2} (h : submoduleInProof_22 x z δ ξ lam mu m) (A matrixInProof_20 : ℕ) (hA : 1 ≤ A)
    (hn : LamMatrixCondition z A matrixInProof_20 lam mu m) (j0Impl : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    LamMatrixCondition z (A * (b + 1)) (matrixInProof_20 * (b + 1) ^ δ) (bindInProof_3 j0Impl c lam) (bindMvPolynomial_2 j0Impl c mu) (bindInProof_3 j0Impl c m) := by
  obtain ⟨hz, hh, hi1, hi2Impl, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j iooCarrier_5 => ?_⟩
  · simp only [bindInProof_3]
    have E := (h1b 10 j0Impl c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [bindMvPolynomial_2]
    have E := (IsogenyEstimates.G.lamBind (Fin 10) (Fin 10) (mvPolynomialInProof_72 j0Impl c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : l1InProof_2 (mvPolynomialInProof_72 j0Impl c i) ≤ b + 1 := by
      have E2 := (h1b 10 j0Impl c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, oneIdentity_351, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have hdegImpl : A ^ (mvPolynomialInProof_72 j0Impl c i).totalDegree ≤ A := by
      calc A ^ (mvPolynomialInProof_72 j0Impl c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (mvPolynomialIsHomogeneous_80 j0Impl c i).totalDegree_le
        _ = A := pow_one _
    calc l1InProof_2 (mvPolynomialInProof_72 j0Impl c i) * A ^ (mvPolynomialInProof_72 j0Impl c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs hdegImpl
      _ = A * (b + 1) := mul_comm _ _
  · simp only [bindInProof_3]
    have E := (h1b 10 j0Impl c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j iooCarrier_5) (Nat.pow_le_pow_right (by omega) (hj j iooCarrier_5).2.1)

lemma monoBound {z A matrixInProof_20 A' monoBoundMatrix : ℕ} {lam mu m : Fin 10 → MvPolynomialCarrier_2} (h : LamMatrixCondition z A matrixInProof_20 lam mu m)
    (hA : A ≤ A') (hB : matrixInProof_20 ≤ monoBoundMatrix) : LamMatrixCondition z A' monoBoundMatrix lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end IsogenyEstimates.X.MaxSynthPendingDepthLtDefTheory

namespace IsogenyEstimates.X

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

theorem lamSubmoduleLam (h1b : MvPolynomialBindCondition) : encodeBoundElim := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm j1Impl j2Impl c1 c2 hj1 hj2 hc1 hc2Impl
  have hpre := MaxSynthPendingDepthLtDefTheory.submoduleLam_4 hS
  have hn0Impl : MaxSynthPendingDepthLtDefTheory.LamMatrixCondition z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hpre1 := MaxSynthPendingDepthLtDefTheory.submoduleBind_2 h1b hpre j1Impl hj1 c1 _ hc1
  have hn1 := MaxSynthPendingDepthLtDefTheory.matrixBind_2 h1b hpre _ _ hA hn0Impl j1Impl c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpre2 := MaxSynthPendingDepthLtDefTheory.submoduleBind_2 h1b hpre1 j2Impl hj2 c2 _ hc2Impl
  have hn2 := MaxSynthPendingDepthLtDefTheory.matrixBind_2 h1b hpre1 _ _ hA1 hn1 j2Impl c2 _ hc2Impl
  have boundedDegreeRename_2 := MaxSynthPendingDepthLtDefTheory.powBoundInProof_1201 δ hδ
  have fromBlocksIdentity := MaxSynthPendingDepthLtDefTheory.powBoundInProof_1530 δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨MaxSynthPendingDepthLtDefTheory.lamInProof_75 hpre1 (MaxSynthPendingDepthLtDefTheory.monoBound hn1 ?_ ?_),
    MaxSynthPendingDepthLtDefTheory.lamInProof_75 hpre2 (MaxSynthPendingDepthLtDefTheory.monoBound hn2 ?_ ?_)⟩
  · refine le_trans ?_ fromBlocksIdentity
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ boundedDegreeRename_2
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) fromBlocksIdentity; ring
  · refine le_trans (le_of_eq ?_) boundedDegreeRename_2; ring

end IsogenyEstimates.X
