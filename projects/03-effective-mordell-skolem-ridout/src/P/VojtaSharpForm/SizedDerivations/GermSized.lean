module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.SizedCommutatorApplyTheory

theorem dimEqOne (a : ℕ) : dimInProof a 0 = 1 := by simp [dimInProof]

theorem dimIdentity_5 (a k : ℕ) : dimInProof a (k + 1) = 1000 * (a + 1) * dimInProof a k := by
  simp only [dimInProof, pow_succ']

theorem oneLeLog_3 (a k : ℕ) : 1 ≤ dimInProof a k := Nat.one_le_pow _ _ (by omega)

theorem dimPos (a k : ℕ) : 0 < dimInProof a k := oneLeLog_3 a k

theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem dimBound_10 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : dimInProof a k ≤ dimInProof a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem dimBound_8 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : dimInProof a k ≤ dimInProof a' k' :=
  (dimBound_10 k ha).trans (dimBound_2 a' hk)

theorem dimIdentity_6 (a j k : ℕ) : dimInProof a (j + k) = dimInProof a j * dimInProof a k := pow_add _ _ _

theorem kLeDim (a k : ℕ) : k ≤ dimInProof a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem aLeDim {a k : ℕ} (hk : 1 ≤ k) : a ≤ dimInProof a k := by
  have h1 : a ≤ dimInProof a 1 := by simp only [dimInProof, pow_one]; omega
  exact h1.trans (dimBound_2 a hk)

theorem dimBound_12 (a j k : ℕ) : dimInProof a j + dimInProof a k ≤ dimInProof a (max j k + 1) := by
  have hj := dimBound_2 a (le_max_left j k)
  have hk := dimBound_2 a (le_max_right j k)
  rw [dimIdentity_5]
  have : 2 * dimInProof a (max j k) ≤ 1000 * (a + 1) * dimInProof a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizeBound_4 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem sizedInProof (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') (h : SizedImpl X L y f) : SizedImpl X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (sizeBound_2 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left ecInProof_2 _).trans (Nat.pow_le_pow_right (hX.trans ecInProof_2) (sizeBound_2 hL))

theorem sizedMvPolynomial (hX : 1 ≤ X) : SizedImpl X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (sizeBound_4 L)
  · classical
    simp [Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem sizedInProof_26 (hX : 2 ≤ X) : SizedImpl X L y (1 : K) := by
  classical
  have hNeInProof : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (sizeBound_4 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair hNeInProof]
          simp [coeff_X, coeff_one, hNeInProof, hNeInProof.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := sizeBound_4 L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem coeffConditionIdentity (hX : 1 ≤ X) : 𝒢.CoeffEvalCondition X L 0 := ⟨𝒢.z.A.zero_mem, sizedMvPolynomial hX⟩

theorem matrixEqOne_12 (hX : 2 ≤ X) : 𝒢.CoeffEvalCondition X L 1 := ⟨𝒢.z.A.one_mem, sizedInProof_26 hX⟩

theorem sizedInProof_2 (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.CoeffEvalCondition X L f) : 𝒢.CoeffEvalCondition X' L' f :=
  ⟨h.1, sizedInProof hX ecInProof_2 hL h.2⟩

theorem sizedInProof_5 (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.LeadInlCarrier X L v) : 𝒢.LeadInlCarrier X' L' v :=
  ⟨h.1, fun b i => sizedInProof_2 hX ecInProof_2 hL (h.2 b i)⟩

theorem arithmeticInProof_89 {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.LeadInlCarrier X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.LeadInlCarrier X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem lenInProof_2 (hX : 1 ≤ X) (ha : a ≤ a') (ecInProof_2 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.FieldIdentitySubmatrixCondition a X L f) : 𝒢.FieldIdentitySubmatrixCondition a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨sizedInProof_2 hX ecInProof_2 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem monotoneGtPow_3 {𝒢 : Germ ℚ} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.GenElimCondition a X L J f) : 𝒢.GenElimCondition a X' L' J f :=
  ⟨lenInProof_2 hX le_rfl ecInProof_2 hL h.1, h.2⟩

theorem mulLeMulOfNonnegRight_9 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (hJImpl : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.GenElimCondition a X L J f) : 𝒢.GenElimCondition a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJImpl)⟩

section Laws
variable [CharZero F]

theorem dEqZero (hR : CharZeroGermCondition) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem dIdentity_14 (hR : CharZeroGermCondition) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (dEqZero hR 𝒢 _ fun i => by simp [h i])

theorem valueEqZero_960 (hR : CharZeroGermCondition) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  dEqZero hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem arithmeticInProof_352 (hR : CharZeroGermCondition) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.CoeffEvalCondition X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem lawsInProof (hR : CharZeroGermCondition) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.LeadInlCarrier X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
