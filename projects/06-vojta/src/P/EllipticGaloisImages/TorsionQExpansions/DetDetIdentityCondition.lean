module
public import Mathlib

@[expose] public section

namespace Corollaries.GenElimCondition

open Matrix UpperHalfPlane
open scoped MatrixGroups

structure CharZeroCondition_2 (p : ℕ) : Prop where
  one_lt : 1 < p
  pos : 0 < p
  ne_zero : p ≠ 0
  ne_one : p ≠ 1
  one_le : 1 ≤ p
  two_le : 2 ≤ p

theorem outInProof (p : ℕ) [h : Fact (1 < p)] : CharZeroCondition_2 p := by
  have := h.out
  constructor <;> omega

noncomputable def subringInProof_6 (p : ℕ) [Fact (1 < p)] : Subring ℂ :=
  Subring.closure {(ZMod.stdAddChar (1 : ZMod p) : ℂ)}

def divisorsCard_2 (p : ℕ) : ℝ := (p.divisors.card : ℝ) ^ 4

def DetDetIdentityCondition {p : ℕ} (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∀ U ∈ μ, ∀ V ∈ μ, U ≠ V → ∀ x, U *ᵥ x = V *ᵥ x → (6 : ZMod p) • x = 0

variable {p : ℕ}

theorem oneLeDivisorsCard (hp : 0 < p) : 1 ≤ divisorsCard_2 p ∧ divisorsCard_2 p ≤ (p : ℝ) ^ 4 := by
  unfold divisorsCard_2
  have h1 : 1 ≤ p.divisors.card := Finset.card_pos.2 ⟨p, Nat.mem_divisors_self p hp.ne'⟩
  have h2 : p.divisors.card ≤ p := Nat.card_divisors_le_self p
  constructor
  · have : (1 : ℝ) ≤ p.divisors.card := by exact_mod_cast h1
    exact one_le_pow₀ this
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 4

theorem isUnitZMod_10 {l : ℕ} (hl : l.Prime) (hlpImpl : ¬ l ∣ p) : IsUnit (l : ZMod p) := by
  have hc : Nat.Coprime l p := (Nat.Prime.coprime_iff_not_dvd hl).2 hlpImpl
  exact (ZMod.isUnit_iff_coprime l p).2 hc

theorem valueNeZero_388 {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : IsUnit M.det)
    {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) : M *ᵥ v ≠ 0 := by
  intro h
  apply hvImpl
  have h2 : M⁻¹ *ᵥ (M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  rw [← h2, h, Matrix.mulVec_zero]

theorem kEqZero_4 {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : IsUnit ψ.det)
    {k : ZMod p} (i : Fin 2) (h : (k * ψ i 0 = 0 ∧ k * ψ i 1 = 0) ∨ (k * ψ 0 i = 0 ∧ k * ψ 1 i = 0)) :
    k = 0 := by
  have hdetImpl := Matrix.det_fin_two ψ
  have hz : k * ψ.det = 0 := by
    rw [hdetImpl]
    fin_cases i <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.zero_eta, Fin.mk_one] at h1 h2
    · linear_combination ψ 1 1 * h1 - ψ 1 0 * h2
    · linear_combination ψ 1 1 * h1 - ψ 0 1 * h2
    · linear_combination ψ 0 0 * h2 - ψ 0 1 * h1
    · linear_combination ψ 0 0 * h2 - ψ 1 0 * h1
  exact hψ.mul_left_eq_zero.1 hz

private lemma mEqN_14 {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, M *ᵥ a = N *ᵥ a) :
    M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

private lemma addIdentity_1260 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (x y : R) (i : Fin 2) :
    (A *ᵥ ![x, y]) i = A i 0 * x + A i 1 * y := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mIdentity_45 {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  by_cases hD : ∀ a, M *ᵥ a = M' *ᵥ a
  · exact Or.inl (mEqN_14 hD)
  · right
    simp only [not_forall] at hD
    obtain ⟨a, ha⟩ := hD
    have hna : M *ᵥ a = -(M' *ᵥ a) := (h a).resolve_left ha
    apply mEqN_14
    intro b
    rw [Matrix.neg_mulVec]
    by_contra hb
    have hb' : M *ᵥ b = M' *ᵥ b := (h b).resolve_right hb
    rcases h (a + b) with hab | hab <;> simp only [Matrix.mulVec_add] at hab
    · rw [hb'] at hab
      exact ha (add_right_cancel hab)
    · rw [hna, neg_add] at hab
      exact hb (add_left_cancel hab)

private lemma nEqU (hp : 37 ≤ p) {μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hμ : DetDetIdentityCondition μ) {N U : Matrix (Fin 2) (Fin 2) (ZMod p)} (hU : U ∈ μ)
    (hN : ∀ b, ∃ V ∈ μ, N *ᵥ b = V *ᵥ b) {k k' : ℕ} (hkkImpl : k < k') (hk' : k' < 7)
    (h1 : N *ᵥ ![1, (k : ZMod p)] = U *ᵥ ![1, (k : ZMod p)])
    (h2 : N *ᵥ ![1, (k' : ZMod p)] = U *ᵥ ![1, (k' : ZMod p)]) : N = U := by
  have e1 : ∀ i, N i 0 + N i 1 * k = U i 0 + U i 1 * k := fun i => by
    simpa [addIdentity_1260] using congrFun h1 i
  have e2 : ∀ i, N i 0 + N i 1 * k' = U i 0 + U i 1 * k' := fun i => by
    simpa [addIdentity_1260] using congrFun h2 i
  obtain ⟨V, hV, he⟩ := hN ![0, 1]
  have e3Impl : ∀ i, N i 1 = V i 1 := fun i => by simpa [addIdentity_1260] using congrFun he i
  have hUV : U = V := by
    by_contra hNeInProof
    have h6Impl := hμ U hU V hV hNeInProof ![0, (k' : ZMod p) - k] (by
      ext i
      rw [addIdentity_1260, addIdentity_1260]
      linear_combination (e1 i) - (e2 i) + ((k' : ZMod p) - k) * (e3Impl i))
    have hMulLeOne_2 := congrFun h6Impl 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hMulLeOne_2
    have hc : ((6 * (k' - k) : ℕ) : ZMod p) = 0 := by
      push_cast [Nat.cast_sub hkkImpl.le]
      exact hMulLeOne_2
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 hc
    have := Nat.le_of_dvd (by omega) hd
    omega
  subst hUV
  ext i j
  fin_cases j
  · simp only [Fin.zero_eta]
    linear_combination (e1 i) - (k : ZMod p) * (e3Impl i)
  · exact e3Impl i

theorem mEqMul_3 (hp : 37 ≤ p) {μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hc : μ.card ≤ 6) (hμ : DetDetIdentityCondition μ) {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hM' : IsUnit M'.det) (h : ∀ a, ∃ U ∈ μ, M *ᵥ a = U *ᵥ (M' *ᵥ a)) : ∃ U ∈ μ, M = U * M' := by
  classical
  set N := M * M'⁻¹ with hXIdentity_2
  have hN : ∀ b, ∃ U ∈ μ, N *ᵥ b = U *ᵥ b := by
    intro b
    obtain ⟨U, hU, hb⟩ := h (M'⁻¹ *ᵥ b)
    refine ⟨U, hU, ?_⟩
    have e : M' *ᵥ (M'⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM', Matrix.one_mulVec]
    rw [e] at hb
    rw [hXIdentity_2, ← Matrix.mulVec_mulVec, hb]
  have hMN : M = N * M' := by
    rw [hXIdentity_2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM', Matrix.mul_one]
  let f : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun k => (hN ![1, (k : ZMod p)]).choose
  have hf : ∀ k, f k ∈ μ ∧ N *ᵥ ![1, (k : ZMod p)] = f k *ᵥ ![1, (k : ZMod p)] :=
    fun k => (hN _).choose_spec
  obtain ⟨k, hk, k', hk', hNeInProof, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range 7) (t := μ) (by simp; omega) (f := f) (fun k _ => (hf k).1)
  simp only [Finset.mem_range] at hk hk'
  refine ⟨f k, (hf k).1, ?_⟩
  rw [hMN]
  congr 1
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · exact nEqU hp hμ (hf k).1 hN hlt hk' (hf k).2 (heq ▸ (hf k').2)
  · exact nEqU hp hμ (hf k).1 hN hlt hk (heq ▸ (hf k').2) (hf k).2

theorem matrixZMod_42 : DetDetIdentityCondition ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  intro U hU V hV hNeInProof x h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU hV
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · exact absurd rfl hNeInProof
  · ext i
    have := congrFun h i
    simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination 3 * this
  · ext i
    have := congrFun h i
    simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -3 * this
  · exact absurd rfl hNeInProof

private lemma powStrictBound_152 (τ : ℍ) {a b c d : ℤ} (hdetImpl : a * d - b * c = 1) (hc : c ≠ 0)
    (h : ((a : ℂ) * τ + b) / ((c : ℂ) * τ + d) = τ) : (a + d) ^ 2 < 4 := by
  have hy := τ.im_pos
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hden : (c : ℂ) * τ + d ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    rcases this with h1 | h1
    · exact hc h1
    · exact hy.ne' h1
  rw [div_eq_iff hden] at h
  have hreImpl := congrArg Complex.re h
  have himImpl := congrArg Complex.im h
  simp at hreImpl himImpl
  have hDetIdentity_5 : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdetImpl
  have hA : (a : ℝ) - d = 2 * c * τ.re := by
    have : ((a : ℝ) - d - 2 * c * τ.re) * τ.im = 0 := by linear_combination himImpl
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hy.ne'
  have hB : (b : ℝ) = -c * (τ.re ^ 2 + τ.im ^ 2) := by
    linear_combination hreImpl - τ.re * hA
  have hsq : ((a : ℝ) + d) ^ 2 = 4 - 4 * (c ^ 2 * τ.im ^ 2) := by
    linear_combination (a - d + 2 * c * τ.re) * hA + 4 * hDetIdentity_5 + 4 * c * hB
  have hpos : 0 < (c : ℝ) ^ 2 * τ.im ^ 2 :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcR))) (pow_pos hy 2)
  have : ((a : ℝ) + d) ^ 2 < 4 := by linarith
  exact_mod_cast this

theorem hVHWdef (τ : ℍ) {μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (h : ∀ V ∈ μ, ∃ U : SL(2, ℤ), U • τ = τ ∧ U.1.map ((↑) : ℤ → ZMod p) = V) : DetDetIdentityCondition μ := by
  intro V hV V' hV' hNeInProof x hx
  obtain ⟨U, hDetCoe, rfl⟩ := h V hV
  obtain ⟨U', hHV_53, rfl⟩ := h V' hV'
  set W := U'⁻¹ * U with hWdef
  have hHWdefIdentity : W • τ = τ := by rw [hWdef, mul_smul, hDetCoe, inv_smul_eq_iff, hHV_53]
  have hUW : U = U' * W := by rw [hWdef, mul_inv_cancel_left]
  have hmapImpl : ∀ A : SL(2, ℤ), A.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A.1 :=
    fun _ => rfl
  have hprodImpl : U.1.map ((↑) : ℤ → ZMod p) = U'.1.map ((↑) : ℤ → ZMod p) * W.1.map ((↑) : ℤ → ZMod p) := by
    rw [hmapImpl, hmapImpl, hmapImpl, hUW, Matrix.SpecialLinearGroup.coe_mul, map_mul]
  have hWx : W.1.map ((↑) : ℤ → ZMod p) *ᵥ x = x := by
    have hdetImpl : IsUnit (U'.1.map ((↑) : ℤ → ZMod p)).det := by
      rw [hmapImpl, ← RingHom.map_det, U'.2, map_one]; exact isUnit_one
    by_contra hne'
    apply valueNeZero_388 hdetImpl (sub_ne_zero.2 hne')
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hprodImpl, hx, sub_self]
  have valueNeZero_15 : ((W.1 0 0 : ℤ) : ZMod p) * x 0 + ((W.1 0 1 : ℤ) : ZMod p) * x 1 = x 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hWx 0
  have expBound_6 : ((W.1 1 0 : ℤ) : ZMod p) * x 0 + ((W.1 1 1 : ℤ) : ZMod p) * x 1 = x 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hWx 1
  have hMatrixIdentity_21 : W.1 0 0 * W.1 1 1 - W.1 0 1 * W.1 1 0 = 1 := by
    have := W.2; rwa [Matrix.det_fin_two] at this
  have hfix := congrArg (fun z : ℍ => (z : ℂ)) hHWdefIdentity
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast] at hfix
  have hdetP := congrArg (Int.cast : ℤ → ZMod p) hMatrixIdentity_21
  push_cast at hdetP
  have gen : ∀ T k : ZMod p, ((W.1 0 0 : ℤ) : ZMod p) + ((W.1 1 1 : ℤ) : ZMod p) = T →
      k * (2 - T) = 6 → (6 : ZMod p) • x = 0 := by
    intro T k ht hk
    ext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.zero_eta, Fin.mk_one]
    · linear_combination k * ((((W.1 1 1 : ℤ) : ZMod p) - 1) * valueNeZero_15 - ((W.1 0 1 : ℤ) : ZMod p) * expBound_6)
        - k * x 0 * hdetP + k * x 0 * ht - x 0 * hk
    · linear_combination k * ((((W.1 0 0 : ℤ) : ZMod p) - 1) * expBound_6 - ((W.1 1 0 : ℤ) : ZMod p) * valueNeZero_15)
        - k * x 1 * hdetP + k * x 1 * ht - x 1 * hk
  by_cases hc : W.1 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hMatrixIdentity_21
    have hb : W.1 0 1 = 0 := by
      rw [hc] at hfix
      simp only [Int.cast_zero, zero_mul, zero_add] at hfix
      have hd0Impl : ((W.1 1 1 : ℤ) : ℂ) ≠ 0 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hMatrixIdentity_21 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
      rw [div_eq_iff hd0Impl] at hfix
      have sumBound : W.1 0 0 = W.1 1 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hMatrixIdentity_21 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      rw [sumBound] at hfix
      have : ((W.1 0 1 : ℤ) : ℂ) = 0 := by linear_combination hfix
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hMatrixIdentity_21 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      apply hNeInProof
      have hW1Impl : W.1.map ((↑) : ℤ → ZMod p) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, h2, hb, hc]
      rw [hprodImpl, hW1Impl, mul_one]
    · rw [h1, hb] at valueNeZero_15
      rw [hc, h2] at expBound_6
      push_cast at valueNeZero_15 expBound_6
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.zero_eta, Fin.mk_one]
      · linear_combination -3 * valueNeZero_15
      · linear_combination -3 * expBound_6
  · have ht := powStrictBound_152 τ hMatrixIdentity_21 hc hfix
    have h1 : W.1 0 0 + W.1 1 1 < 2 := by nlinarith
    have h2 : -2 < W.1 0 0 + W.1 1 1 := by nlinarith
    have hcast := fun t : ℤ => fun (e : W.1 0 0 + W.1 1 1 = t) =>
      (by have := congrArg (Int.cast : ℤ → ZMod p) e; push_cast at this; exact this :
        ((W.1 0 0 : ℤ) : ZMod p) + ((W.1 1 1 : ℤ) : ZMod p) = (t : ZMod p))
    rcases (show W.1 0 0 + W.1 1 1 = -1 ∨ W.1 0 0 + W.1 1 1 = 0 ∨ W.1 0 0 + W.1 1 1 = 1 by omega)
      with e | e | e
    · exact gen _ 2 (hcast _ e) (by push_cast; ring)
    · exact gen _ 3 (hcast _ e) (by push_cast; ring)
    · exact gen _ 6 (hcast _ e) (by push_cast; ring)

private lemma filterIdentity_2 (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) (a : ℕ → ℕ) :
    ∃ R, ∀ s, (∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ]) ↔ s ≡ R [MOD ∏ ℓ ∈ T, ℓ] := by
  have hs : ∀ ℓ ∈ T, id ℓ ≠ 0 := fun ℓ h => (hT ℓ h).ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime id) := fun ℓ h hMap_8 h' hNeInProof =>
    (Nat.coprime_primes (hT ℓ h) (hT hMap_8 h')).2 hNeInProof
  obtain ⟨R, hR⟩ := Nat.chineseRemainderOfFinset a id T hs pp
  refine ⟨R, fun s => ⟨fun h => ?_, fun h ℓ hℓ => ?_⟩⟩
  · rw [Nat.modEq_iff_dvd]
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro ℓ h hMap_8 h' hNeInProof
      exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hT ℓ h) (hT hMap_8 h')).2 hNeInProof)
    · intro ℓ hℓ
      exact Nat.modEq_iff_dvd.1 ((h ℓ hℓ).trans (hR ℓ hℓ : R ≡ a ℓ [MOD ℓ]).symm)
  · exact (h.of_dvd (Finset.dvd_prod_of_mem _ hℓ)).trans (hR ℓ hℓ : R ≡ a ℓ [MOD ℓ])

private lemma rangeFilter_42 (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) (a : ℕ → ℕ) (x : ℕ) :
    |(((Finset.range x).filter (fun s => ∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ])).card : ℝ) -
      (x : ℝ) / ∏ ℓ ∈ T, (ℓ : ℝ)| ≤ 1 := by
  classical
  obtain ⟨R, hR⟩ := filterIdentity_2 T hT a
  have he : 0 < ∏ ℓ ∈ T, ℓ := Finset.prod_pos (fun ℓ h => (hT ℓ h).pos)
  have hcountImpl : ((Finset.range x).filter (fun s => ∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ])).card =
      x / (∏ ℓ ∈ T, ℓ) + if R % (∏ ℓ ∈ T, ℓ) < x % (∏ ℓ ∈ T, ℓ) then 1 else 0 := by
    rw [← Nat.count_modEq_card x he R, Nat.count_eq_card_filter_range]
    congr 1
    ext s
    simp [hR]
  rw [hcountImpl]
  have heR : (∏ ℓ ∈ T, (ℓ : ℝ)) = ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) := by push_cast; rfl
  rw [heR]
  generalize ∏ ℓ ∈ T, ℓ = e at he ⊢
  have hx : (x : ℝ) = e * (x / e : ℕ) + (x % e : ℕ) := by exact_mod_cast (Nat.div_add_mod x e).symm
  have hByIdentity_77 : (0 : ℝ) < e := by exact_mod_cast he
  have hr : ((x % e : ℕ) : ℝ) / e < 1 := by
    rw [div_lt_one hByIdentity_77]; exact_mod_cast Nat.mod_lt x he
  have hr0 : 0 ≤ ((x % e : ℕ) : ℝ) / e := by positivity
  have hxe : (x : ℝ) / e = (x / e : ℕ) + ((x % e : ℕ) : ℝ) / e := by
    rw [hx, add_div, mul_div_cancel_left₀ _ hByIdentity_77.ne']
  rw [hxe]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private lemma existsCard_8 (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (a : ℕ → ℕ) :
    ∃ s ≤ 4 ^ S.card, ∀ ℓ ∈ S, ¬ s ≡ a ℓ [MOD ℓ] := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_not] at hcon
  set x := 4 ^ S.card + 1 with hx
  let N : Finset ℕ → ℕ := fun T => ((Finset.range x).filter (fun s => ∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ])).card
  have h1 : ∑ s ∈ Finset.range x, ∑ T ∈ (S.filter (fun ℓ => s ≡ a ℓ [MOD ℓ])).powerset,
      (-1 : ℤ) ^ T.card = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    apply Finset.sum_powerset_neg_one_pow_card_of_nonempty
    obtain ⟨ℓ, hℓ, h⟩ := hcon s (by rw [Finset.mem_range] at hs; omega)
    exact ⟨ℓ, Finset.mem_filter.2 ⟨hℓ, h⟩⟩
  have hswap : ∀ s, ∑ T ∈ (S.filter (fun ℓ => s ≡ a ℓ [MOD ℓ])).powerset, (-1 : ℤ) ^ T.card =
      ∑ T ∈ S.powerset, if (∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ]) then (-1 : ℤ) ^ T.card else 0 := by
    intro s
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
    constructor
    · intro h
      exact ⟨fun ℓ hℓ => (h hℓ).1, fun ℓ hℓ => (h hℓ).2⟩
    · rintro ⟨h, h'⟩ ℓ hℓ
      exact ⟨h hℓ, h' ℓ hℓ⟩
  simp_rw [hswap] at h1
  rw [Finset.sum_comm] at h1
  have h2 : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (N T : ℝ) = 0 := by
    have e : ∀ T ∈ S.powerset, ∑ s ∈ Finset.range x,
        (if (∀ ℓ ∈ T, s ≡ a ℓ [MOD ℓ]) then (-1 : ℤ) ^ T.card else 0) = (-1 : ℤ) ^ T.card * N T := by
      intro T _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl e] at h1
    exact_mod_cast h1
  have hprodImpl : ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (1 / ∏ ℓ ∈ T, (ℓ : ℝ)) := by
    have e := Finset.prod_add (fun ℓ : ℕ => -(1 / (ℓ : ℝ))) (fun _ => (1 : ℝ)) S
    rw [show (∏ ℓ ∈ S, (-(1 / (ℓ : ℝ)) + 1)) = ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ)) from
      Finset.prod_congr rfl (fun _ _ => by ring)] at e
    rw [e]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    simp only [one_div, Finset.prod_inv_distrib]
  have hdiff : |∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((N T : ℝ) - (x : ℝ) / ∏ ℓ ∈ T, (ℓ : ℝ))| ≤
      2 ^ S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ S.powerset, |(-1 : ℝ) ^ T.card * ((N T : ℝ) - (x : ℝ) / ∏ ℓ ∈ T, (ℓ : ℝ))|
        ≤ ∑ T ∈ S.powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro T hT
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact rangeFilter_42 T (fun ℓ h => hS ℓ (Finset.mem_powerset.1 hT h)) a x
      _ = 2 ^ S.card := by simp [Finset.card_powerset]
  have hsplit : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((N T : ℝ) - (x : ℝ) / ∏ ℓ ∈ T, (ℓ : ℝ)) =
      -((x : ℝ) * ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))) := by
    rw [hprodImpl, Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2, zero_sub]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hlowImpl : (1 / 2 : ℝ) ^ S.card ≤ ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ)) := by
    rw [← Finset.prod_const]
    have h0 : ∀ ℓ ∈ S, (0 : ℝ) ≤ 1 / 2 := fun _ _ => by norm_num
    have h1Impl : ∀ ℓ ∈ S, (1 / 2 : ℝ) ≤ 1 - 1 / (ℓ : ℝ) := by
      intro ℓ hℓ
      have hEquivEqBy : (2 : ℝ) ≤ ℓ := by exact_mod_cast (hS ℓ hℓ).two_le
      have : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hEquivEqBy
      linarith
    first
      | exact Finset.prod_le_prod h0 h1Impl
      | exact Finset.prod_le_prod₀ h0 h1Impl
  rw [hsplit, abs_neg] at hdiff
  have hxpos : (0 : ℝ) ≤ x := by positivity
  have hkeyImpl : (x : ℝ) * (1 / 2) ^ S.card ≤ 2 ^ S.card :=
    le_trans (mul_le_mul_of_nonneg_left hlowImpl hxpos) (le_trans (le_abs_self _) hdiff)
  have h4 : (x : ℝ) = 4 ^ S.card + 1 := by rw [hx]; push_cast; ring
  rw [h4, add_mul, one_mul, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc, ← mul_pow,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one] at hkeyImpl
  have : (0 : ℝ) < (1 / 2) ^ S.card := by positivity
  linarith

private lemma primeFactorsLeDivisors (hp : 0 < p) :
    2 ^ p.primeFactors.card ≤ p.divisors.card := by
  rw [Nat.card_divisors hp.ne', ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro q hq
  have hq' := Nat.mem_primeFactors.1 hq
  have := hq'.1.factorization_pos_of_dvd hp.ne' hq'.2.1
  omega

theorem sLeDivisors (hp : 0 < p) {c d : ZMod p} (h : IsCoprime c d) :
    ∃ s : ℕ, s ≤ p.divisors.card ^ 2 ∧ IsUnit (c + s * d) := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨u, v, huv⟩ := h
  set S := p.primeFactors.filter (fun ℓ => ¬ ℓ ∣ d.val) with hSdef
  have hS : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 h).1
  obtain ⟨s, hs, hgood⟩ := existsCard_8 S hS (fun ℓ => (-((c.val : ZMod ℓ)) * ((d.val : ZMod ℓ))⁻¹).val)
  refine ⟨s, ?_, ?_⟩
  · calc s ≤ 4 ^ S.card := hs
      _ ≤ 4 ^ p.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_filter_le _ _)
      _ = (2 ^ p.primeFactors.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ p.divisors.card ^ 2 := Nat.pow_le_pow_left (primeFactorsLeDivisors hp) 2
  · have hvalImpl : c + (s : ZMod p) * d = ((c.val + s * d.val : ℕ) : ZMod p) := by
      push_cast; simp
    rw [hvalImpl, ZMod.isUnit_iff_coprime]
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hdivImpl hdpImpl
    have hPrimeFactorsEqMemPrimeFactors : ℓ ∈ p.primeFactors := Nat.mem_primeFactors.2 ⟨hℓ, hdpImpl, hp.ne'⟩
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hcast : ∀ z : ZMod p, ((z.val : ℕ) : ZMod ℓ) = ZMod.castHom hdpImpl (ZMod ℓ) z := fun z => by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hsum : ((c.val : ℕ) : ZMod ℓ) + (s : ZMod ℓ) * ((d.val : ℕ) : ZMod ℓ) = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hdivImpl
      push_cast at this
      exact this
    by_cases hd : ℓ ∣ d.val
    · have hd0Impl : ((d.val : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
      rw [hd0Impl, mul_zero, add_zero] at hsum
      have := congrArg (ZMod.castHom hdpImpl (ZMod ℓ)) huv
      rw [map_add, map_mul, map_mul, map_one, ← hcast c, ← hcast d, hsum, hd0Impl] at this
      simp at this
    · have hmem : ℓ ∈ S := Finset.mem_filter.2 ⟨hPrimeFactorsEqMemPrimeFactors, hd⟩
      apply hgood ℓ hmem
      have hd' : ((d.val : ℕ) : ZMod ℓ) ≠ 0 := fun h0 => hd ((ZMod.natCast_eq_zero_iff _ _).1 h0)
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      field_simp
      linear_combination hsum

theorem zModEqM (hp : 0 < p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hM : M.det = 1) : ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  have hDiagonalEqDet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hM
  have hcop : IsCoprime (M 1 0) (M 1 1) := ⟨-(M 0 1), M 0 0, by linear_combination hDiagonalEqDet⟩
  obtain ⟨s, -, hs⟩ := sLeDivisors hp hcop
  obtain ⟨c', hc'⟩ : ∃ c', c' = M 1 0 + (s : ZMod p) * M 1 1 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = M 0 0 + (s : ZMod p) * M 0 1 := ⟨_, rfl⟩
  rw [← hc'] at hs
  set C : ℤ := (c'.val : ℤ) + p with hCdef
  have hCc : (C : ZMod p) = c' := by simp [hCdef]
  have hAddIdentity_11 : IsCoprime C (p : ℤ) := by
    have h1 : Nat.Coprime c'.val p := (ZMod.isUnit_iff_coprime _ _).1 (by rwa [ZMod.natCast_zmod_val])
    have h2 : IsCoprime (c'.val : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 h1
    simpa [hCdef] using h2.add_mul_left_left 1
  obtain ⟨u, v, huv⟩ := hAddIdentity_11.symm
  set D0Impl : ℤ := ((M 1 1).val : ℤ) with hD0
  set D : ℤ := 1 - (1 - D0Impl) * v * C with denInProof_12
  have hDd : (D : ZMod p) = M 1 1 := by
    have e : D = D0Impl + (1 - D0Impl) * u * p := by linear_combination (-(1 - D0Impl)) * huv
    rw [e, hD0]
    push_cast
    simp
  obtain ⟨α, β, hαβ⟩ : IsCoprime C D := ⟨(1 - D0Impl) * v, 1, by rw [denInProof_12]; ring⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ZMod p, x = (a' - (β : ZMod p)) * c'⁻¹ := ⟨_, rfl⟩
  have hx : x * c' = a' - (β : ZMod p) := by
    rw [hxdef, mul_assoc, mul_comm c'⁻¹, ZMod.mul_inv_of_unit _ hs, mul_one]
  have hA : (β : ZMod p) * M 1 1 + (α : ZMod p) * c' = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hαβ
    push_cast at this
    rw [hCc, hDd] at this
    linear_combination this
  have hB : -(α : ZMod p) + x * M 1 1 = M 0 1 := by
    apply hs.mul_left_inj.1
    linear_combination (M 1 1) * hx - hA + hDiagonalEqDet - M 0 1 * hc' + M 1 1 * ha'
  set X : ℤ := (x.val : ℤ) with hAlgebraMapEqEval
  have hX : (X : ZMod p) = x := by simp [hAlgebraMapEqEval]
  refine ⟨⟨!![β + X * C - s * (-α + X * D), -α + X * D; C - s * D, D], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hαβ
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one] <;> push_cast
    · linear_combination (C : ZMod p) * hX + x * hCc + hx - (s : ZMod p) * ((D : ZMod p) * hX + x * hDd)
        - (s : ZMod p) * hB + ha'
    · linear_combination (D : ZMod p) * hX + x * hDd + hB
    · linear_combination hCc - (s : ZMod p) * hDd + hc'
    · exact hDd

end Corollaries.GenElimCondition
