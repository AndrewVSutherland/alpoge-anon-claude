import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.PowMembership

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

noncomputable section

def addSubmonoidInProof_13 (i : Fin 4) (k : ℕ) : addSubmonoidInProof :=
  if k % 2 = 0 then nodeInProof i ^ (k / 2) else nodeInProof i ^ ((k - 3) / 2) * eisensteinSeriesUpperHalfPlane i

def polynomialIdentity (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : addSubmonoidInProof := ∏ i : ↥J, addSubmonoidInProof_13 i (n i)

theorem polynomialIdentityIdentity_92 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : CastAddCondition_3 J K a b)
    (hb : ∀ i, b i ≤ 1) :
    optionEquivLeftEqZero a b = polynomialIdentity J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [optionEquivLeftEqZero, polynomialIdentity, Finset.prod_coe_sort J (fun i => addSubmonoidInProof_13 i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [addSubmonoidInProof_13]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [addSubmonoidInProof_13]

theorem natDegreeStrictBound_4 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (i : Fin 4) : (Λ.traceEqZero i).natDegree < 4 := by
  have := natDegreeBound_25 (Λ.detEqFromCols i) (arrIdentity l)
  rw [PeriodPairMatrixPrimData.traceEqZero]
  omega

theorem reduce {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : addSubmonoidInProof →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i))) = 0) :
    ∀ a b, CastAddCondition_3 J K a b → Ψ (optionEquivLeftEqZero a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → CastAddCondition_3 J K a b →
      Ψ (optionEquivLeftEqZero a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [polynomialIdentityIdentity_92 J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have hIMemRange : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have hbbImpl : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [hbbImpl]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have hmonImpl : optionEquivLeftEqZero a b = optionEquivLeftEqZero a b' * eisensteinSeriesUpperHalfPlane i ^ 2 := by
          rw [hbbImpl, show a = a + 0 by simp, singleEqPow, ← Pi.single_zero i, singleEqPow_3]
          simp
        have hmkImpl : ∀ k : ℕ, k ≤ 3 → Ψ (optionEquivLeftEqZero (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ hIMemRange)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have hPolynomialMembership := hΨ (optionEquivLeftEqZero a b') i hIMemRange
        rw [mul_sub, map_sub, sub_eq_zero] at hPolynomialMembership
        rw [hmonImpl, hPolynomialMembership, Polynomial.aeval_eq_sum_range' (natDegreeStrictBound_4 Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have hk3 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : optionEquivLeftEqZero a b' * nodeInProof i ^ k = optionEquivLeftEqZero (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, singleEqPow, ← Pi.single_zero i, singleEqPow_3]
          simp
        rw [this]
        exact hmkImpl k hk3
  intro a b h
  exact main _ a b rfl h

theorem finrankLeCard_9 (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : addSubmonoidInProof →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (polynomialIdentity J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (polynomialIdentity J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def singleZero (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def finsuppEquivFunOnFinite_14 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem singleZeroEq {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    finsuppEquivFunOnFinite_14 a ν j = ν j := rfl

theorem injectiveInProof_142 {m : ℕ} (a : Fin m → ℕ) : Function.Injective (finsuppEquivFunOnFinite_14 a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← singleZeroEq, ← singleZeroEq, h])

theorem finsuppLtMul (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (singleZero σ T' k j)) :
    Finsupp.weight (wt σ T') (finsuppEquivFunOnFinite_14 (singleZero σ T' k) ν) < 4 * k * T' := by
  rw [expBoundEqIci]
  have htermImpl : ∀ j : Fin m, finsuppEquivFunOnFinite_14 (singleZero σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [singleZeroEq]
    have hν := (ν j).isLt
    unfold singleZero at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => htermImpl j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hkT : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem powIdentity_274 (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (singleZero σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory
