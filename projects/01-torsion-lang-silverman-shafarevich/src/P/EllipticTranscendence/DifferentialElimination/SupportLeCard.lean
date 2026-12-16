import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G.NormCoeffLeChooseMulMahlerMeasureTheory

open Polynomial

theorem succLtOfLeOfLtLt (b : ℕ) : ∀ (k : ℕ) (a c : Fin k → ℕ), (∀ i, a i < b) → (∀ i, c i < b) →
    ∑ i, a i * b ^ (i : ℕ) = ∑ i, c i * b ^ (i : ℕ) → a = c := by
  intro k
  induction k with
  | zero => intro a c _ _ _; funext i; exact i.elim0
  | succ k ih =>
    intro a c ha hc h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have key : ∀ (d : Fin (k + 1) → ℕ),
        ∑ i, d i * b ^ (i : ℕ) = d 0 + b * ∑ i : Fin k, d i.succ * b ^ (i : ℕ) := by
      intro d
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [key a, key c] at h
    have h0 : a 0 = c 0 := by
      have h' := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hc 0)] at h'
      exact h'
    have h1 : ∑ i : Fin k, a i.succ * b ^ (i : ℕ) = ∑ i : Fin k, c i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have ht := ih (fun i => a i.succ) (fun i => c i.succ) (fun i => ha _) (fun i => hc _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

noncomputable def mahlerMeasureInProof (n : ℕ) (m : Fin 11 →₀ ℕ) : ℕ := ∑ i : Fin 11, m i * (n + 1) ^ (i : ℕ)

noncomputable def supportLeCard (n : ℕ) : MvPolynomial (Fin 11) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((n + 1) ^ (i : ℕ)))

theorem mvPolynomialEqPolynomial_7 (n : ℕ) (m : Fin 11 →₀ ℕ) (a : ℤ) :
    supportLeCard n (MvPolynomial.monomial m a) = Polynomial.monomial (mahlerMeasureInProof n m) a := by
  simp only [supportLeCard, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin 11, (n + 1) ^ (i : ℕ) * m i = mahlerMeasureInProof n m :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, Polynomial.C_mul_X_pow_eq_monomial]

theorem coeffEqSupport_5 (n : ℕ) (f : MvPolynomial (Fin 11) ℤ) (k : ℕ) :
    (supportLeCard n f).coeff k = ∑ m ∈ f.support, if mahlerMeasureInProof n m = k then f.coeff m else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mvPolynomialEqPolynomial_7, Polynomial.coeff_monomial]

theorem sumLeN {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) : ∑ i, m i ≤ n := by
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  omega

theorem addLeTotalDegree {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 11) : m i ≤ n := by
  have h1 := sumLeN hf hm
  have h2 : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem powStrictBound_127 {n : ℕ} {m : Fin 11 →₀ ℕ} (hm : ∑ i, m i ≤ n) : mahlerMeasureInProof n m < (n + 1) ^ 11 := by
  have h : mahlerMeasureInProof n m ≤ (∑ i, m i) * (n + 1) ^ 10 := by
    unfold mahlerMeasureInProof
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)))
  calc mahlerMeasureInProof n m ≤ (∑ i, m i) * (n + 1) ^ 10 := h
    _ ≤ n * (n + 1) ^ 10 := Nat.mul_le_mul_right _ hm
    _ < (n + 1) * (n + 1) ^ 10 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ 11 := by ring

theorem mIdentity_50 {n : ℕ} {m m' : Fin 11 →₀ ℕ} (hm : ∀ i, m i ≤ n) (hm' : ∀ i, m' i ≤ n)
    (h : mahlerMeasureInProof n m = mahlerMeasureInProof n m') : m = m' := by
  have ht := succLtOfLeOfLtLt (n + 1) 11 (fun i => m i) (fun i => m' i)
    (fun i => Nat.lt_succ_of_le (hm i)) (fun i => Nat.lt_succ_of_le (hm' i)) h
  ext i
  exact congrFun ht i

theorem coeffIdentity_330 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    (m : Fin 11 →₀ ℕ) (hm : m ∈ f.support) : (supportLeCard n f).coeff (mahlerMeasureInProof n m) = f.coeff m := by
  rw [coeffEqSupport_5, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeInProof
    rw [if_neg]
    intro h
    exact hNeInProof (mIdentity_50 (addLeTotalDegree hf hm') (addLeTotalDegree hf hm) h)
  · intro h
    exact absurd hm h

theorem natDegreeLtPow {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    (supportLeCard n f).natDegree < (n + 1) ^ 11 := by
  have hD : 0 < (n + 1) ^ 11 := by positivity
  have h : (supportLeCard n f).natDegree ≤ (n + 1) ^ 11 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeffEqSupport_5]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hl := powStrictBound_127 (sumLeN hf hm)
    rw [if_neg (by omega)]
  omega

theorem rangeBound_89 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    ∑ k ∈ Finset.range ((n + 1) ^ 11), ((supportLeCard n f).coeff k).natAbs ≤ IsogenyEstimates.G.l1InProof_2 f := by
  unfold IsogenyEstimates.G.l1InProof_2
  calc ∑ k ∈ Finset.range ((n + 1) ^ 11), ((supportLeCard n f).coeff k).natAbs
      ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11),
          ∑ m ∈ f.support, (if mahlerMeasureInProof n m = k then f.coeff m else 0).natAbs := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [coeffEqSupport_5]
        exact Int.natAbs_sum_le _ _
    _ = ∑ m ∈ f.support, ∑ k ∈ Finset.range ((n + 1) ^ 11),
          (if mahlerMeasureInProof n m = k then f.coeff m else 0).natAbs := Finset.sum_comm
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hlt := powStrictBound_127 (sumLeN hf hm)
        rw [Finset.sum_eq_single (mahlerMeasureInProof n m)]
        · simp
        · intro k _ hk
          rw [if_neg (Ne.symm hk)]
          rfl
        · intro h
          exact absurd (Finset.mem_range.2 hlt) h

theorem rangeBound_84 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    IsogenyEstimates.G.l1InProof_2 f ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11), ((supportLeCard n f).coeff k).natAbs := by
  unfold IsogenyEstimates.G.l1InProof_2
  have hinj : Set.InjOn (mahlerMeasureInProof n) (f.support : Set (Fin 11 →₀ ℕ)) := by
    intro m hm m' hm' h
    exact mIdentity_50 (addLeTotalDegree hf (Finset.mem_coe.1 hm))
      (addLeTotalDegree hf (Finset.mem_coe.1 hm')) h
  have e1 : ∑ m ∈ f.support, (f.coeff m).natAbs =
      ∑ m ∈ f.support, ((supportLeCard n f).coeff (mahlerMeasureInProof n m)).natAbs := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [coeffIdentity_330 hf m hm]
  have e2 : ∑ m ∈ f.support, ((supportLeCard n f).coeff (mahlerMeasureInProof n m)).natAbs =
      ∑ k ∈ f.support.image (mahlerMeasureInProof n), ((supportLeCard n f).coeff k).natAbs := by
    rw [Finset.sum_image hinj]
  have hsub : f.support.image (mahlerMeasureInProof n) ⊆ Finset.range ((n + 1) ^ 11) := by
    intro k hk
    obtain ⟨m, hm, hmkImpl⟩ := Finset.mem_image.1 hk
    rw [← hmkImpl]
    exact Finset.mem_range.2 (powStrictBound_127 (sumLeN hf hm))
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset hsub

theorem rangeLeNatDegree (D : ℕ) (g f : ℤ[X]) (hf : f ≠ 0) (hgf : g ∣ f) (hg : g.natDegree < D)
    (hfDImpl : f.natDegree < D) :
    ∑ k ∈ Finset.range D, (g.coeff k).natAbs ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (f.coeff k).natAbs := by
  obtain ⟨h, rfl⟩ := hgf
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hf
  have hM : 1 ≤ (h.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hh
  have hdegImpl : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hcoefImpl : ∀ k, ((g.coeff k).natAbs : ℝ) ≤
      (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro k
    have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
      (g.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) hM
    rw [← Polynomial.map_mul, hdegImpl, Polynomial.coeff_map] at h1
    simpa [Nat.cast_natAbs] using h1
  have hMle : ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    have h1 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((g * h).map (Int.castRingHom ℂ))
    rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) D
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) hfDImpl)] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
    rw [Polynomial.coeff_map]
    simp [Nat.cast_natAbs]
  have hRangeEqNatDegree : ∑ k ∈ Finset.range D, (g.natDegree.choose k : ℝ) = 2 ^ g.natDegree := by
    have h1 : ∑ k ∈ Finset.range D, g.natDegree.choose k = 2 ^ g.natDegree := by
      rw [← Nat.sum_range_choose]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [Finset.mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
    exact_mod_cast h1
  have hR : (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ)) ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    calc (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ))
        ≤ ∑ k ∈ Finset.range D,
            (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure :=
          Finset.sum_le_sum (fun k _ => hcoefImpl k)
      _ = 2 ^ g.natDegree * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [← Finset.sum_mul, hRangeEqNatDegree]
      _ ≤ _ := by gcongr
  exact_mod_cast hR

end IsogenyEstimates.G.NormCoeffLeChooseMulMahlerMeasureTheory

namespace IsogenyEstimates.G

open IsogenyEstimates.G.NormCoeffLeChooseMulMahlerMeasureTheory in
theorem zeroMulMulZero : IsogenyEstimates.G.MvPolynomialTotalDegreeCondition_6 := by
  intro n P χ hχ hP hdegImpl
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hχ hQ
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hχ hQ
  have hPdeg : P.totalDegree ≤ n := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain hP0 hAevalGtElim
    rw [← hQ] at h1
    omega
  have hMahlerMeasure_3 : supportLeCard n χ ≠ 0 := by
    intro h0
    have hNeInProof : χ.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (fun h => hχ (MvPolynomial.support_eq_empty.1 h))
    obtain ⟨m, hm⟩ := hNeInProof
    have h1 := coeffIdentity_330 hdegImpl m hm
    rw [h0, Polynomial.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.1 hm) h1.symm
  have hdvd : supportLeCard n P ∣ supportLeCard n χ := by
    rw [hQ]
    exact ⟨supportLeCard n Q, map_mul _ _ _⟩
  have hu := rangeLeNatDegree _ (supportLeCard n P) (supportLeCard n χ) hMahlerMeasure_3 hdvd (natDegreeLtPow hPdeg)
    (natDegreeLtPow hdegImpl)
  calc l1InProof_2 P ≤ _ := rangeBound_84 hPdeg
    _ ≤ _ := hu
    _ ≤ 2 ^ ((n + 1) ^ 11) * l1InProof_2 χ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (natDegreeLtPow hPdeg).le)
          (rangeBound_89 hdegImpl)

end IsogenyEstimates.G
