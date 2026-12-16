import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.ExplicitBounds2

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic MvPolynomial OneLeExpHouseTheory SubspaceTheorem.OneLeExpHouseTheory

section Field
variable {F : Type} [Field F] [NumberField F]

def invFunNum {d q : ℕ} (num : InfinitePlace F → Fin d) (infinitePlaceInProof_42 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  infinitePlaceInProof_42 (Function.invFun num ρ)

open Classical in
def rangeNum_2 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem numIdentity_7 {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (w : InfinitePlace F) : invFunNum num infinitePlaceInProof_42 (num w) = infinitePlaceInProof_42 w := by
  unfold invFunNum
  rw [Function.leftInverse_invFun hnum w]

theorem rangeNumIdentity_2 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : rangeNum_2 num c (num w) i =
        c w i := by
  unfold rangeNum_2
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem rangeNumEqZero_2 {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : rangeNum_2 num c ρ i = 0 := by
  unfold rangeNum_2
  rw [if_neg hρ]

theorem mulLeRangeNum_2 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hc2Impl : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ rangeNum_2 num c ρ i ∧ rangeNum_2 num c ρ i ≤ 1 := by
  unfold rangeNum_2
  split_ifs
  · exact ⟨hc2Impl _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def inlInr_80 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPolynomialEqDet : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : InrCarrier N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (finiteIndexInProof_15 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => mvPolynomialEqDet g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ eD N q d t * θ, (∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t,
      a, cc, gg, s₀, t₀] k

theorem evalEqSubgroup_3 {N q d : ℕ} (z : InrCarrier N q d → 𝓞 F) (j : Fin N) :
    eval z (mvPolynomialInProof_141 (𝓞 F) j) = subgroupInProof_22 (fun b i => z (InrCarrier.y b i)) j := by
  unfold mvPolynomialInProof_141 subgroupInProof_22
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem evalInlInr {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (finiteIndexInProof_15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPolynomialEqDet : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ matrixZModEqProd N q t * ∑ j, B g i j * y b j =
        mvPolynomialEqDet (g, i) ^ matrixZModEqProd N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, mvPolynomialEqDet (g', i) ^ explicitBounds_11 N q t = (M : 𝓞 F) ^ explicitBounds_21 N q t)
    (h₁ : (M₀ : 𝓞 F) * subgroupInProof_22 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (subgroupInProof_22 y j₂ + (jjImpl : 𝓞 F) * subgroupInProof_22 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : InrCarrierCarrier_3 N q d) :
    eval (inlInr_80 (t := t) B finiteIndexInProof_15 y ε θ mvPolynomialEqDet y' A a cc gg s₀ t₀)
        (mvPolynomialInProof_102 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_107, inlInr_80]
  · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80]
  · fin_cases k
    · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80]
    · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80, mvPolynomialInProof_257, Fintype.prod_prod_type]
  · simp only [mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_107, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, inlInr_80]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_254, mvPolynomialInProof_257, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, inlInr_80]
      exact sub_eq_zero.2 hA
    · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80, evalEqSubgroup_3, h₁]
    · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80, evalEqSubgroup_3, h₂]
    · simp [mvPolynomialInProof_102, mvPolynomialInProof_155, inlInr_80, hb]

end Field

theorem mulNonneg_10 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (eD N q d t : ℝ)) ∧ 1 / (2 * (eD N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (eD N q d t : ℝ)) * eD N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (eD N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ eD N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem mulBoundInProof_344 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem powBoundInProof_1134 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem mulBoundInProof_490 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem addBound_636 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ explicitBounds_29 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := mulBoundInProof_490
  unfold explicitBounds_29
  nlinarith [Nat.zero_le (kappa11 N q d t * eD N q d t),
    Nat.zero_le (explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8))]

theorem addBound_621 {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * matrixZModEqProd N q t ≤
    explicitBounds_21 N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < matrixZModEqProd N q t := by unfold matrixZModEqProd; positivity
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * matrixZModEqProd N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * matrixZModEqProd N q t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have e3Impl : N * matrixZModEqProd N q t ≤ N * N * (kappa8 N q * matrixZModEqProd N q t) :=
    calc N * matrixZModEqProd N q t ≤ N * matrixZModEqProd N q t * (N * kappa8 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * matrixZModEqProd N q t) := by ring
  unfold explicitBounds_21 kappa9
  calc N * N + kappa6 N q + N * matrixZModEqProd N q t ≤ 3 * (N * N * (kappa8 N q * matrixZModEqProd N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * matrixZModEqProd N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * matrixZModEqProd N q t := by ring

theorem addLeCountablePolynomial (spanBoundSubmodule cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (hh1Impl : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ countablePolynomial N q d t u * hh) :
    1 + (N : ℝ) * N + ((eD N q d t + 1 : ℕ) : ℝ) * d +
        (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * matrixZModEqProd N q t) + L +
      ((matrixZModEqProd N q t + explicitBounds_21 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u * hh := by
  have hg := addBound_621 (q := q) (t := t) hN
  have hnatImpl : N * N + (eD N q d t + 1) * d + kappa6 N q + N * matrixZModEqProd N q t + 1 +
      (matrixZModEqProd N q t + explicitBounds_21 N q t) * cN N q d t u + countablePolynomial N q d t u ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold countablePolynomial_2
    nlinarith [Nat.zero_le (eD N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((explicitBounds_21 N q t + matrixZModEqProd N q t + eD N q d t * d + d) * countablePolynomial N q d t u),
      Nat.zero_le ((explicitBounds_21 N q t + matrixZModEqProd N q t + eD N q d t * d + d + 4) * spanBoundSubmodule N q d t u)]
  have hPowIdentity_27 : ((N * N + (eD N q d t + 1) * d + kappa6 N q + N * matrixZModEqProd N q t + 1 +
      (matrixZModEqProd N q t + explicitBounds_21 N q t) * cN N q d t u + countablePolynomial N q d t u : ℕ) : ℝ) ≤
               countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u := by
    exact_mod_cast hnatImpl
  push_cast at hPowIdentity_27 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((eD N q d t : ℝ) + 1) * d + kappa6 N q + N * matrixZModEqProd N q t := by
    positivity
  have k1Impl := le_mul_of_one_le_right hC hh1Impl
  have k2Impl := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (matrixZModEqProd N q t : ℝ) + explicitBounds_21 N q t)
  have k3 := mul_le_mul_of_nonneg_right hPowIdentity_27 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem factorialLeExp_5 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem inlInrLePow {N q d t : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {ElimInlCondition : ℝ} (realInProof_33 : (N : ℝ) ≤ ElimInlCondition) (supportCoeff_37 : (kappa11 N q d t : ℝ) ≤ ElimInlCondition) (heR : (eD N q d t : ℝ) ≤ ElimInlCondition)
    (hLogLeR : (explicitBounds_29 N q d t : ℝ) ≤ ElimInlCondition) (hLe_129 : 10 ≤ ElimInlCondition) (l : InrCarrier N q d) :
    inlInr_25 N q d t c' h' l ≤ 5 * ElimInlCondition ^ 2 := by
  have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eD N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := mulNonneg_10 N q d t
  have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq0Impl : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hMatrixNonneg : (kappa11 N q d t : ℝ) * eD N q d t ≤ ElimInlCondition ^ 2 := by
    rw [sq]; exact mul_le_mul supportCoeff_37 heR he0 (by linarith)
  have hPowEqSqSqrt_2 : ElimInlCondition ≤ ElimInlCondition ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * eD N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * eD N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * eD N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hlAImpl : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by
      exact_mod_cast powBoundInProof_1134 N q d t
    push_cast at hlAImpl
    have k1Impl := mul_le_mul_of_nonneg_left hs hl
    have hNsImpl : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (explicitBounds_29 N q d t : ℝ) ≤ _
    nlinarith
  · show (explicitBounds_29 N q d t : ℝ) ≤ _
    nlinarith
  · show (explicitBounds_29 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (explicitBounds_29 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (explicitBounds_29 N q d t : ℝ) ≤ _
      nlinarith
    · show (explicitBounds_29 N q d t : ℝ) ≤ _
      nlinarith

theorem inlInrBound {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : InrCarrier N q d) : inlInr_25 N q d t c' h' l ≤ primeWittVector N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10Impl⟩ := nBound_13 N q d t u
  have hB2 : 5 * explicitBounds_59 N q d t u ^ 2 ≤ 20 * explicitBounds_59 N q d t u ^ 4 := by
    have : explicitBounds_59 N q d t u ^ 2 ≤ explicitBounds_59 N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hValueEqZero_15 : 5 * (explicitBounds_59 N q d t u : ℝ) ^ 2 ≤ primeWittVector N q d t u := by
    exact_mod_cast hB2.trans (powBoundInProof_398 N q d t u)
  exact (inlInrLePow hN hd1Impl hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h10Impl) l).trans hValueEqZero_15

theorem addLePow_43 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (h10Impl : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have coeffInProof_53 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have realInProof_35 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem addBound_364 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * eD N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      primeWittVector N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10Impl⟩ := nBound_13 N q d t u
  exact (addLePow_43 hN hq hd hA he h10Impl).trans (powBoundInProof_398 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem prodLeMul {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJImpl : 0 ≤ J) {ψ : 𝓞 F}
    {mvPolynomialEqDet : Fin q × Fin N → 𝓞 F}
    (hψ : modularFormCard.varLocalHeight ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ (8 * d * N + 8) * J) :
    modularFormCard.varLocalHeight (ψ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t) ≤ (explicitBounds_29 N q d t : ℝ) * J := by
  have hsum : ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g ^ explicitBounds_11 N q t) ≤
      (explicitBounds_22 N q t : ℝ) * explicitBounds_21 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g ^ explicitBounds_11 N q t)
        ≤ ∑ _g : Fin q × Fin N, (explicitBounds_21 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (powLeMul _ _).trans
              (mul_le_mul (by exact_mod_cast mulLeMulRightSubLeLe q t hN)
            (hu g) (SubspaceTheorem.OneLeExpHouseTheory.valueNonneg_7 _) (Nat.cast_nonneg _))
      _ = (explicitBounds_22 N q t : ℝ) * explicitBounds_21 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, explicitBounds_22]
          push_cast
          ring
  have hle := (mulLeAdd_3 ψ _).trans (add_le_add hψ ((prodLeCard _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := mulNonneg_10 N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t : ℝ) +
      (explicitBounds_22 N q t : ℝ) * explicitBounds_21 N q t * (8 * d * N + 8) ≤ explicitBounds_29 N q d t := by
    unfold explicitBounds_29
    push_cast
    have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ eD N q d t := Nat.cast_nonneg _
    have hMatrixNonneg : (0 : ℝ) ≤ kappa11 N q d t * eD N q d t := mul_nonneg hA0Impl he0
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc modularFormCard.varLocalHeight (ψ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t) * J +
        (explicitBounds_22 N q t : ℝ) * explicitBounds_21 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t : ℝ) +
        (explicitBounds_22 N q t : ℝ) * explicitBounds_21 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (explicitBounds_29 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hJImpl

theorem inlInr_92 {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {infinitePlaceInProof_42 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (hJImpl : 0 ≤ J) (hI : MatrixInfinitePlaceNumNumData_2 N q d t B infinitePlaceInProof_42 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {mvPolynomialEqDet : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : MatrixFinitePlaceArithmeticNumData N q d t B T a y o J mvPolynomialEqDet y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {jjImpl : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : ArithmeticPMembershipSubgroupNumData N q d t u y o' J j₁ j₂ jjImpl M₀ a' cc gg s₀ t₀ h') (l : InrCarrier N q d) :
    modularFormCard.varLocalHeight (inlInr_80 (t := t) B (invFunNum num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ l) ≤
      inlInr_25 N q d t (rangeNum_2 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hPowEqU : ((8 * d * N + 8 : ℕ) : ℝ) ≤ explicitBounds_29 N q d t := by
    exact_mod_cast addBound_636 (q := q) (t := t) (by omega)
  push_cast at hPowEqU
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show modularFormCard.varLocalHeight (y b i) ≤ 2 * J
    have h8Impl : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hAddBound_8 b i]
  · exact hI.hAddBound_9 ρ
  · show modularFormCard.varLocalHeight (ε ρ * ∑ j, B (invFunNum num infinitePlaceInProof_42 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + rangeNum_2 num c ρ i + 1 / (2 * eD N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [numIdentity_7 hI.inj, rangeNumIdentity_2 hI.inj]
      exact hI.hNumBound_2 w i b
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33, rangeNumEqZero_2 c hρ, add_zero]
      exact mul_nonneg (by positivity) hJImpl
  · show modularFormCard.varLocalHeight (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, rangeNum_2 num c ρ i + N * kappa8 N q) +
          1 / (2 * eD N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [rangeNumIdentity_2 hI.inj]
      exact hI.hNumLeAdd w
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33]
      simp only [rangeNumEqZero_2 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by
        exact_mod_cast mulBoundInProof_344 (t := t) hd1Impl
      push_cast at hA
      have t0 := (mulNonneg_10 N q d t).1
      have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hJImpl
  · show modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ (explicitBounds_29 N q d t : ℝ) * J
    exact (hF.hAddBound_7 g).trans (mul_le_mul_of_nonneg_right hPowEqU hJImpl)
  · exact hF.hMulBound_6 x
  · exact hF.hMulBound_10 g
  · fin_cases k
    · exact hI.hMulBound_15
    · exact hI.hSumBound
    · exact prodLeMul (by omega) hJImpl hI.hSumBound hF.hAddBound_7
    · exact hP.hAddBound_6
    · exact hP.hAddBound_5
    · exact hP.hMulBound_5
    · exact hP.hMulBound_7
    · exact hP.hMulBound_8

theorem detLeCard_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    modularFormCard.varLocalHeight (B f).det ≤ (N : ℝ) * N + N * Real.log (maxHouse B) := by
  have hH0 : 0 < maxHouse B := lt_of_lt_of_le one_pos (oneLeMaxHouse B)
  have differentiableOnEqExp : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (oneLeMaxHouse B)
  refine logBound_21 _ (by positivity) ?_
  have h := houseLeCard (B f) (fun i j => houseLeMaxHouse_2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (maxHouse B)) N, Real.exp_log hH0]
  exact mul_le_mul_of_nonneg_right (factorialLeExp_5 N) (pow_nonneg hH0.le _)

end Field

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
