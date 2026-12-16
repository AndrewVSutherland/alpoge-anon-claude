module
public import P.EffectiveHeightBounds.KappaConstants.ZeroLeOne

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic MvPolynomial OneLeExpHouseTheory

section Field
variable {F : Type} [Field F] [NumberField F]

private def matrixWittVector {d q : ℕ} (num : InfinitePlace F → Fin d) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  infinitePlaceInProof_42 (Function.invFun num ρ)

open Classical in
private def rangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem numIdentity_4 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (w : InfinitePlace F) : matrixWittVector num infinitePlaceInProof_42 (num w) = infinitePlaceInProof_42 w := by
  unfold matrixWittVector
  rw [Function.leftInverse_invFun hnum w]

private theorem rangeNumIdentity {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : rangeNum num c (num w) i = c w i := by
  unfold rangeNum
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem rangeNumEqZero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : rangeNum num c ρ i = 0 := by
  unfold rangeNum
  rw [if_neg hρ]

private theorem mulLeRangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hc2Impl : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ rangeNum num c ρ i ∧ rangeNum num c ρ i ≤ 1 := by
  unfold rangeNum
  split_ifs
  · exact ⟨hc2Impl _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def inlInr_68 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (finiteIndexInProof_15 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => mvPolynomialEqDet g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g,
      a, cc, gg, s₀, t₀] k

private theorem evalEqSubgroup_2 {N q d r₁ : ℕ} (z : InrCarrierCarrier N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvPolynomialInProof_134 (𝓞 F) j) = subgroupInProof_22 (fun b i => z (InrCarrierCarrier.y b i)) j := by
  unfold mvPolynomialInProof_134 subgroupInProof_22
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem evalEqZero_92 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = mvPolynomialEqDet g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, mvPolynomialEqDet g' ^ arithmeticRoth_7 N q t g' = (M : 𝓞 F) ^ kappa15 N q t)
    (h₁ : (M₀ : 𝓞 F) * subgroupInProof_22 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (subgroupInProof_22 y j₂ + (jjImpl : 𝓞 F) * subgroupInProof_22 y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : InrCarrierCarrier_2 N q d (kappa5 N t)) :
    eval (inlInr_68 B finiteIndexInProof_15 y ε θ mvPolynomialEqDet y' A a cc gg s₀ t₀) (mvPolynomialInProof_40 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, mvPolynomialInProof_111, inlInr_68]
  · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68]
  · fin_cases k
    · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68]
    · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68]
  · simp only [mvPolynomialInProof_40, mvPolynomialInProof_65, mvPolynomialInProof_111, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, inlInr_68]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvPolynomialInProof_40, mvPolynomialInProof_65, mvPolynomialInProof_131, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, inlInr_68]
      exact sub_eq_zero.2 hA
    · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68, evalEqSubgroup_2, h₁]
    · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68, evalEqSubgroup_2, h₂]
    · simp [mvPolynomialInProof_40, mvPolynomialInProof_65, inlInr_68, hb]

end Field

private theorem mulNonneg_6 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (kappa13 N q d t : ℝ)) ∧ 1 / (2 * (kappa13 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (kappa13 N q d t : ℝ)) * kappa13 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (kappa13 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ kappa13 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem mulBoundInProof_237 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem powBoundInProof_929 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem mulBoundInProof_230 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem addBound_447 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ kappa21 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := mulBoundInProof_230
  unfold kappa21
  nlinarith [Nat.zero_le (kappa11 N q d t * kappa13 N q d t),
    Nat.zero_le (kappa15 N q t * kappa20 N q t * (8 * d * N + 8))]

private theorem unfoldSumLeSumLe {N q t : ℕ} (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * kappa5 N t := by simp
  unfold arithmeticRoth_7 kappa15
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = kappa9 N q t * N * kappa5 N t := by ring

private theorem addBound_349 {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * kappa5 N t ≤ kappa15 N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < kappa5 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * kappa5 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * kappa5 N t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have e3Impl : N * kappa5 N t ≤ N * N * (kappa8 N q * kappa5 N t) :=
    calc N * kappa5 N t ≤ N * kappa5 N t * (N * kappa8 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * kappa5 N t) := by ring
  unfold kappa15 kappa9
  calc N * N + kappa6 N q + N * kappa5 N t ≤ 3 * (N * N * (kappa8 N q * kappa5 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * kappa5 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * kappa5 N t := by ring

private theorem addLeCountablePolynomial_2 (spanBoundSubmodule cN countablePolynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (hh1Impl : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ countablePolynomial N q d t u * hh) :
    1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d + (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + L +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u * hh := by
  have hg := addBound_349 (q := q) (t := t) hN
  have hnatImpl : N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + countablePolynomial N q d t u ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold kappa23
    nlinarith [Nat.zero_le (kappa13 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d) * countablePolynomial N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * spanBoundSubmodule N q d t u)]
  have hPowIdentity_27 : ((N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + countablePolynomial N q d t u : ℕ) : ℝ) ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u := by
    exact_mod_cast hnatImpl
  push_cast at hPowIdentity_27 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((kappa13 N q d t : ℝ) + 1) * d + kappa6 N q + N * kappa5 N t := by positivity
  have k1Impl := le_mul_of_one_le_right hC hh1Impl
  have k2Impl := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (kappa5 N t : ℝ) + kappa15 N q t)
  have k3 := mul_le_mul_of_nonneg_right hPowIdentity_27 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorialLeExp_5 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem powBoundInProof_817 {N q d t : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {ElimInlCondition : ℝ} (realInProof_33 : (N : ℝ) ≤ ElimInlCondition) (supportCoeff_37 : (kappa11 N q d t : ℝ) ≤ ElimInlCondition) (heR : (kappa13 N q d t : ℝ) ≤ ElimInlCondition)
    (hLogLeR : (kappa21 N q d t : ℝ) ≤ ElimInlCondition) (hLe_129 : 10 ≤ ElimInlCondition) (l : InrCarrierCarrier N q d (kappa5 N t)) :
    inlInr_10 N q d t c' h' l ≤ 5 * ElimInlCondition ^ 2 := by
  have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := mulNonneg_6 N q d t
  have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq0Impl : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hMatrixNonneg : (kappa11 N q d t : ℝ) * kappa13 N q d t ≤ ElimInlCondition ^ 2 := by
    rw [sq]; exact mul_le_mul supportCoeff_37 heR he0 (by linarith)
  have hPowEqSqSqrt_2 : ElimInlCondition ≤ ElimInlCondition ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hlAImpl : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast powBoundInProof_929 N q d t
    push_cast at hlAImpl
    have k1Impl := mul_le_mul_of_nonneg_left hs hl
    have hNsImpl : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith

private theorem powLePowRightLe_3 {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : InrCarrierCarrier N q d (kappa5 N t)) : inlInr_10 N q d t c' h' l ≤ kappa22 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10Impl⟩ := nBound_10 N q d t u
  have hB2 : 5 * zeroLeOne N q d t u ^ 2 ≤ 20 * zeroLeOne N q d t u ^ 4 := by
    have : zeroLeOne N q d t u ^ 2 ≤ zeroLeOne N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hValueEqZero_15 : 5 * (zeroLeOne N q d t u : ℝ) ^ 2 ≤ kappa22 N q d t u := by
    exact_mod_cast hB2.trans (powBoundInProof_292 N q d t u)
  exact (powBoundInProof_817 hN hd1Impl hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h10Impl) l).trans hValueEqZero_15

private theorem addLePow_43 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (h10Impl : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have coeffInProof_53 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have realInProof_35 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem addBound_436 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      kappa22 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10Impl⟩ := nBound_10 N q d t u
  exact (addLePow_43 hN hq hd hA he h10Impl).trans (powBoundInProof_292 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem prodLeMul {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJImpl : 0 ≤ J) {ψ : 𝓞 F} {mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F}
    (hψ : modularFormCard.varLocalHeight ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ (8 * d * N + 8) * J) :
    modularFormCard.varLocalHeight (ψ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g) ≤ (kappa21 N q d t : ℝ) * J := by
  have hsum : ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g) ≤
      (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g)
        ≤ ∑ _g : InrCarrier_2 N q (kappa5 N t), (kappa15 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (powLeMul _ _).trans (mul_le_mul (by exact_mod_cast unfoldSumLeSumLe g)
            (hu g) (valueNonneg_7 _) (Nat.cast_nonneg _))
      _ = (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [InrCarrier_2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, kappa20]
          push_cast
          ring
  have hle := (mulLeAdd_3 ψ _).trans (add_le_add hψ ((prodLeCard _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := mulNonneg_6 N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
      (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8) ≤ kappa21 N q d t := by
    unfold kappa21
    push_cast
    have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
    have hMatrixNonneg : (0 : ℝ) ≤ kappa11 N q d t * kappa13 N q d t := mul_nonneg hA0Impl he0
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc modularFormCard.varLocalHeight (ψ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J +
        (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
        (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (kappa21 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hJImpl

private theorem inlInrLeRangeNum {N q d t u : ℕ} (hN : 2 ≤ N) (hd1Impl : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {infinitePlaceInProof_42 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (hJImpl : 0 ≤ J) (hI : MatrixInfinitePlaceNumNumData N q d t B infinitePlaceInProof_42 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F}
    {y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F} {M : ℤ}
    (hF : MatrixFinitePlaceNumData N q d t B T a y o J mvPolynomialEqDet y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {jjImpl : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : PMembershipSubgroupNumData N q d t u y o' J j₁ j₂ jjImpl M₀ a' cc gg s₀ t₀ h') (l : InrCarrierCarrier N q d (kappa5 N t)) :
    modularFormCard.varLocalHeight (inlInr_68 B (matrixWittVector num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ l) ≤
      inlInr_10 N q d t (rangeNum num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hPowEqU : ((8 * d * N + 8 : ℕ) : ℝ) ≤ kappa21 N q d t := by exact_mod_cast addBound_447 (q := q) (t := t) (by omega)
  push_cast at hPowEqU
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show modularFormCard.varLocalHeight (y b i) ≤ 2 * J
    have h8Impl : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hAddBound_8 b i]
  · exact hI.hAddBound_9 ρ
  · show modularFormCard.varLocalHeight (ε ρ * ∑ j, B (matrixWittVector num infinitePlaceInProof_42 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + rangeNum num c ρ i + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [numIdentity_4 hI.inj, rangeNumIdentity hI.inj]
      exact hI.hNumBound_2 w i b
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33, rangeNumEqZero c hρ, add_zero]
      exact mul_nonneg (by positivity) hJImpl
  · show modularFormCard.varLocalHeight (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, rangeNum num c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [rangeNumIdentity hI.inj]
      exact hI.hNumLeAdd w
    · rw [hI.zero ρ hρ, zero_mul, valueEqZero_33]
      simp only [rangeNumEqZero c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast mulBoundInProof_237 (t := t) hd1Impl
      push_cast at hA
      have t0 := (mulNonneg_6 N q d t).1
      have hA0Impl : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hJImpl
  · show modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ (kappa21 N q d t : ℝ) * J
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

private theorem detLeCard_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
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

theorem countablePolynomialHNsubH : CountablePolynomialCondition := by
  intro spanBoundSubmodule cN countablePolynomial haveILimUnder onePointData sigmaInProof_5 countablePolynomialHNsubH_4 countablePolynomialHNsubH_3 hNsubH N q d t u hN F _ _ hd B hdetImpl T infinitePlaceInProof_42 submoduleZMod_2 y hli c a J hc1 hc2Impl
    mulLeAdd hT2Impl hLogBound_63 hordImpl hinf hfin hvol hJImpl ξ hξ hGt_13 hOrderEmbOfFin_3
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (oneLeMaxHouse B)
  have hh1Impl : 1 ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have logDiscr_22 : Real.log (maxHouse B) ≤ logDiscr_3 B - 1 := by unfold logDiscr_3; linarith
  have hY : spanBoundSubmodule N q d t u + cN N q d t u + countablePolynomial N q d t u + 1 ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold kappa23; exact Nat.le_mul_of_pos_left _ (by positivity)
  have frameCondition_2 : 4 ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold kappa23
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u → (k : ℝ) * logDiscr_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hJImpl
  have extInProof_18 : 4 ≤ J := by
    have hCountablePolynomialIdentity : (4 : ℝ) ≤ kappa23 spanBoundSubmodule cN countablePolynomial N q d t u := by exact_mod_cast frameCondition_2
    nlinarith
  have hJ0Impl : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := haveILimUnder N q d t u hN F hd B hdetImpl infinitePlaceInProof_42 y hli c J hc1 hc2Impl hinf (hcF _ (by omega))
  obtain ⟨mvPolynomialEqDet, y', A, M, hF⟩ :=
    onePointData N q d t u hN F hd B hdetImpl T submoduleZMod_2 y hli a J mulLeAdd hT2Impl hLogBound_63 hordImpl hfin hI.hAddBound_8 (hcF _ (by omega))
  obtain ⟨j₁, j₂, jjImpl, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    sigmaInProof_5 N q d t u hN F hd B y hli J hI.hAddBound_8 (hcF _ (by omega)) ξ hξ hGt_13 hOrderEmbOfFin_3
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk0Impl : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hByIdentity_107 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hk0Impl.le hneg.le
    linarith [hP.h_pos]
  have cardInProof_126 : intLogHeight M ≤ J := hF.hOBound_2.trans (hcF _ (by omega))
  have hcP : intLogHeight M₀ ≤ J := hP.hOBound.trans (hcF _ (by omega))
  have hsize := inlInrLeRangeNum hN hd1Impl hJ0Impl hI hF hP
  refine ⟨inlInr_68 B (matrixWittVector num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀, matrixWittVector num infinitePlaceInProof_42, M, M₀, jjImpl, j₁, j₂,
    rangeNum num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      cbImpl := mulLeRangeNum num hc1 hc2Impl
      hb := hByIdentity_107
      valuationNeZeroIffLe := hP.valuationNeZeroIffLe
      valueNeZero_11 := hP.valueNeZero_11
      mvPolynomialIffValuation := ?_
      ne := ?_
      small := ?_ }
  · exact evalEqZero_92 B (matrixWittVector num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ M M₀ jjImpl j₁ j₂ hF.hSumEqPow hF.hUnivEqPow
      hP.pMembership hP.totalDegreeEqZero_2 hP.cardMemIdeal
  · intro x m
    refine logBound_21 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (houseLeSupportHouse_2 _ m).trans ((supportHouseLeMul hN B (matrixWittVector num infinitePlaceInProof_42) M M₀ jjImpl hP.valuationNeZeroIffLe j₁ j₂ x).trans
      ((mulLeExp_4 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (addLeCountablePolynomial_2 spanBoundSubmodule cN countablePolynomial (by omega) hh1Impl logDiscr_22 hF.hOBound_2 hP.hOBound))))
  · exact powLePowRightLe_3 hN hd1Impl (mulLeRangeNum num hc1 hc2Impl) hByIdentity_107 hP.h_le
  · have hValueEqZero_15 : ∀ n : ℕ, n ≤ kappa22 N q d t u → (n : ℝ) * J ≤ kappa22 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJ0Impl
    obtain ⟨hNB, -, hdB, -, -, hwB, h10Impl⟩ := nBound_10 N q d t u
    have hDistBound_9 : d * kappa21 N q d t ≤ kappa22 N q d t u := by
      have := powBoundInProof_292 N q d t u
      have h2 : d * kappa21 N q d t ≤ zeroLeOne N q d t u * zeroLeOne N q d t u := Nat.mul_le_mul hdB hwB
      have h3 : zeroLeOne N q d t u * zeroLeOne N q d t u ≤ zeroLeOne N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hDLeN : 2 * d * N ≤ kappa22 N q d t u := by
      have := powBoundInProof_292 N q d t u
      have h2 : d * N ≤ zeroLeOne N q d t u * zeroLeOne N q d t u := Nat.mul_le_mul hdB hNB
      have h3 : zeroLeOne N q d t u * zeroLeOne N q d t u ≤ zeroLeOne N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : inlInr_68 B (matrixWittVector num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ (comapIdentity_9 0) =
          (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g := rfl
      rw [hz]
      have hφ : modularFormCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g) ≤ (kappa21 N q d t : ℝ) * J :=
        hsize (InrCarrierCarrier.existsMatrixTrace)
      have finsuppSingle_54 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
      have hu0 : ∀ g, Algebra.norm ℤ (mvPolynomialEqDet g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.valueNeZero_17 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (mvPolynomialEqDet g) : ℤ) : ℝ) ^ arithmeticRoth_7 N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| +
          ∑ g, (arithmeticRoth_7 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| ≤
          intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g)) := by
        refine le_trans (le_of_eq ?_) (logBound_61 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast finsuppSingle_54)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, countablePolynomialHNsubH_4 N q d t u _ _ _ _ _ J hN hd1Impl (by linarith) hvol hI.realInProof_23 hF.mvPolynomialInProof_4 hsum⟩
      calc intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g))
          ≤ d * modularFormCard.varLocalHeight ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g) := (hNsubH d F hd _).1
        _ ≤ d * ((kappa21 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * kappa21 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDistBound_9
    | succ j =>
      have hz : inlInr_68 B (matrixWittVector num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ (comapIdentity_9 (j + 1)) = cc := rfl
      rw [hz]
      have hcc0 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
      refine ⟨?_, countablePolynomialHNsubH_3 N q d t u h' _ J hN hd1Impl (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (logBound_61 _)) (j + 1) (by omega) hj⟩
      have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Impl
      calc intLogHeight (Algebra.norm ℤ cc) ≤ d * modularFormCard.varLocalHeight cc := (hNsubH d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDLeN
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero) hP.hValueNeZero_5) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
    · exact Algebra.norm_ne_zero_iff.2 hP.hValueNeZero_2
    · exact Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hdetImpl f)
  · show intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ kappa22 N q d t u * J
    have h1 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) (Algebra.norm ℤ gg)
    have h6Impl := prodLeSum_2 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
    obtain ⟨-, -, t2⟩ := mulNonneg_6 N q d t
    have b1Impl : intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.hSumBound.trans ?_) hd0Impl)
      refine mul_le_mul_of_nonneg_right ?_ hJ0Impl
      nlinarith
    have b2Impl : intLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hMulBound_5 hd0Impl)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have b3Impl : intLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Impl)) hd0Impl)
    have fieldRangeInProof_3 : Real.log (maxHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have phiInProof : ∑ f, intLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, intLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((detLeCard_3 B f).trans (by
                have := mul_le_mul_of_nonneg_left fieldRangeInProof_3 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hd0Impl)
        _ = _ := by simp
    have hMulDistinct_2 : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ kappa22 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (addBound_436 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hMulDistinct_2 hJ0Impl
    linarith only [h1, h2, h3, h4, h5, h6Impl, b1Impl, b2Impl, b3Impl, phiInProof, cardInProof_126, hcP, e1, e2]

end Arithmetic.Roth.Subspace
