module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamMatrixDetCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Integer
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4
open NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm UnivConditionCondition

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def maxInProof_55 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem oneLeMax_5 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ maxInProof_55 w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ maxInProof_55 w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem abvDistinct (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, hb0Impl, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' hb0Impl).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem aevalIdentity_244 {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem aevalIdentity_136 {F : Type} [Field F] (z : PointImpl K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [pointEq z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, addNePadicValRat z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, algebraMapInProof_2 z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem sizeLePow_6 {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ maxInProof_55 w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have toExtInProof_19 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have hprodImpl : ∏ i, M i = maxInProof_55 w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, maxInProof_55]
  rw [map_prod, ← hprodImpl, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (toExtInProof_19 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem aevalLeInl {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded g p) :
    w (aeval y p) ≤ maxInProof_55 w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine CorollariesLogCotangentCondition.sumLeM w _ _
    (pow_nonneg (zero_le_one.trans (oneLeMax_5 _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    CorollariesLogCotangentCondition.oneBound_25 w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * maxInProof_55 w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (sizeLePow_6 w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = maxInProof_55 w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem aevalLeSupport_3 {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded g p) :
    v (aeval y p) ≤ 2 ^ g * maxInProof_55 v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ maxInProof_55 v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (oneLeMax_5 _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * maxInProof_55 v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (sizeLePow_6 v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * maxInProof_55 v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem aevalIdentity_563 {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    algebraMapLam ω (comapEqValuation s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else sizeZMod ξ b β l := by
  unfold algebraMapLam comapEqValuation
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem lamIdentity_56 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    piFinsetIcc ω lam ξ b β i t = 1 ∨ piFinsetIcc ω lam ξ b β i t = 0 ∨
      ∃ j l, piFinsetIcc ω lam ξ b β i t = algebraMapLam ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [piFinsetIcc])
  · exact Or.inr (Or.inl (by simp [piFinsetIcc]))
  · exact Or.inr (Or.inl (by simp [piFinsetIcc]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [piFinsetIcc]⟩)

private theorem sizeZModEqBif (z : PointImpl K F) {b : Fin (r + 1)} (hABound_2 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    sizeZMod ξ b β l ∈ z.A ∧
      z.val (sizeZMod ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold sizeZMod
  cases β l
  · exact ⟨hABound_2 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (hABound_2 l), by rw [cond_true, cond_true, addNePadicValRat z (one_mem _) (hABound_2 l), valuationEqOne]⟩

private theorem boundedDegreeEqAeval_3 {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, MvPolynomialBoundedDegreeCondition_7 g c (ω.c a b l))
    (z : PointImpl K F) (hCNotMemAdjoin : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (hABound_2 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [hCNotMemAdjoin j, hABound_2 i]
  obtain ⟨h1, h2⟩ := aevalIdentity_136 z _ hx p
  rw [← hpe, aevalIdentity_244]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem rangeIdentity_11 (Φ : ω.DerivDerivationVolumeMinorData o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : PointImpl K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : LamMatrixDetCondition Φ lam q u₀ J) {b : Fin (r + 1)} (hValueNeZero_22 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (hLamMembership_4 : ∀ i t, piFinsetIcc ω lam ξ b β i t ∈ z.A)
    (hJA : ∀ τ : Fin Φ.n → Fin (r + 2), matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) *
      z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m))) := by
  have hprodImpl : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, piFinsetIcc ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, piFinsetIcc ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m)) :=
    fun τ => prodIdentity_4 z _ _ fun m _ => hLamMembership_4 _ _
  rw [hq b β hValueNeZero_22 hβ, (algebraMapEqSum z _ _ fun τ _ => mul_mem (hprodImpl τ).1 (hJA τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [algebraMapInProof_2 z (hprodImpl τ).1 (hJA τ), (hprodImpl τ).2]

private theorem mulBoundInProof_512 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨realInProof_3, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨realInProof_3, ?_⟩
  rw [hf]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem matrixLeadLeInl (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, MvPolynomialBoundedDegreeCondition_7 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hCNotMemAdjoin : ∀ j, algebraMap k K (c j) ∈ z.A)
    (hAMembership_2 : ∀ l, ξ l ∈ z.A) (hABound_2 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : LamMatrixDetCondition Φ (comapEqValuation s) q u₀ J) (hqA : q ∈ z.A)
    (hJA : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ maxInProof_55 w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (sizeZMod ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have hzo : w (z.val (ξ o)) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1, valuationEqOne, map_one]
  obtain ⟨b, hb, hArithmeticFunctionBound⟩ := abvDistinct (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have hAbvEqMemUniv : 1 ≤ w (z.val (ξ b)) := hzo.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hAbvEqMemUniv; linarith
  have hValueNeZero_22 : ξ b ≠ 0 := fun h => hzb (by rw [h, valueEqZero_2])
  have depGt_2 : ∀ l, ξ l / ξ b ∈ z.A := fun l => hABound_2 b l hValueNeZero_22
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [mvPolynomialIdentity_17 z (hAMembership_2 l) (hAMembership_2 b) (depGt_2 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, hAddIdentity_9⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [hAddIdentity_9]
    exact decide_eq_false fun h => h.1 hl
  have hMulEqAlgebraMap : ∀ l, w (z.val (sizeZMod ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (sizeZMod ξ b β l)) = 1) := by
    intro l
    rw [(sizeZModEqBif z depGt_2 β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [hAddIdentity_9]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [hAddIdentity_9]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := maxInProof_55 w.1 (fun j => z.val (algebraMap k K (c j)))
  have onePoint_30 : 1 ≤ ν ^ g := one_le_pow₀ (oneLeMax_5 _ _)
  have hform : ∀ j l, algebraMapLam ω (comapEqValuation s) ξ b β j l ∈ z.A ∧
      w (z.val (algebraMapLam ω (comapEqValuation s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, absoluteValueInProof_13, hPv⟩ := boundedDegreeEqAeval_3 hc z hCNotMemAdjoin depGt_2 (s j) l
    have locInProof_63 : (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (sizeZModEqBif z depGt_2 β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [valuationEqOne, map_one], (hMulEqAlgebraMap l).1]
    rw [aevalIdentity_563]
    refine ⟨mul_mem absoluteValueInProof_13 locInProof_63, ?_⟩
    rw [algebraMapInProof_2 z absoluteValueInProof_13 locInProof_63, map_mul, hPv]
    have hP := aevalLeInl w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans onePoint_30)
      _ = ν ^ g := mul_one _
  have mulLeAdd : ∀ i t, piFinsetIcc ω (comapEqValuation s) ξ b β i t ∈ z.A ∧
      w (z.val (piFinsetIcc ω (comapEqValuation s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases lamIdentity_56 (ξ := ξ) (comapEqValuation s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [valuationEqOne, map_one]; exact onePoint_30⟩
    · exact ⟨zero_mem _, by rw [valueEqZero_2, map_zero]; exact zero_le_one.trans onePoint_30⟩
    · exact hform j l
  have hexpImpl := rangeIdentity_11 Φ z hq hValueNeZero_22 hβ (fun i t => (mulLeAdd i t).1) fun τ => hJA b β τ hValueNeZero_22
  have realInProof_32 : 0 ≤ ν := zero_le_one.trans (oneLeMax_5 _ _)
  obtain ⟨τ, hτ⟩ := mulBoundInProof_512 w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (piFinsetIcc ω (comapEqValuation s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg realInProof_32 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (mulLeAdd _ _).2).trans (le_of_eq ?_)
      simp) hexpImpl
  exact ⟨b, β, τ, hValueNeZero_22, hτ, fun l hl o' ho' => hArithmeticFunctionBound (fun h0 => hl ((hMulEqAlgebraMap l).2 (by simp [h0]))) o' ho'⟩

theorem matrixLeadLeCard (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, MvPolynomialBoundedDegreeCondition_7 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hCNotMemAdjoin : ∀ j, algebraMap k K (c j) ∈ z.A)
    (hAMembership_2 : ∀ l, ξ l ∈ z.A) (hABound_2 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : LamMatrixDetCondition Φ (comapEqValuation s) q u₀ J) (hqA : q ∈ z.A)
    (hJA : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * maxInProof_55 v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) := by
  classical
  have hzo : v (z.val (ξ o)) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1, valuationEqOne, map_one]
  obtain ⟨b, hb, -⟩ := abvDistinct (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have hAbvEqMemUniv : 1 ≤ v (z.val (ξ b)) := hzo.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hAbvEqMemUniv; linarith
  have hValueNeZero_22 : ξ b ≠ 0 := fun h => hzb (by rw [h, valueEqZero_2])
  have depGt_2 : ∀ l, ξ l / ξ b ∈ z.A := fun l => hABound_2 b l hValueNeZero_22
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [mvPolynomialIdentity_17 z (hAMembership_2 l) (hAMembership_2 b) (depGt_2 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := maxInProof_55 v.1 (fun j => z.val (algebraMap k K (c j)))
  have onePoint_30 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (oneLeMax_5 _ _))
  have hform : ∀ j l, algebraMapLam ω (comapEqValuation s) ξ b β j l ∈ z.A ∧
      v (z.val (algebraMapLam ω (comapEqValuation s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, absoluteValueInProof_13, hPv⟩ := boundedDegreeEqAeval_3 hc z hCNotMemAdjoin depGt_2 (s j) l
    have locInProof_63 : (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (sizeZModEqBif z depGt_2 β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [valuationEqOne, map_one]
      · rw [(sizeZModEqBif z depGt_2 β l).2]
        exact hx l
    rw [aevalIdentity_563]
    refine ⟨mul_mem absoluteValueInProof_13 locInProof_63, ?_⟩
    rw [algebraMapInProof_2 z absoluteValueInProof_13 locInProof_63, map_mul, hPv]
    have hP := aevalLeSupport_3 v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans onePoint_30)
      _ = 2 ^ g * ν ^ g := mul_one _
  have mulLeAdd : ∀ i t, piFinsetIcc ω (comapEqValuation s) ξ b β i t ∈ z.A ∧
      v (z.val (piFinsetIcc ω (comapEqValuation s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases lamIdentity_56 (ξ := ξ) (comapEqValuation s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [valuationEqOne, map_one]; exact onePoint_30⟩
    · exact ⟨zero_mem _, by rw [valueEqZero_2, map_zero]; exact zero_le_one.trans onePoint_30⟩
    · exact hform j l
  have hexpImpl := rangeIdentity_11 Φ z hq hValueNeZero_22 hβ (fun i t => (mulLeAdd i t).1) fun τ => hJA b β τ hValueNeZero_22
  obtain ⟨τ, hτ⟩ := CorollariesLogCotangentCondition.cardBound_66 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (piFinsetIcc ω (comapEqValuation s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (mulLeAdd _ _).2).trans (le_of_eq ?_)
      simp) fun _ => hexpImpl
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, hValueNeZero_22, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end Corollaries.LogCotangent.GCondition_4
