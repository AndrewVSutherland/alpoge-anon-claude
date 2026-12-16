module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.PiFinsetIcc
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Integer
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UnivConditionCondition
open NumberField MvPolynomial Arithmetic.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def univImage_22 {n : ℕ} (ω : LogForms ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def subringInProof_187 {n : ℕ} (ω : LogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => sizeZMod ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      algebraMapLam ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def supportCard (ω : LogForms ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def matrixDet_9 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def LamMatrixDetCondition (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, piFinsetIcc ω lam ξ b β (J m) (τ m)) *
      matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m))

private theorem abvDistinct (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, hb0Impl, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' hb0Impl).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section IntermediateFieldAlgebraicClosure

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem coord_mem (l : Fin (r + 1)) : ξ l ∈ subringInProof_187 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem lamMembership_3 (l b : Fin (r + 1)) : ξ l / ξ b ∈ subringInProof_187 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem symbolGtZero (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    sizeZMod ξ b β l ∈ subringInProof_187 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem lamMemSubring (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    algebraMapLam ω lam ξ b β j l ∈ subringInProof_187 ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem algebraMapMemGen_2 (j : Fin n) (a : Fin ω.g) : lam j a ∈ univImage_22 ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem rangeNonneg {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ univImage_22 ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem lamIdentity_56 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    piFinsetIcc ω lam ξ b β i t = 1 ∨ piFinsetIcc ω lam ξ b β i t = 0 ∨
      ∃ j l, piFinsetIcc ω lam ξ b β i t = algebraMapLam ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [piFinsetIcc])
  · exact Or.inr (Or.inl (by simp [piFinsetIcc]))
  · exact Or.inr (Or.inl (by simp [piFinsetIcc]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [piFinsetIcc]⟩)

end IntermediateFieldAlgebraicClosure

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : PointImpl K F)
  (hG : ∀ g ∈ subringInProof_187 ω lam ξ, g ∈ z.A)
include hG

private theorem sizeZModEqValuationIdentity {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (sizeZMod ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := mvPolynomialIdentity_17 z (hG _ (coord_mem ω ξ lam l)) (hG _ (coord_mem ω ξ lam b)) (hG _ (lamMembership_3 ω ξ lam l b)) hb
  unfold sizeZMod
  cases β l
  · exact hq
  · rw [cond_true, cond_true, addNePadicValRat z (one_mem _) (hG _ (lamMembership_3 ω ξ lam l b)), valuationEqOne, hq]

private theorem lamMembership_4 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    piFinsetIcc ω lam ξ b β i t ∈ z.A := by
  rcases lamIdentity_56 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (lamMemSubring ω ξ lam b β j l)]

private theorem lamEqInteger (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (algebraMapLam ω lam ξ b β j l) = ∑ a, integerInProof_4 z hk (lam j a) *
      eval₂ (integerInProof_4 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (sizeZMod ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (lamMembership_3 ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => mvPolynomialIdentity_17 z (hG _ (coord_mem ω ξ lam i)) (hG _ (coord_mem ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (symbolGtZero ω ξ lam b β l)]
  have basisInProof_18 : z.val (if l ∈ ω.Λ b then (1 : K) else sizeZMod ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (sizeZMod ξ b β l) := by
    split_ifs
    exacts [valuationEqOne z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (mvPolynomialIdentity_3 z hk _ hq _).1
  unfold algebraMapLam
  rw [(algebraMapEqSum z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algebraMapInProof_2 z (mul_mem (hk _) (hP a)) hL, algebraMapInProof_2 z (hk _) (hP a), (mvPolynomialIdentity_3 z hk _ hq _).2, ← integerEqAlgebraMap,
    hqv, basisInProof_18]

end Values

private theorem rangeIdentity_11 (Φ : ω.DerivDerivationVolumeMinorData o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : PointImpl K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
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

section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F]

private theorem evalLeOne_5 {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have hmonImpl : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) hmonImpl

private theorem evalLeSupport_2 {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have hmonImpl : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) hmonImpl

private theorem sumLeCard_7 (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem powLeOne_27 (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end primeAlgebraicNumbers

theorem matrixLeadLeInl (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ subringInProof_187 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ univImage_22 ω lam, ∀ w : FinitePlace F, w ((R : F) * integerInProof_4 z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : LamMatrixDetCondition Φ lam q u₀ J) (hqA : q ∈ z.A)
    (hJA : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (sizeZMod ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have hzo : w (z.val (ξ o)) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1, valuationEqOne, map_one]
  obtain ⟨b, hb, hArithmeticFunctionBound⟩ := abvDistinct (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have hAbvEqMemUniv : 1 ≤ w (z.val (ξ b)) := hzo.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hAbvEqMemUniv; linarith
  have hValueNeZero_22 : ξ b ≠ 0 := fun h => hzb (by rw [h, valueEqZero_2])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, hAddIdentity_9⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [hAddIdentity_9]
    exact decide_eq_false fun h => h.1 hl
  have hMulEqAlgebraMap : ∀ l, w (z.val (sizeZMod ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (sizeZMod ξ b β l)) = 1) := by
    intro l
    rw [sizeZModEqValuationIdentity z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [hAddIdentity_9]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [hAddIdentity_9]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have hIsWeightedHomogeneousGtOne : w (R : F) ≤ 1 := CorollariesLogCotangentCondition.oneBound_25 w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have hform : ∀ j l, w ((R : F) ^ 2 * z.val (algebraMapLam ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [lamEqInteger z hG hk hzb β j l, Finset.mul_sum]
    refine CorollariesLogCotangentCondition.sumLeM w _ _ zero_le_one fun a _ => ?_
    refine powLeOne_27 w (hR _ (algebraMapMemGen_2 ω lam j a) w)
      (evalLeOne_5 w _ _ _ _ (fun m hm => hR _ (rangeNonneg ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (hMulEqAlgebraMap l).1
  have mulLeAdd : ∀ i t, w ((R : F) ^ 2 * z.val (piFinsetIcc ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases lamIdentity_56 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [valuationEqOne, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) hIsWeightedHomogeneousGtOne
    · rw [valueEqZero_2, mul_zero, map_zero]
      exact zero_le_one
    · exact hform j l
  have hexpImpl := rangeIdentity_11 Φ z hq hValueNeZero_22 hβ (lamMembership_4 z hG b β) (hJA b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => mulLeAdd _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) *
        z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [hexpImpl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := CorollariesLogCotangentCondition.existsExistsMaxImageUniv_2 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => hArithmeticFunctionBound (fun h0 => hl ((hMulEqAlgebraMap l).2 (by simp [h0]))) o' ho'⟩

theorem matrixLeadLeCard (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ subringInProof_187 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ univImage_22 ω lam, ∀ v : InfinitePlace F, v (integerInProof_4 z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : LamMatrixDetCondition Φ lam q u₀ J) (hqA : q ∈ z.A)
    (hJA : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * supportCard ω R) ^ Φ.n *
        v (z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) := by
  classical
  have hzo : v (z.val (ξ o)) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1, valuationEqOne, map_one]
  obtain ⟨b, hb, -⟩ := abvDistinct (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have hAbvEqMemUniv : 1 ≤ v (z.val (ξ b)) := hzo.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at hAbvEqMemUniv; linarith
  have hValueNeZero_22 : ξ b ≠ 0 := fun h => hzb (by rw [h, valueEqZero_2])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with hAddIdentity_9
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hform : ∀ j l, v (z.val (algebraMapLam ω lam ξ b β j l)) ≤ supportCard ω R := by
    intro j l
    have htermImpl : ∀ a, v (integerInProof_4 z hk (lam j a) *
        eval₂ (integerInProof_4 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (sizeZMod ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (integerInProof_4 z hk (lam j a)) ≤ R := hR _ (algebraMapMemGen_2 ω lam j a) v
      have hP : v (eval₂ (integerInProof_4 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (evalLeSupport_2 v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (rangeNonneg ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hR0Impl
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (sizeZMod ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [sizeZModEqValuationIdentity z hG hzb β l]
          exact hx l
      calc v (integerInProof_4 z hk (lam j a)) *
            v (eval₂ (integerInProof_4 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (sizeZMod ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) hR0Impl) hL (apply_nonneg v _)
            (mul_nonneg hR0Impl (mul_nonneg hS0 hR0Impl))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [lamEqInteger z hG hk hzb β j l]
    refine (sumLeCard_7 v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => htermImpl a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold supportCard
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ supportCard ω R := by
    unfold supportCard
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have mulLeAdd : ∀ i t, v (z.val (piFinsetIcc ω lam ξ b β i t)) ≤ supportCard ω R := by
    intro i t
    rcases lamIdentity_56 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [valuationEqOne, map_one]
      exact h1B
    · rw [valueEqZero_2, map_zero]
      linarith
    · exact hform j l
  have hexpImpl := rangeIdentity_11 Φ z hq hValueNeZero_22 hβ (lamMembership_4 z hG b β) (hJA b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) ≤ supportCard ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (piFinsetIcc ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, supportCard ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => mulLeAdd _ _
      _ = supportCard ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := CorollariesLogCotangentCondition.cardBound_66 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (piFinsetIcc ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)))) (supportCard ω R ^ Φ.n) ha
    (fun _ => hexpImpl)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end Corollaries.LogCotangent.UnivConditionCondition
