module
public import P.BombieriLangHeights.ExplicitHeights.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : PointImpl K F)

private theorem diteEqLeftOfEqTrueEqTrueEq {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem oneIdentity_101 : z.val 1 = 1 := by rw [diteEqLeftOfEqTrueEqTrueEq z (one_mem _)]; exact map_one z.φ

private theorem valueEqZero_112 : z.val 0 = 0 := by rw [diteEqLeftOfEqTrueEqTrueEq z (zero_mem _)]; exact map_zero z.φ

private theorem mulIdentity_138 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [diteEqLeftOfEqTrueEqTrueEq z ha, diteEqLeftOfEqTrueEqTrueEq z hc, diteEqLeftOfEqTrueEqTrueEq z (mul_mem ha hc), ← map_mul]; rfl

private theorem mulIdentityHaNe {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← mulIdentity_138 z ha ha', mul_inv_cancel₀ h0, oneIdentity_101]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem aevalIdentity_653 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let subsetAdjoinMemRangeSelf_2 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval subsetAdjoinMemRangeSelf_2 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval subsetAdjoinMemRangeSelf_2 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval subsetAdjoinMemRangeSelf_2 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ subsetAdjoinMemRangeSelf_2) = fun i => z.val (ξ i) := funext fun i => (diteEqLeftOfEqTrueEqTrueEq z (hξ i)).symm
  rw [diteEqLeftOfEqTrueEqTrueEq z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem cMembership (hG : ValuationCondition G) (hz : AlgOfSizeCondition (G g₁) y z) {c : K} (hc : AlgOfSize g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hvImpl⟩

theorem mulIdentity_588 (hG : ValuationCondition G) (hz : AlgOfSizeCondition (G g₁) y z) {a c : K}
    (ha : AlgOfSize g₁ y a) (hc : AlgOfSize g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  mulIdentity_138 z (cMembership z hG hz ha) (cMembership z hG hz hc)

theorem cMembershipNe (hG : ValuationCondition G) (hz : AlgOfSizeCondition (G g₁) y z) {c : K}
    (hc : AlgOfSize g₁ y c) (hci : AlgOfSize g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  mulIdentityHaNe z (cMembership z hG hz hc) (cMembership z hG hz hci) h0

end Value

section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]

private theorem oneBound_469 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem nIdentity_43 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem oneIdentity_107 (w : FinitePlace F) (S : ℝ) : evalNeTop w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [evalNeTop, h, ite_true]

omit [NumberField F] in
theorem sIdentity_92 (w : InfinitePlace F) (S : ℝ) : evalNeTop w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [evalNeTop, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := nIdentity_43 w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem aLeMul_6 (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ evalNeTop w.1 S * X) : a ≤ R * X := by
  rw [sIdentity_92, nIdentity_43] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem factorialBound_36 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (hNS : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN hNS
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (oneBound_469 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem factorialLeX (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (hNS : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ evalNeTop w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [oneIdentity_107, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (factorialBound_36 w hN hNS) ha).trans h

theorem oneIdentity_172 (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (hNS : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (oneBound_469 w N) (h ▸ factorialBound_36 w hN hNS)

end primeAlgebraicNumbers

private theorem aevalIdentity_669 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem aevalDistinct_14 {G : ℕ → ℕ} (hG : ValuationCondition G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (heightLeFinrank : SizedImpl P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ PairForm.AevalDegCondition P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    cMembership z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [PairForm.AevalDegCondition, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, oneIdentity_101, map_one] at h0
  have hMulti : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (mulIdentityHaNe z (hmem (heightLeFinrank.coord b).1) (hmem (heightLeFinrank.coord b).2) (P.x_ne b)).1
  have infinitePlaceInProof_41 : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, mulIdentity_138 z (hmem (heightLeFinrank.coord i).1) (hmem (heightLeFinrank.coord b).2), hinv, mul_comm]
  have hvalImpl :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [aevalIdentity_653 z _ (fun i => hmem (heightLeFinrank.ratio i b)) (P.g j)]
    simp only [infinitePlaceInProof_41]
    exact aevalIdentity_669 (P.homogeneous j) _ y
  have honeImpl : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [hvalImpl, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have hNeInProof : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, valueEqZero_112, map_zero] at honeImpl
    norm_num at honeImpl
  refine ⟨j, hNeInProof, ?_⟩
  rw [(cMembershipNe z hG hz (heightLeFinrank.form j b).1 (heightLeFinrank.form j b).2 hNeInProof).1, map_inv₀]
  exact inv_le_one_of_one_le₀ honeImpl

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
