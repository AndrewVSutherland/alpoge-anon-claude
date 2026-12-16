module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.DivisorialModels.PowBoundHg

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Real
open Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize pointEq algebraMapInProof_2 mvPolynomialIdentity_16)
open Arithmetic.DivisorialModels.LiftCondition_38 (pairIdentity_4 supportEqLogHeight logHeightLeFinrank_5)

namespace LiftCondition_38

theorem cardLePow {a : ℕ} {G : ℕ → ℕ} (hG : lamInProof a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.matrixEqFinitePlace g))

theorem quotOfSize_15 {a : ℕ} {G : ℕ → ℕ} (hG : lamInProof a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : IsTranscendenceBasisCondition a P T) (hf : QuotOfSizeMatrixDetCondition g P T m k f)
    (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) (i : Fin r) : QuotOfSize (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, hq0Impl, hpq⟩ := hf.2.2 i
  have hprodImpl : Bounded (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := boundedDegreeMembership_3 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => boundedDegreeMvPolynomial (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := boundedDegree_3 hq (boundedDegree_4 hprodImpl m)
  have hs : g + m * (P.n * 1) ≤ G g := cardLePow hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, boundedDegree (hs.trans' (by omega)) hp, boundedDegree hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero hq0Impl (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, pairIdentity_4 hD, inv_pow, div_inv_eq_mul]
    ring

theorem logLePow_2 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.powBoundInProof_6 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.bLePow i g
  have h1 : 2 ≤ G^[1] g := by have := hG.add_memInProof g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.addLeMax_3 (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have hSumLeSumIdentity : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.addLeMax_3 (up hSumLeSumIdentity le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have b1Impl : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.addLeMax_3 (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have hLocBoundIdentity : 2 * m ≤ G^[2] g := by omega
  have b2Impl : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.addLeMax_3 (up hLocBoundIdentity (by norm_num)) (by omega)
  have hZModIdentity_8 : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.addLeMax_3 (up a2' le_rfl) (up hZModIdentity_8 le_rfl)
  have hCardEqGcongr : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact hCardEqGcongr.trans (hS.le (by norm_num) le_rfl)

end LiftCondition_38

open LiftCondition_38 in
theorem powBoundHg : TowerFactorials.LiftCondition_38 := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have hitImpl : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using hitImpl 0 (by norm_num)
  have liftInProof_38 : G (G g) ≤ G' g := hitImpl 2 (by norm_num)
  have hDerivativeIdentity_2 : g ≤ G g := by simpa using hG.bLePow 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => algOfSize hDerivativeIdentity_2 (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have logHeightLeNum : ∀ x, QuotOfSize (G g) P.x x → AlgOfSize (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, AlgOfSize (G' g) (P.x ∘ T) (f i) :=
    fun i => algOfSize liftInProof_38 (logHeightLeNum _ (quotOfSize_15 hG hT hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (algOfSize hg' (hP.2.2.1 b))
  have hValuationBound : z.val 1 = 1 := by rw [pointEq z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, hValuationBound]
  have honeImpl : Bounded (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := boundedDegreeMvPolynomial_4 (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, QuotOfSize (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨p, q, hp, hq, hq0Impl, hpq⟩ := quotOfSize_15 hG hT hf hD i
    obtain ⟨hqA, hqv⟩ := mvPolynomialIdentity_16 z P.x hxz q
    obtain ⟨-, hpvImpl⟩ := mvPolynomialIdentity_16 z P.x hxz p
    have hinv : QuotOfSize (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, honeImpl, hq, hq0Impl, by rw [map_one, mul_inv_cancel₀ hq0Impl]⟩
    have hMulEqMatrix : (aeval P.x q)⁻¹ ∈ z.A := hz _ (algOfSize liftInProof_38 (logHeightLeNum _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have hNeInProof : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := algebraMapInProof_2 z hqA hMulEqMatrix
      rw [mul_inv_cancel₀ hq0Impl, hValuationBound, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← hpvImpl, ← algebraMapInProof_2 z hqA hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => logHeightLeFinrank_5 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with vecMulVecInProof_2
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with hAEqAdd
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← vecMulVecInProof_2, ← hAEqAdd] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have frInProof_2 := fun i => supportEqLogHeight hPL (z.val (f i))
  have hOneLeLog := fun l => supportEqLogHeight hPL (z.val (P.x (T l)))
  let S : Set (Place F) := (⋃ i, Function.support fun w : Place F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : Place F => log⁺ (w.norm (z.val (P.x (T l))))
  have hSfinImpl : S.Finite := (Set.finite_iUnion fun i => (frInProof_2 i).1).union (Set.finite_iUnion fun l => (hOneLeLog l).1)
  have hcSImpl : Function.support c ⊆ S := by
    intro w hw
    by_contra hwS
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hwS
    rw [hc w]
    simp [hwS.1, hwS.2]
  refine ⟨hSfinImpl.subset hcSImpl, ?_⟩
  have hSfLeMul : ∀ i, (Function.support fun w : Place F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑hSfinImpl.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have hSLeStep : ∀ l, (Function.support fun w : Place F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑hSfinImpl.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have hLeTransIdentity_17 : Function.support c ⊆ ↑hSfinImpl.toFinset := by rw [Set.Finite.coe_toFinset]; exact hcSImpl
  have s1 : ∑ w ∈ hSfinImpl.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (frInProof_2 i).2, finsum_eq_sum_of_support_subset _ (hSfLeMul i)]
  have s2 : ∑ w ∈ hSfinImpl.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (hOneLeLog l).2, finsum_eq_sum_of_support_subset _ (hSLeStep l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c hLeTransIdentity_17, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have shortInProof_3 : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := logLePow_2 hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [hAEqAdd]; exact_mod_cast shortInProof_3
  have isIntegralInProof_187 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hn0Impl : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg hn0Impl hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC isIntegralInProof_187

end Arithmetic.TowerFactorials
