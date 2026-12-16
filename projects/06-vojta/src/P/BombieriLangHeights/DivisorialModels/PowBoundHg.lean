module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.LogNonneg
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Real
open Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize quotOfSize pointEq algebraMapInProof_2 mvPolynomialIdentity_16 addBound_4
  powBoundInProof_6 addLeMax_3)

namespace LiftCondition_38

theorem pairIdentity_4 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) :
    P.matrixDet (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.aevalEqPolynomial j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.matrixDet, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem addBound_6 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem cardLePow {G : ℕ → ℕ} (hG : ValuationCondition G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem quotOfSize_15 {G : ℕ → ℕ} (hG : ValuationCondition G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m k f) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) (i : Fin N) :
    QuotOfSize (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hf.2.2 i
  have hprodImpl : Bounded (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := boundedDegreeMembership_3 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => boundedDegreeMvPolynomial (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := boundedDegree_3 hb (boundedDegree_4 hprodImpl m)
  have hs : g + m * (P.n * 1) ≤ G g := cardLePow hG (by have := hf.2.1; omega)
    (by have := addBound_6 hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, boundedDegree (hs.trans' (by omega)) ha, boundedDegree hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero hb0Impl (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, pairIdentity_4 hD, inv_pow, div_inv_eq_mul]
    ring

theorem supportEqLogHeight (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : Place F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : Place F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, hprodImpl, -, hFinrankIdentity⟩ := hPL F
  have h1 : ∀ w : Place F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [Place.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (hprodImpl a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have hNeInProof : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, hFinrankIdentity (Fin 2) ![a, 1] hNeInProof]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem logHeightLeFinrank_5 {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end LiftCondition_38

open LiftCondition_38 in
theorem powBoundHg : LiftCondition_38 := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have hitImpl : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (powBoundInProof_6 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using hitImpl 0 (by norm_num)
  have liftInProof_38 : G (G g) ≤ G' g := by simpa using hitImpl 2 (by norm_num)
  have hDerivativeIdentity_2 : g ≤ G g := (Nat.le_add_right g 2).trans (addBound_4 hG g)
  let E : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => algOfSize hDerivativeIdentity_2 (hP.2.2.1 b)
  have logHeightLeNum : ∀ x, QuotOfSize (G g) P.x x → AlgOfSize (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, AlgOfSize (G' g) (P.x ∘ T) (f i) :=
    fun i => algOfSize liftInProof_38 (logHeightLeNum _ (quotOfSize_15 hG hf hD i))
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
    obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := quotOfSize_15 hG hf hD i
    obtain ⟨hMem_21, hbv⟩ := mvPolynomialIdentity_16 z P.x hxz b
    obtain ⟨-, hav⟩ := mvPolynomialIdentity_16 z P.x hxz a
    have hinv : QuotOfSize (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, honeImpl, hb, hb0Impl, by rw [map_one, mul_inv_cancel₀ hb0Impl]⟩
    have hMulEqMatrix : (aeval P.x b)⁻¹ ∈ z.A := hz _ (algOfSize liftInProof_38 (logHeightLeNum _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have hNeInProof : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := algebraMapInProof_2 z hMem_21 hMulEqMatrix
      rw [mul_inv_cancel₀ hb0Impl, hValuationBound, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← algebraMapInProof_2 z hMem_21 hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => logHeightLeFinrank_5 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with vecMulVecInProof_2
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with hAEqAdd
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := addBound_6 hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((addBound_4 hG g).trans (powBoundInProof_6 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (addLeMax_3 hG (h2 N (by omega)) hA2).2
  have a2 := (addLeMax_3 hG a1 ((h2 (P.M + 1) (by omega)).trans (powBoundInProof_6 hG (by norm_num) g))).2
  have b1Impl := (addLeMax_3 hG (h2 2 (by omega)) (h2 m (by omega))).2
  have b2Impl := (addLeMax_3 hG b1Impl ((h2 P.n (by omega)).trans (powBoundInProof_6 hG (by norm_num) g))).2
  have c1 := (addLeMax_3 hG a2 b2Impl).1
  have shortInProof_3 : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (hitImpl 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [hAEqAdd]; exact_mod_cast shortInProof_3
  have isIntegralInProof_187 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hn0Impl : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg hn0Impl hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC isIntegralInProof_187

end Arithmetic.DivisorialModels
