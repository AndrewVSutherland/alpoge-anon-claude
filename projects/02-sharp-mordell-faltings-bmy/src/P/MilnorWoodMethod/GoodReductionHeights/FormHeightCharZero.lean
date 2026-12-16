import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Set Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem modelGen {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (Model k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem intermediateFieldIdentity_76 {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def inlInr_132 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : GenIndexLocRedData k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.integralIdentity b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.integralIdentity b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem rMembership_15 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : GenIndexLocRedData k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, inlInr_132 A t i ∈ R) : A.SignIdentityWittVectorCondition R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [MvPolynomialAevalCondition.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem valuationEqUnder (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [MvPolynomialAevalCondition.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simp only [MvPolynomialAevalCondition.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem valueEqZero_2 (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  simp only [MvPolynomialAevalCondition.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem valuationNeZero (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := algebraMapInProof_2 φ hs hs'
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

private theorem detIdentityIdentity_34 {d : ℕ} (w : Fin d → K) (φ : MvPolynomialAevalCondition R) :
    detIdentity (φ.inlIdentity (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + detIdentity (φ.inlIdentity w) := by
  simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, valueEqZero_2, valuationEqOne]
  simp

end Points

private theorem detIdentityBound_8 [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : GenIndexLocRedData k y' n) {R : Subalgebra k K} (hR : PosMatrixSubData R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, DominatesImpl k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ≤ C * detIdentity (φ.inlIdentity y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have periodPair : detIdentity (φ.inlIdentity fun a => y a ^ e) ≤ (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by
    calc detIdentity (φ.inlIdentity fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, valuationEqUnder φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), detIdentity (φ.inlIdentity y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.inlIdentity y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by simp
  have hN : 0 ≤ detIdentity (φ.inlIdentity fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [algebraMapInProof_2 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, valuationEqOne, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * detIdentity (φ.inlIdentity fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * detIdentity (φ.inlIdentity fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * detIdentity (φ.inlIdentity y) ^ e) :=
        mul_le_mul_of_nonneg_left periodPair (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by ring

private theorem effectiveFormInlIdentity [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = MvPolynomialAevalCondition.inlIdentity ξ) (hmodImpl : U.MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val s))
    (hNeInProof : U.Ω.Nonempty) (hs : ∀ φ : MvPolynomialAevalCondition R, φ.val s ≠ 0) (hy : ∀ φ : MvPolynomialAevalCondition R, 1 ≤ detIdentity (φ.inlIdentity y))
    (hC : ∀ φ : MvPolynomialAevalCondition R, ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity ξ)) ≤ C * detIdentity (φ.inlIdentity y) ^ e) :
    U.EffectiveFormImpl ((e : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (MvPolynomialAevalCondition.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (hmodImpl.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < detIdentity (MvPolynomialAevalCondition.inlIdentity y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + detIdentity (U.p x) := by
      have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hexpImpl : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y) - U.α) : MvPolynomialAevalCondition R → ℝ) x) =
        detIdentity (MvPolynomialAevalCondition.inlIdentity y x) ^ e / (1 + detIdentity (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, maxLeRange, SpaceMvPolynomialIsCoveringMapOnData.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [hexpImpl, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := hNeInProof
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

private theorem oneLeValuation_13 (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (hZImpl : Z ≠ 0)
    (hOMembership_10 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (hOMembership_10 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem formHeightCharZero_2 : SystemConditionCondition_4 := by
  intro hG analyticAtInProof_74 formHeightInProof_22 hClosedBallCons hclosedInProof depthInProof_20 hTB formHeightImpl k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, hNeInProof, hdom, htow⟩ := hP
  obtain ⟨b4Impl, realInProof_35⟩ := ((hG.aevalEqPolynomial k K n).2 D).1 P.len (P.w 4) halg
  have htrImpl : HasTrdeg k K n := ⟨_, realInProof_35⟩
  have hBaseChangeIdentity_3 : Nonempty (Model k K) := modelGen (P.w 4)
  obtain ⟨A, a, l, elimSym_2⟩ := analyticAtInProof_74 k K n P hBaseChangeIdentity_3 htrImpl hNeInProof hdom
  obtain ⟨c, hglue, hHglue, hHglue_2⟩ := formHeightInProof_22 k K n P A a l elimSym_2
  have hjacImpl : arithmeticEqMvPolynomial A.D (P.w 4 ∘ b4Impl) ≠ 0 := (((hG.aevalEqPolynomial k K n).2 A.D).2.1 htrImpl _).1 realInProof_35
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have algebraMapSubscheme : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [intermediateFieldIdentity_76]; exact halg
  obtain ⟨s, e', hs, hFactorialBoundLen⟩ := hG.factorialBound k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) algebraMapSubscheme
  obtain ⟨T, hT⟩ := htow n A.submonoidEndRes
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (arithmeticEqMvPolynomial A.D (P.w 4 ∘ b4Impl))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.cardBoundBGt k K _ n A.submonoidEndRes A.D (inlInr_132 A t) hBaseChangeIdentity_3 A.basis A.dual
  obtain ⟨hElimIdentity_2, ht⟩ := rMembership_15 A t R hu
  have hLogLeR : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have hSMemR : s ∈ R := ht (.inr (.inr (.inr 0)))
  have hRMembership_3 : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have hjR : (arithmeticEqMvPolynomial A.D (P.w 4 ∘ b4Impl))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, matrixZMod_46, hdetImpl⟩, dualNumber_35, hInlIdentityIdentity⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) hLogLeR
  have hIsTranscendenceBasisEqBy_3 := hTB k K n c P A a l R U elimSym_2 hglue hHglue hHglue_2 hElimIdentity_2 hLogLeR hU hm B hn matrixZMod_46 hdetImpl dualNumber_35
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (hLogLeR 4 p).1) i) i
  obtain ⟨C, hC⟩ := detIdentityBound_8 A hU.normLeEval hyR hElimIdentity_2.1 hSMemR hFactorialBoundLen
  have hContDiffEqContDiffId : ∀ φ : MvPolynomialAevalCondition R, 0 ≤ detIdentity (φ.inlIdentity (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have hContinuousEqBy : maxLeRange (MvPolynomialAevalCondition.inlIdentity (R := R) y) = P.factorialBound := funext fun φ => by
    exact congrArg Real.log (detIdentityIdentity_34 (P.w 4) φ)
  have hbig : U.EffectiveFormImpl ((e' : ℝ) • P.factorialBound - U.α) := hContinuousEqBy ▸ effectiveFormInlIdentity U A.submonoidEndRes y hU.proj (hU.detIdentityZeroLeOne s hSMemR)
    hU.dimKer.2.nonempty (fun φ => valuationNeZero φ hSMemR hRMembership_3 hs)
    (fun φ => by rw [detIdentityIdentity_34 (P.w 4) φ]; linarith [hContDiffEqContDiffId φ]) hC
  have hLe : U.Le 0 P.factorialBound := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, FilterCondition_2.factorialBound]; exact Real.log_nonneg (by linarith [hContDiffEqContDiffId φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (fieldEquivMatrixCondition A U c (integralIdentity_3 A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.vEqAlgebraicIndependent 4) + P.factorialBound := by
    funext φ
    simp only [target, FilterCondition_2.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have hNInProof_4 : U.EffectiveFormImpl (target A P a U c M j e 1) := by
    rw [htarget]; exact hclosedInProof n e' M e (MvPolynomialAevalCondition R) U _ _ _ hU.dimKer hIsTranscendenceBasisEqBy_3.1 hInlIdentityIdentity hLe hbig
  have hind := (hG.projection k K n R U A.submonoidEndRes (P.w 4 ∘ b4Impl) A.D hU (fun i => (hLogLeR 4 _).1) hjacImpl hjR).1
  obtain ⟨g, hg, hg0⟩ := depthInProof_20 n P.len (MvPolynomialAevalCondition R) U (fun i => MvPolynomialAevalCondition.val (P.w 4 i)) b4Impl _ hU.dimKer
    (fun i => hU.detIdentityZeroLeOne _ (hLogLeR 4 i).1) hind (hIsTranscendenceBasisEqBy_3.2 M j e 1).1 hNInProof_4
  have hTarget : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + sNeMass (fun i => MvPolynomialAevalCondition.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have hvImpl : (fun i => MvPolynomialAevalCondition.val (P.w 4 i) φ) = MvPolynomialAevalCondition.inlIdentity (P.w 4) φ := rfl
    simp only [target, FilterCondition_2.factorialBound, sNeMass, hvImpl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hTarget] at hg
  obtain ⟨f, hf, hform⟩ := formHeightImpl k K n c P A a l R U elimSym_2 hglue hHglue hHglue_2 hElimIdentity_2 hLogLeR hU hm (M + 1) j e (n + 2)
    ⟨g, (hIsTranscendenceBasisEqBy_3.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.aevalEqPolynomial k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨b0Impl, hb0Impl⟩ := hglue.1 O hO
  have hz := fun i => (A.chartImpl b0Impl).2.mem i
  obtain ⟨u, hu1, hu2⟩ := hClosedBallCons k K n (A.z b0Impl) (a b0Impl) A.D O (fun i => ⟨hb0Impl _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun ElimInlCondition hB1 hOneBound_30 analyticAtInProof p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := elimSym_2 b0Impl
    exact oneLeValuation_13 O (P.w 2) (P.w 3) (l b0Impl 2) (l b0Impl 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => hb0Impl _ ((hl 3).2 j)) (hb0Impl _ hq) hd
  · obtain ⟨l', hl'⟩ := hform O b0Impl hb0Impl ElimInlCondition hB1 hOneBound_30 analyticAtInProof p
    refine ⟨l', ?_⟩
    have hvImpl : O.valuation (integralIdentity_3 A a b0Impl) = O.valuation (eNNReal_2 A.D u) := hu2.symm
    calc O.valuation (P.w 0 analyticAtInProof ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 analyticAtInProof ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * ElimInlCondition ^ (n + 2) * O.valuation (integralIdentity_3 A a b0Impl) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * ElimInlCondition ^ (n + 2) * O.valuation (eNNReal_2 D u) ^ (M + 1) := by
          rw [hlv u, hvImpl, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end Arithmetic.MilnorWood.Cone
