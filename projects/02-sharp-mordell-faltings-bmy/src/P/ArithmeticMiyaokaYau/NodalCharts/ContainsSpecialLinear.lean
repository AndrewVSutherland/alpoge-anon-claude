import P.CurvesOverFunctionFields.SlopeInequality.NeBotOfLeNeBotNotLeIffExists
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.PluriformReduction.SubmoduleCompletionVertex

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves

namespace SubgroupEquivBoxPminData

theorem aLeC {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem isOpenMemTarget {ν : FieldPointAbsoluteValueStrictData L t → F → NNReal} {V : Submodule Ω F} (h0 : integralIdentity_2 ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : FinrankIntegralIdentityCondition ν V a₀) : ∃ a ≤ a₀, FinrankIntegralIdentityCondition ν V a ∧ ¬FinrankIntegralIdentityCondition ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, FinrankIntegralIdentityCondition ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((integralIdentity_2 ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem finrankSubmodule_5 {ν : FieldPointAbsoluteValueStrictData L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : FinrankIntegralIdentityCondition ν V a)
    (ha : a ≤ a') : FinrankIntegralIdentityCondition ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem finrankInProof_18 {ν : FieldPointAbsoluteValueStrictData L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : FinrankIntegralIdentityCondition ν V a) (hU : U ≤ V) (hd : integralIdentity_2 ν V - integralIdentity_2 ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    FinrankIntegralIdentityCondition ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : MvPolynomialDenCondition L F t)

structure RealDepData : Prop where
  cl : CardInjectiveSupportMonomialPrimes
  two : 2 ≤ genusImpl Ω F
  dl : TopologicalSpaceLogCondition L t F F F
  ad : ∀ n ≥ (1 : ℤ), SubmoduleSpanCondition_2 (C.ν n) (pImpl Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), integralIdentity_2 (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ pImpl Ω C.X.K, ∀ q' ∈ pImpl Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), integralIdentity_2 (C.ν n) (pImpl Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.isNonarchimedeanFactorial

structure ValuationCondition (m : ℤ) (B : EqnLocallyOpensToBaseData Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (genusImpl Ω F : ℤ) - 6 ≤ B.asIdealEqP
  finInProof_2 : FinrankIntegralIdentityCondition (C.ν m) (pImpl Ω B) c

def FamIsSaturatedCondition (D : EqnLocallyOpensToBaseData Ω F) (a : ℝ) : Prop := ∀ m B c, ValuationCondition C m B c → ValuationCondition C (m + 1) (B + D) (c + a)

def ContainsSpecialLinearImpl (D : EqnLocallyOpensToBaseData Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * integralIdentity_2 (C.ν (3 + n)) (pImpl Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem ContainsSpecialLinearImpl.mono {D : EqnLocallyOpensToBaseData Ω F} {s s' : ℝ} (h : ContainsSpecialLinearImpl C D s) (hs : s' ≤ s) : ContainsSpecialLinearImpl C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem FamIsSaturatedCondition.isHomogeneousEqMatrix {D B : EqnLocallyOpensToBaseData Ω F} {a c : ℝ} {m : ℤ} (h : FamIsSaturatedCondition C D a) (hB : ValuationCondition C m B c) (n : ℕ) :
    ValuationCondition C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [IrreducibleSubmoduleCondition Ω F] (h : RealDepData C)
include h

theorem RealDepData.addGtHasAntidiagonal {V : Submodule Ω F} {D : EqnLocallyOpensToBaseData Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : LeadInlCarrier V D) (hD : D ≤ C.X.K)
    (hN : FinrankIntegralIdentityCondition (C.ν 1) V a) : FamIsSaturatedCondition C D a := fun m B c hB => by
  have d0 := degreeNonneg h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := supportIdentitySumLeSumLe hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.ratFunc_7] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [EqnLocallyOpensToBaseData.mLeAdd]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (pImpl Ω B) = pImpl Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (withZeroExpLeExpLe h.cl.placeCondition hD)
  have hm := withZeroExpLeExpLe h.cl.placeCondition hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ withZeroExpLeExpLe h.cl.placeCondition le))
    (fun b v hvImpl v' hv' => h.mul b m (by omega) v (hK hvImpl) v' (hm hv')) hN hB.finInProof_2

theorem RealDepData.aevalIdentity_8 : ∃ c, ValuationCondition C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [EqnLocallyOpensToBaseData.minpolyLeNatDegree, h.cl.ratFunc_7]; omega, hc⟩

theorem RealDepData.uNeFinrank {B : EqnLocallyOpensToBaseData Ω F} (hB : 6 * (genusImpl Ω F : ℤ) - 6 ≤ B.asIdealEqP) :
    (finrank Ω (pImpl Ω B) : ℝ) = B.asIdealEqP + 1 - genusImpl Ω F := by
  have := h.two
  exact_mod_cast h.cl.ratFunc_10 Ω F B (by omega)

theorem RealDepData.algebraMapIdentity {D : EqnLocallyOpensToBaseData Ω F} {a : ℝ} (hD : FamIsSaturatedCondition C D a) : ContainsSpecialLinearImpl C D (-(2 * D.asIdealEqP * a)) := by
  obtain ⟨c, hc⟩ := h.aevalIdentity_8
  refine ⟨2 * (|c * D.asIdealEqP + a * (5 * genusImpl Ω F - 5)| + |c * (5 * genusImpl Ω F - 5)|), fun n => ?_⟩
  have g := hD.isHomogeneousEqMatrix hc n
  have k := g.finInProof_2 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.uNeFinrank g.deg, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, h.cl.ratFunc_7] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.asIdealEqP + a * (5 * genusImpl Ω F - 5))) n0,
    le_abs_self (c * (5 * genusImpl Ω F - 5)), abs_nonneg (c * D.asIdealEqP + a * (5 * genusImpl Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * genusImpl Ω F - 5))) n0]

theorem RealDepData.polynomialIdentity_2 {D D' : EqnLocallyOpensToBaseData Ω F} {a a' s : ℝ} (hD : FamIsSaturatedCondition C D a) (hD' : FamIsSaturatedCondition C D' a') (le : D ≤ D')
    (hs : ContainsSpecialLinearImpl C D s) : ContainsSpecialLinearImpl C D' (s - (D'.asIdealEqP - D.asIdealEqP) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.aevalIdentity_8
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → integralIdentity_2 (C.ν (3 + n)) (pImpl Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.asIdealEqP - D.asIdealEqP) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      integralIdentity_2 (C.ν (3 + n)) (pImpl Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.isHomogeneousEqMatrix (hD.isHomogeneousEqMatrix hc i) (j + 1)
      have g' := hD'.isHomogeneousEqMatrix (hD.isHomogeneousEqMatrix hc (i + 1)) j
      have k' := g.finInProof_2 _ (withZeroExpLeExpLe h.cl.placeCondition (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.uNeFinrank g.deg, h.uNeFinrank g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree] at k'
      generalize integralIdentity_2 (C.ν (3 + n)) (pImpl Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize integralIdentity_2 (C.ν (3 + n)) (pImpl Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.asIdealEqP - D.asIdealEqP) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.asIdealEqP - D.asIdealEqP) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.asIdealEqP - D.asIdealEqP) * (2 * c - a + a'))]

omit [IrreducibleSubmoduleCondition Ω F] in
theorem RealDepData.top {s : ℝ} (hs : ContainsSpecialLinearImpl C C.X.K s) : s ≤ C.isNonarchimedeanFactorial := by
  obtain ⟨c, hs⟩ := hs
  refine aLeC (c := c + |5 * C.isNonarchimedeanFactorial| + |2 * C.la + 6 * C.isNonarchimedeanFactorial|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.isNonarchimedeanFactorial)) n0, le_abs_self (2 * C.la + 6 * C.isNonarchimedeanFactorial),
    abs_nonneg (5 * C.isNonarchimedeanFactorial), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.isNonarchimedeanFactorial)) n0]

theorem RealDepData.differentialEqAevalAeval (r : ℕ) : ∀ (V : Submodule Ω F) (D : EqnLocallyOpensToBaseData Ω F), finrank Ω V = r → V ≠ ⊥ → LeadInlCarrier V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, FinrankIntegralIdentityCondition (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, FinrankIntegralIdentityCondition (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.asIdealEqP ∧
      FamIsSaturatedCondition C D₁ a₁ ∧ ContainsSpecialLinearImpl C D (-(2 * D.asIdealEqP * a) + 4 * (integralIdentity_2 (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.ratFunc_5 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have tendstoGtAtTop : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := isOpenMemTarget (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold FinrankIntegralIdentityCondition at a2
  push Not at a2
  obtain ⟨U, u1, primrecGtUnpair⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.addGtHasAntidiagonal hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, degreeNonneg h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.algebraMapIdentity m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at primrecGtUnpair
    push_cast at primrecGtUnpair
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at primrecGtUnpair))
  obtain ⟨E, e3Impl, e4⟩ := existsToNatAbsurd h.cl hU (u1.trans hF.1)
  obtain ⟨b, b0Impl, b1Impl, D₁, d1, a₁, d2, d3, mulLePow, valuationIdentity_8⟩ :=
    ih _ lt U E rfl hU e4 (e3Impl.trans hD) e e0 _ (finrankInProof_18 e0.le a1 u1 primrecGtUnpair.le)
  rw [hr] at b0Impl primrecGtUnpair
  have n := finrankSubmodule_5 a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans e3Impl, a₁, d2.trans b0Impl, d3, mulLePow,
    (h.polynomialIdentity_2 (h.addGtHasAntidiagonal hU e4 (e3Impl.trans hD) b1Impl) (h.addGtHasAntidiagonal hV hF hD n) e3Impl valuationIdentity_8).mono ?_⟩
  have c1 := finrankBound_55 h.cl C.X hV hF.1 hD
  have c2 := finrankBound_55 h.cl C.X hU e4.1 (e3Impl.trans hD)
  have c3Impl : (4 * finrank Ω U - 2 : ℝ) ≤ D.asIdealEqP + E.asIdealEqP := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.asIdealEqP + E.asIdealEqP := by omega
    exact_mod_cast this
  have ofNatCond := mul_le_mul_of_nonneg_right c3Impl (sub_nonneg.mpr b0Impl)
  have ofNatCond_2 : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem RealDepData.valuationIdentity_5 : 4 * (genusImpl Ω F - 1) * C.la ≤ genusImpl Ω F * C.isNonarchimedeanFactorial := by
  have g2 : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast h.two
  have hr := finrankEqGenus_7 h.cl C.X
  have hV : pImpl Ω C.X.K ≠ ⊥ := (botIffFinrank h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := existsToNatAbsurd h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := finrankBound_55 h.cl C.X hV hF.1 hD
    have c2 := supportIdentitySumLeSumLe (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [finsuppEqSub, h.cl.ratFunc_7] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (genusImpl Ω F - 1) :=
    ⟨η / (genusImpl Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, mulLePow, valuationIdentity_8⟩ := h.differentialEqAevalAeval _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have k1Impl := h.top valuationIdentity_8
  have k2Impl := h.top (h.polynomialIdentity_2 mulLePow (h.addGtHasAntidiagonal hV hF le_rfl a1) d1 (h.algebraMapIdentity mulLePow))
  rw [h.cl.ratFunc_7] at k1Impl k2Impl
  rw [dg] at k1Impl
  push_cast at k1Impl k2Impl
  have k3 := mul_le_mul_of_nonneg_left k1Impl (show (0 : ℝ) ≤ genusImpl Ω F - 1 by linarith)
  have k4 := mul_nonneg (show (0 : ℝ) ≤ D₁.asIdealEqP by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end SubgroupEquivBoxPminData

theorem genusCondition_2 (evalEqPow : SchemeBranchSmoothCurveIntegralData) (hN : GenusConditionCondition) : GenusCondition_3 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = pImpl Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), SubmoduleSpanCondition_2 (C.ν n) (pImpl Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (evalEqPow.toLexInProof_2 L Ω F t hB hg C n hn).1]
  refine SubgroupEquivBoxPminData.RealDepData.valuationIdentity_5 ⟨evalEqPow.aevalEqAlgebraMap, hg, evalEqPow.spanRange_3.degree L Ω t hB F F F, ad,
    fun n hn => (evalEqPow.heightInProof_10 L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((VertexZpowNeZeroTheory.submoduleCompletionVertex ⟨evalEqPow.aevalEqAlgebraMap, evalEqPow.spanRange_3, evalEqPow.algebraicIndependentIdentity⟩ evalEqPow.loc evalEqPow.nodal evalEqPow.form.sSupInProof L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, toNNRealSubmodule n hn, n2Impl, MvPolynomialDenCondition.isNonarchimedeanFactorial]
    ring

end Arithmetic.Parshin.SlopeInequality
