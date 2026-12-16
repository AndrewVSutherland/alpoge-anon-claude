module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
public import P.DiophantineApplications.LocalHeightEstimates.ValuationIdentityEqEqn
public import P.DiophantineApplications.LocalHeightEstimates.Place
public import P.DiophantineApplications.LocalHeightEstimates.LamHsl

@[expose] public section

noncomputable section
namespace Corollaries.Curves.HslVecTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.Curves Finset

theorem logIdentity_87 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem logIdentity_240 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem logIdentity_101 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem sumBound_251 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem vecLePow {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (comapIffValuation : F) (supportEqUpdate vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (comapIffValuation * supportEqUpdate b ^ m) ≤ P) (periodPair : ∀ b, w (vec b) ≤ μ) :
    w (comapIffValuation * (∑ b, supportEqUpdate b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := sumBound_251 w hw fun b => supportEqUpdate b * vec b
  have h1 : w (∑ b, supportEqUpdate b * vec b) ≤ w (supportEqUpdate b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (periodPair b) (by positivity))
  calc w (comapIffValuation * (∑ b, supportEqUpdate b * vec b) ^ m) = w comapIffValuation * w (∑ b, supportEqUpdate b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w comapIffValuation * (w (supportEqUpdate b) * μ) ^ m := by gcongr
    _ = w (comapIffValuation * supportEqUpdate b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem expBound_108 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {comapIffValuation x : F} (hc : comapIffValuation ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (comapIffValuation * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w comapIffValuation)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (comapIffValuation * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [logIdentity_87 w hc (pow_ne_zero _ hx), logIdentity_101] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem logLeLam_3 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q absoluteValueLam_4 absoluteValueLam_2 absoluteValueLam absoluteValueLam_3 : F} {lam : ℝ}
    (hs : s = q * (absoluteValueLam_4 / absoluteValueLam_2 / (absoluteValueLam / absoluteValueLam_3)) / absoluteValueLam) (hs0 : s ≠ 0) (hValueNeZero_36 : absoluteValueLam_4 ≠ 0) (hValueNeZero_44 : absoluteValueLam_2 ≠ 0) (hValueNeZero_38 : absoluteValueLam ≠ 0)
    (hValueNeZero_54 : absoluteValueLam_3 ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w absoluteValueLam_4) - Real.log (w absoluteValueLam_2) - 2 * Real.log (w absoluteValueLam) + Real.log (w absoluteValueLam_3) := by
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 hq0Impl) hq
  rw [hs, logIdentity_240 w (by positivity) hValueNeZero_38, logIdentity_87 w hq0Impl (by positivity), logIdentity_240 w (by positivity)
    (by positivity), logIdentity_240 w hValueNeZero_36 hValueNeZero_44, logIdentity_240 w hValueNeZero_38 hValueNeZero_54]
  linarith

theorem logBound_297 {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (arithmeticInProof_373 : Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.AbsoluteValueIsNonarchimedean_2) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s infinitePlaceInProof κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = infinitePlaceInProof / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (hInfinitePlaceNonneg : infinitePlaceInProof ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w infinitePlaceInProof) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set submoduleInProof_53 := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have hPolynomialGtAlgebraMap : submoduleInProof_53 ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have hubImpl := arithmeticInProof_373 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have differentiableOnEqExp : Real.log (w submoduleInProof_53) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 hPolynomialGtAlgebraMap) hubImpl
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, logIdentity_240 w (by positivity) (pow_ne_zero _ hd), logIdentity_87 w (div_ne_zero hInfinitePlaceNonneg hκ₁) hPolynomialGtAlgebraMap,
    logIdentity_240 w hInfinitePlaceNonneg hκ₁, logIdentity_101]
  push_cast
  linarith

theorem wMemT {F : Type} [Field F] [NumberField F]
    (hpf : Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem logEqMin {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem logEqMax_5 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem logIdentity_109 {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hvImpl : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) hvImpl.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem oneBound_213 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem nIdentity_32 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem logIdentity_140 {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (hInjectiveEqTensorProduct ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (hValuePos_29 : 0 < hInjectiveEqTensorProduct) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * hInjectiveEqTensorProduct ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log hInjectiveEqTensorProduct + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ hValuePos_29.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ hValuePos_29.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem addBound_357 {coreInProof_2 g₂ E hLNonneg lo ρ castNonneg_9 U Q : ℝ} (hMc : 0 ≤ coreInProof_2) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (hLoNonneg_2 : 0 ≤ lo) (hlo : lo ≤ hLNonneg) (kInProof : 0 ≤ ρ) (hρ : ρ ≤ hLNonneg) (hValueNonneg_124 : 0 ≤ castNonneg_9) (hLe_86 : castNonneg_9 ≤ hLNonneg)
    (hU : U = 2 * E + (2 * coreInProof_2 + 1) * lo) (hQ : Q = ρ + g₂ * U + castNonneg_9) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (coreInProof_2 + 1) * (E + hLNonneg) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (coreInProof_2 + 1) * (E + hLNonneg) := by
  have hL0Impl : 0 ≤ hLNonneg := hLoNonneg_2.trans hlo
  have hU0Impl : 0 ≤ U := by rw [hU]; positivity
  have extInProof : U ≤ (2 * coreInProof_2 + 2) * (E + hLNonneg) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * coreInProof_2 + 1)]
  have hgU := mul_le_mul_of_nonneg_left extInProof hg
  have hAevalGtElim : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg hMc hE
  have h2 := mul_nonneg hMc hL0Impl
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg hL0Impl
  have h5 := mul_nonneg (mul_nonneg hg hMc) hE
  have h6Impl := mul_nonneg (mul_nonneg hg hMc) hL0Impl
  have hmainImpl : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (coreInProof_2 + 1) * (E + hLNonneg) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, hmainImpl⟩

open Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory in
theorem valuationIdentityEqInr {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type}
    [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (i : M)
    (z : PointImpl P.L F) (hr0 : matrixIdentity_3 P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) / matrixIdentity_3 P j o a₀ a₁ i ∈ z.A) (prodEqMul : matrixIdentity_3 P j o a₀ a₁ i ∈ z.A)
    (d0 : subalgebraOpensDualNumber P j a₀ i ∈ z.A) (maxLeMaxRightMap : (subalgebraOpensDualNumber P j a₀ i)⁻¹ ∈ z.A)
    (hVrEqExp : z.val (matrixIdentity_3 P j o a₀ a₁ i) = z.val (subalgebraOpensDualNumber P j a₁ i) * (z.val (subalgebraOpensDualNumber P j a₁ o))⁻¹ *
      (z.val (subalgebraOpensDualNumber P j a₀ i))⁻¹ * z.val (subalgebraOpensDualNumber P j a₀ o)) :
    z.val (valuationIdentity_5 P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) / matrixIdentity_3 P j o a₀ a₁ i) *
        (z.val (subalgebraOpensDualNumber P j a₁ i) / z.val (subalgebraOpensDualNumber P j a₁ o) /
          (z.val (subalgebraOpensDualNumber P j a₀ i) / z.val (subalgebraOpensDualNumber P j a₀ o))) / z.val (subalgebraOpensDualNumber P j a₀ i) := by
  have hsl' : valuationIdentity_5 P j o a₀ a₁ i = P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) / matrixIdentity_3 P j o a₀ a₁ i *
      matrixIdentity_3 P j o a₀ a₁ i * (subalgebraOpensDualNumber P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', algebraMapInProof_2 z (z.A.mul_mem m1 prodEqMul) maxLeMaxRightMap, algebraMapInProof_2 z m1 prodEqMul, eqOrNeInvZeroEq z d0 maxLeMaxRightMap, hVrEqExp]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory in
theorem valuationIdentityEqInlIdentity {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type}
    [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) {o i : M} (a₀ a₁ : 𝓑.CardCarrier)
    (z : PointImpl P.L F) (hi : i ∉ Set.range j) (inlInProof_59 : o ≠ i)
    (d0 : subalgebraOpensDualNumber P j a₀ i ∈ z.A) (hslInProof : (subalgebraOpensDualNumber P j a₀ i)⁻¹ ∈ z.A) (d1 : subalgebraOpensDualNumber P j a₁ i ∈ z.A)
    (e0 : subalgebraOpensDualNumber P j a₀ o ∈ z.A) (e1 : subalgebraOpensDualNumber P j a₁ o ∈ z.A) (e1' : (subalgebraOpensDualNumber P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, matrixInlIdentity P j a b ∈ z.A)
    (periodPair : ∀ b, inlIdentity P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (hValueNeZero_38 : subalgebraOpensDualNumber P j a₀ i ≠ 0) (hValueNeZero_54 : subalgebraOpensDualNumber P j a₀ o ≠ 0) (hValueNeZero_44 : subalgebraOpensDualNumber P j a₁ o ≠ 0) :
    z.val (valuationIdentity_5 P j o a₀ a₁ i) = z.val (subalgebraOpensDualNumber P j a₀ o) / z.val (subalgebraOpensDualNumber P j a₁ o) *
      ((∑ b, z.val (matrixInlIdentity P j a₀ b) * z.val (inlIdentity P (.inr i) b)) *
          (∑ b, z.val (matrixInlIdentity P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (matrixInlIdentity P j a₁ b) * z.val (inlIdentity P (.inr i) b)) *
          (∑ b, z.val (matrixInlIdentity P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (subalgebraOpensDualNumber P j a₀ i) ^ 3 := by
  have hMinLeMax_2 : ∀ a, z.val (subalgebraOpensDualNumber P j a i) =
      ∑ b, z.val (matrixInlIdentity P j a b) * z.val (inlIdentity P (.inr i) b) := fun a => by
    unfold subalgebraOpensDualNumber
    rw [algebraMapEqSum z _ _ (fun b _ => z.A.mul_mem (hdc a b) (periodPair b).1)]
    exact Finset.sum_congr rfl fun b _ => algebraMapInProof_2 z (hdc a b) (periodPair b).1
  have hInrIdentity_44 : ∀ a, (∑ b, matrixInlIdentity P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (periodPair b).2
  have hInrIdentity_63 : ∀ a, z.val (∑ b, matrixInlIdentity P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (matrixInlIdentity P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [algebraMapEqSum z _ _ (fun b _ => z.A.mul_mem (hdc a b) (periodPair b).2)]
    exact Finset.sum_congr rfl fun b _ => algebraMapInProof_2 z (hdc a b) (periodPair b).2
  have hHsl := valuationIdentityEqEqn P j a₀ a₁ hi inlInProof_59 hValueNeZero_38 hValueNeZero_54 hValueNeZero_44
  rw [inrIdentity_8 P j hi, inrIdentity_8 P j hi] at hHsl
  set W : P.L := subalgebraOpensDualNumber P j a₀ i * (∑ b, matrixInlIdentity P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    subalgebraOpensDualNumber P j a₁ i * (∑ b, matrixInlIdentity P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with hWdef
  have maxInProof_2 : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (hInrIdentity_44 a₁)) (z.A.mul_mem d1 (hInrIdentity_44 a₀))
  have hAlgebraMapCoeff : z.val W = (∑ b, z.val (matrixInlIdentity P j a₀ b) * z.val (inlIdentity P (.inr i) b)) *
        (∑ b, z.val (matrixInlIdentity P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (matrixInlIdentity P j a₁ b) * z.val (inlIdentity P (.inr i) b)) *
        (∑ b, z.val (matrixInlIdentity P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [hWdef, valuationBound_11 z (z.A.mul_mem d0 (hInrIdentity_44 a₁)) (z.A.mul_mem d1 (hInrIdentity_44 a₀)),
      algebraMapInProof_2 z d0 (hInrIdentity_44 a₁), algebraMapInProof_2 z d1 (hInrIdentity_44 a₀), hMinLeMax_2, hMinLeMax_2, hInrIdentity_63, hInrIdentity_63]
  have hsl' : valuationIdentity_5 P j o a₀ a₁ i = subalgebraOpensDualNumber P j a₀ o * (subalgebraOpensDualNumber P j a₁ o)⁻¹ * W *
      (subalgebraOpensDualNumber P j a₀ i)⁻¹ ^ 3 := by
    rw [hHsl]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', algebraMapInProof_2 z (z.A.mul_mem (z.A.mul_mem e0 e1') maxInProof_2) (z.A.pow_mem hslInProof 3),
    algebraMapInProof_2 z (z.A.mul_mem e0 e1') maxInProof_2, algebraMapInProof_2 z e0 e1', eqOrNeInvZeroEq z e1 e1', valuationEqUnder z hslInProof,
    eqOrNeInvZeroEq z d0 hslInProof, hAlgebraMapCoeff]
  simp only [div_eq_mul_inv, inv_pow]

end Corollaries.Curves.HslVecTheory
