module

public import P.FaltingsHeightBounds.SiegelReduction.IdealMvPolynomialCondition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial Filter Topology

private theorem mvPolynomialLeNorm_4 {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧
      ∀ s : Fin d → ℂ, ‖MvPolynomial.eval s p‖ ≤ K * (1 + ‖s‖) ^ e := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun s => by simp⟩
  | add p q hp hq =>
    obtain ⟨K₁, e₁, hK₁, h₁⟩ := hp
    obtain ⟨K₂, e₂, hK₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, e₁ + e₂, add_nonneg hK₁ hK₂, fun s => ?_⟩
    have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have k₁ : (1 + ‖s‖) ^ e₁ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    have k₂ : (1 + ‖s‖) ^ e₂ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    calc ‖MvPolynomial.eval s (p + q)‖
        ≤ ‖MvPolynomial.eval s p‖ + ‖MvPolynomial.eval s q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ K₁ * (1 + ‖s‖) ^ e₁ + K₂ * (1 + ‖s‖) ^ e₂ := add_le_add (h₁ s) (h₂ s)
      _ ≤ K₁ * (1 + ‖s‖) ^ (e₁ + e₂) + K₂ * (1 + ‖s‖) ^ (e₁ + e₂) :=
          add_le_add (mul_le_mul_of_nonneg_left k₁ hK₁) (mul_le_mul_of_nonneg_left k₂ hK₂)
      _ = (K₁ + K₂) * (1 + ‖s‖) ^ (e₁ + e₂) := by ring
  | mul_X p i hp =>
    obtain ⟨K, e, hK, h⟩ := hp
    refine ⟨K, e + 1, hK, fun s => ?_⟩
    have hsi : ‖s i‖ ≤ 1 + ‖s‖ :=
      (norm_le_pi_norm s i).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖MvPolynomial.eval s (p * MvPolynomial.X i)‖
        = ‖MvPolynomial.eval s p‖ * ‖s i‖ := by simp
      _ ≤ K * (1 + ‖s‖) ^ e * (1 + ‖s‖) :=
          mul_le_mul (h s) hsi (norm_nonneg _) (by positivity)
      _ = K * (1 + ‖s‖) ^ (e + 1) := by ring

private theorem normLeRange_12 {p : ℂ[X]} (hp : p.Monic) {y : ℂ} (hy : p.IsRoot y) :
    ‖y‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hb : Polynomial.cauchyBound p ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => by positivity) hi
  have h := NNReal.coe_le_coe.mpr ((hy.norm_lt_cauchyBound hp.ne_zero).le.trans hb)
  simpa using h

private theorem rangeLeNorm_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧ ∀ s : Fin d → ℂ,
      1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
        K * (1 + ‖s‖) ^ e := by
  choose K e hK h using fun i => mvPolynomialLeNorm_4 (F.coeff i)
  refine ⟨1 + ∑ i ∈ Finset.range F.natDegree, K i, ∑ i ∈ Finset.range F.natDegree, e i,
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hK i), fun s => ?_⟩
  have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  have hE : ∀ i ∈ Finset.range F.natDegree,
      (1 + ‖s‖) ^ e i ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := fun i hi =>
    pow_le_pow_right₀ hs (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have h1 : (1 : ℝ) ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := one_le_pow₀ hs
  have h2 : ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
      (∑ i ∈ Finset.range F.natDegree, K i) *
        (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      (h i s).trans (mul_le_mul_of_nonneg_left (hE i hi) (hK i))
  rw [add_mul, one_mul]
  exact add_le_add h1 h2

private theorem rangeIdentity_67 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    mvPolynomialInProof_21 F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [mvPolynomialInProof_21, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem contDiffInProof_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ 1 (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) := by
  simp only [rangeIdentity_67]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_snd.pow i)
  have h : ContDiff ℂ 1 (fun s : Fin d → ℂ => MvPolynomial.eval s (F.coeff i)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (AnalyticOnNhd.eval_mvPolynomial (F.coeff i) x (Set.mem_univ x)).contDiffAt
  exact h.comp contDiff_fst

private theorem differentiableAtIdentity_6 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (h₀ : mvPolynomialInProof_21 F s₀ y₀ = 0)
    (hderImpl : ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ ≠ 0) :
    ∃ g : (Fin d → ℂ) → ℂ, g s₀ = y₀ ∧ DifferentiableAt ℂ g s₀ ∧
      ∀ᶠ s in 𝓝 s₀, mvPolynomialInProof_21 F s (g s) = 0 := by
  set G : (Fin d → ℂ) × ℂ → ℂ := fun p => mvPolynomialInProof_21 F p.1 p.2 with hGdef
  set Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p) with depInProof_147
  have hCoeffMemSubring : ContDiff ℂ 1 G := contDiffInProof_2 F
  have coeffInProof_58 : ContDiffAt ℂ 1 Φ (s₀, y₀) := (contDiff_fst.prodMk hCoeffMemSubring).contDiffAt
  have differentiableAtInProof_33 : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    (hCoeffMemSubring.differentiable one_ne_zero _).hasFDerivAt
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀)) with hLdef
  have hNatDegreeLeG : HasFDerivAt Φ L (s₀, y₀) := hasFDerivAt_fst.prodMk differentiableAtInProof_33
  have hLogBound_36 : fderiv ℂ G (s₀, y₀) (0, 1) =
      ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ := by
    have h1 : HasFDerivAt (fun y : ℂ => G (s₀, y))
        ((fderiv ℂ G (s₀, y₀)).comp (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ)) y₀ :=
      differentiableAtInProof_33.comp y₀ (hasFDerivAt_prodMk_right s₀ y₀)
    have h2 : HasDerivAt (fun y : ℂ => G (s₀, y))
        (((F.map (MvPolynomial.eval s₀)).derivative).eval y₀) y₀ :=
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s₀)) y₀
    have := h1.hasDerivAt.unique h2
    simpa using this
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hvImpl => ?_
    obtain ⟨u, w⟩ := v
    have hu : u = 0 := by simpa [hLdef] using congrArg Prod.fst hvImpl
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, w) = 0 := by simpa [hLdef] using congrArg Prod.snd hvImpl
    have hw : ((0 : Fin d → ℂ), w) = w • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
    rw [hw, map_smul, hLogBound_36, smul_eq_mul] at h2
    have : w = 0 := (mul_eq_zero.mp h2).resolve_right hderImpl
    simp [this]
  let f' : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
      hinj).toContinuousLinearEquiv
  have hf' : (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) = L := by
    ext v <;> rfl
  have hs : HasStrictFDerivAt Φ (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) (s₀, y₀) :=
    coeffInProof_58.hasStrictFDerivAt' (hf' ▸ hNatDegreeLeG) one_ne_zero
  have mvPowerSeriesConstantCoeff_4 : Φ (s₀, y₀) = (s₀, 0) := by simp [depInProof_147, hGdef, h₀]
  have himgImpl := hs.localInverse_apply_image
  have hToLocalInverseIdentity := hs.to_localInverse
  have logHeightLeFinrank := hs.eventually_right_inverse
  rw [mvPowerSeriesConstantCoeff_4] at himgImpl hToLocalInverseIdentity logHeightLeFinrank
  refine ⟨fun s => (hs.localInverse Φ f' (s₀, y₀) (s, 0)).2, by simp [himgImpl], ?_, ?_⟩
  · have hinImpl : DifferentiableAt ℂ (fun s : Fin d → ℂ => (s, (0 : ℂ))) s₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hToLocalInverseIdentity.differentiableAt.comp s₀ hinImpl).snd
  · have ht : Tendsto (fun s : Fin d → ℂ => (s, (0 : ℂ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s₀
    filter_upwards [ht.eventually logHeightLeFinrank] with s hs'
    have h1 := congrArg Prod.fst hs'
    have h2 := congrArg Prod.snd hs'
    simp only [depInProof_147, hGdef] at h1 h2
    rw [h1] at h2
    exact h2

private def mvPolynomialEval_36 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  open scoped Classical in
  (F.map (MvPolynomial.eval s)).roots.toFinset.filter fun y => (s, y) ∈ u

private def arithmeticAbelianHeights_336 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : ℂ[X] :=
  ∏ y ∈ mvPolynomialEval_36 F u s, (X - C y)

private theorem mvPolynomialEqNatDegree {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hmonImpl : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) :
    (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep s hs)),
    IsAlgClosed.card_roots_eq_natDegree, hmonImpl.natDegree_map]

private theorem differentiableAtGtPolynomial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (I : Finset ℂ) (a : ℂ → E → ℂ) {s₀ : E}
    (ha : ∀ y ∈ I, DifferentiableAt ℂ (a y) s₀) (j : ℕ) :
    DifferentiableAt ℂ (fun s => (∏ y ∈ I, (X - C (a y s))).coeff j) s₀ := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert y I hy ih =>
    have ih' := fun j => ih (fun z hz => ha z (Finset.mem_insert_of_mem hz)) j
    have hay := ha y (Finset.mem_insert_self y I)
    simp only [Finset.prod_insert hy]
    cases j with
    | zero =>
      simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
      exact (hay.fun_mul (ih' 0)).fun_neg
    | succ j =>
      simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      exact (ih' j).fun_sub (hay.fun_mul (ih' (j + 1)))

private theorem differentiableAtEqImage_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hmonImpl : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u v : Set ((Fin d → ℂ) × ℂ)) (hu : IsOpen u) (hvImpl : IsOpen v)
    (hcov : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ mvPolynomialInProof_21 F p.1 p.2 = 0} ⊆ u ∪ v)
    (hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → mvPolynomialInProof_21 F p.1 p.2 = 0 →
      p ∈ u → p ∉ v)
    (s₀ : Fin d → ℂ) (hs₀ : MvPolynomial.eval s₀ D ≠ 0) :
    ∃ (I : Finset ℂ) (g : ℂ → (Fin d → ℂ) → ℂ), (∀ y ∈ I, DifferentiableAt ℂ (g y) s₀) ∧
      ∀ᶠ s in 𝓝 s₀, mvPolynomialEval_36 F u s = I.image (fun y => g y s) ∧
        Set.InjOn (fun y => g y s) I := by
  classical
  set R₀ := (F.map (MvPolynomial.eval s₀)).roots.toFinset with hR₀
  have oneLeExpExp : ∀ y ∈ R₀, mvPolynomialInProof_21 F s₀ y = 0 := fun y hy => by
    rw [hR₀, Multiset.mem_toFinset, mem_roots (hmonImpl.map _).ne_zero] at hy
    exact hy
  have hderImpl : ∀ y ∈ R₀, ((F.map (MvPolynomial.eval s₀)).derivative).eval y ≠ 0 := fun y hy => by
    have := (hsep s₀ hs₀).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := y)
      (by rw [eval₂_id]; exact oneLeExpExp y hy)
    rwa [eval₂_id] at this
  have hbrImpl : ∀ y, ∃ g : (Fin d → ℂ) → ℂ, y ∈ R₀ →
      g s₀ = y ∧ DifferentiableAt ℂ g s₀ ∧ ∀ᶠ s in 𝓝 s₀, mvPolynomialInProof_21 F s (g s) = 0 := by
    intro y
    by_cases hy : y ∈ R₀
    · obtain ⟨g, h1, h2, h3⟩ := differentiableAtIdentity_6 F s₀ y (oneLeExpExp y hy) (hderImpl y hy)
      exact ⟨g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => y, fun h => absurd h hy⟩
  choose g hg using hbrImpl
  have hU : ∀ᶠ s in 𝓝 s₀, MvPolynomial.eval s D ≠ 0 :=
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne hs₀
  have hA : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, mvPolynomialInProof_21 F s (g y s) = 0 :=
    (eventually_all_finset R₀).mpr fun y hy => (hg y hy).2.2
  have hB : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, ∀ y' ∈ R₀, y ≠ y' → g y s ≠ g y' s := by
    refine (eventually_all_finset R₀).mpr fun y hy =>
      (eventually_all_finset R₀).mpr fun y' hy' => ?_
    by_cases hyyImpl : y = y'
    · exact Eventually.of_forall fun _ h => absurd hyyImpl h
    · have hc : ContinuousAt (fun s => g y s - g y' s) s₀ :=
        (hg y hy).2.1.continuousAt.sub (hg y' hy').2.1.continuousAt
      have hNeInProof : g y s₀ - g y' s₀ ≠ 0 := by
        rw [(hg y hy).1, (hg y' hy').1]; exact sub_ne_zero.mpr hyyImpl
      filter_upwards [hc.eventually_ne hNeInProof] with s hs
      exact fun _ => sub_ne_zero.mp hs
  have hTendstoEqProdMkNhds : ∀ y ∈ R₀, Tendsto (fun s => (s, g y s)) (𝓝 s₀) (𝓝 (s₀, y)) := fun y hy => by
    refine Tendsto.prodMk_nhds tendsto_id ?_
    have := (hg y hy).2.1.continuousAt.tendsto
    rwa [(hg y hy).1] at this
  have hC : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀,
      ((s₀, y) ∈ u → (s, g y s) ∈ u) ∧ ((s₀, y) ∉ u → (s, g y s) ∈ v) := by
    refine (eventually_all_finset R₀).mpr fun y hy => ?_
    by_cases hyuImpl : (s₀, y) ∈ u
    · filter_upwards [(hTendstoEqProdMkNhds y hy).eventually (hu.mem_nhds hyuImpl)] with s hs
      exact ⟨fun _ => hs, fun h => absurd hyuImpl h⟩
    · have hmem : (s₀, y) ∈
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ mvPolynomialInProof_21 F p.1 p.2 = 0} :=
        ⟨hs₀, oneLeExpExp y hy⟩
      have hyv : (s₀, y) ∈ v := (hcov hmem).resolve_left hyuImpl
      filter_upwards [(hTendstoEqProdMkNhds y hy).eventually (hvImpl.mem_nhds hyv)] with s hs
      exact ⟨fun h => absurd h hyuImpl, fun _ => hs⟩
  refine ⟨R₀.filter fun y => (s₀, y) ∈ u, g,
    fun y hy => (hg y (Finset.mem_filter.mp hy).1).2.1, ?_⟩
  filter_upwards [hU, hA, hB, hC] with s hsU hsA hsB hsC
  have hinj : Set.InjOn (fun y => g y s) R₀ := fun y hy y' hy' h => by
    by_contra hNeInProof
    exact hsB y hy y' hy' hNeInProof h
  have hsub : R₀.image (fun y => g y s) ⊆ (F.map (MvPolynomial.eval s)).roots.toFinset := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots (hmonImpl.map _).ne_zero]
    exact hsA y hy
  have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card ≤
      (R₀.image fun y => g y s).card := by
    rw [Finset.card_image_of_injOn hinj, mvPolynomialEqNatDegree hmonImpl hsep s hsU,
      hR₀, mvPolynomialEqNatDegree hmonImpl hsep s₀ hs₀]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨?_, hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
  rw [mvPolynomialEval_36, ← heq, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro y hy
  constructor
  · intro h
    by_contra hyuImpl
    exact hdis (s, g y s) hsU (hsA y hy) h ((hsC y hy).2 hyuImpl)
  · exact (hsC y hy).1

private theorem pEqQ_37 {d : ℕ} {D p q : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0)
    (h : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      MvPolynomial.eval s p = MvPolynomial.eval s q) : p = q := by
  have h' : (p - q) * D = 0 := MvPolynomial.funext fun s => by
    by_cases hs : MvPolynomial.eval s D = 0
    · simp [hs]
    · simp [h s hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hD)

private theorem coeffLeRange_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hmonImpl : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) (j : ℕ) :
    ‖(arithmeticAbelianHeights_336 F u s).coeff j‖ ≤
      (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
        F.natDegree := by
  classical
  set B := 1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hmonQ : (arithmeticAbelianHeights_336 F u s).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hdegImpl : (arithmeticAbelianHeights_336 F u s).natDegree = (mvPolynomialEval_36 F u s).card := by
    rw [arithmeticAbelianHeights_336, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hcard : (mvPolynomialEval_36 F u s).card ≤ F.natDegree := by
    rw [← mvPolynomialEqNatDegree hmonImpl hsep s hs, mvPolynomialEval_36]
    exact Finset.card_filter_le _ _
  have hroots : ∀ z ∈ ((arithmeticAbelianHeights_336 F u s).map (RingHom.id ℂ)).roots, ‖z‖ ≤ B := by
    intro z hz
    rw [Polynomial.map_id, arithmeticAbelianHeights_336, roots_prod_X_sub_C] at hz
    have hz' := (Finset.mem_filter.mp hz).1
    rw [Multiset.mem_toFinset, mem_roots (hmonImpl.map _).ne_zero] at hz'
    have := normLeRange_12 (hmonImpl.map (MvPolynomial.eval s)) hz'
    rw [hmonImpl.natDegree_map] at this
    simpa [coeff_map, hB] using this
  have h := coeff_le_of_roots_le j hmonQ
    (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _) hroots
  rw [Polynomial.map_id, hdegImpl] at h
  calc ‖(arithmeticAbelianHeights_336 F u s).coeff j‖
      ≤ B ^ ((mvPolynomialEval_36 F u s).card - j) * ((mvPolynomialEval_36 F u s).card.choose j) := h
    _ ≤ B ^ F.natDegree * 2 ^ F.natDegree := by
        refine mul_le_mul (pow_le_pow_right₀ hB1 (by omega)) ?_ (by positivity) (by positivity)
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = (2 * B) ^ F.natDegree := by rw [mul_pow, mul_comm]

theorem hconnReplace : ArithmeticAbelianHeightsCondition_56 := by
  classical
  intro hconn aevalEqEvalEval d F D hmonImpl hirr hD hsep
  replace hmonImpl : F.Monic := hmonImpl
  have hm1 : 1 ≤ F.natDegree := by
    by_contra h
    exact hirr.not_isUnit (by
      rw [hmonImpl.natDegree_eq_zero.mp (by omega)]; exact isUnit_one)
  refine ⟨?_, ?_⟩
  · have hUne : ∃ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 := by
      by_contra h
      exact hD (MvPolynomial.funext fun s => by simpa using not_not.mp (not_exists.mp h s))
    obtain ⟨s, hs⟩ := hUne
    obtain ⟨y, hy⟩ := Complex.exists_root (f := F.map (MvPolynomial.eval s)) (by
      rw [degree_eq_natDegree (hmonImpl.map _).ne_zero, hmonImpl.natDegree_map]; exact_mod_cast hm1)
    exact ⟨(s, y), hs, hy⟩
  intro u v hu hvImpl hcov hsuImpl hsvImpl
  by_contra hNeInProof
  have hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → mvPolynomialInProof_21 F p.1 p.2 = 0 →
      p ∈ u → p ∉ v := fun p h1 h2 hpu hpvImpl => hNeInProof ⟨p, ⟨h1, h2⟩, hpu, hpvImpl⟩
  have hloc := differentiableAtEqImage_2 F D hmonImpl hsep u v hu hvImpl hcov hdis
  have hNatDegreeLeN_2 : ∀ j s₀, MvPolynomial.eval s₀ D ≠ 0 →
      DifferentiableAt ℂ (fun s => (arithmeticAbelianHeights_336 F u s).coeff j) s₀ := by
    intro j s₀ hs₀
    obtain ⟨I, g, hgd, logHeightLeFinrank⟩ := hloc s₀ hs₀
    refine (differentiableAtGtPolynomial I g hgd j).congr_of_eventuallyEq ?_
    filter_upwards [logHeightLeFinrank] with s hs
    rw [arithmeticAbelianHeights_336, hs.1, Finset.prod_image hs.2]
  obtain ⟨K, e, hK, aevalPderiv_5⟩ := rangeLeNorm_2 F
  have hR : ∀ j, ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      (arithmeticAbelianHeights_336 F u s).coeff j = MvPolynomial.eval s R := by
    intro j
    refine aevalEqEvalEval d D (fun s => (arithmeticAbelianHeights_336 F u s).coeff j) (e * F.natDegree)
      ((2 * K) ^ F.natDegree) hD (fun s hs => (hNatDegreeLeN_2 j s hs).continuousAt.continuousWithinAt)
      (fun s w hs => ?_) (fun s hs => ?_)
    · have hq := hNatDegreeLeN_2 j s hs
      rw [← show s + (0 : ℂ) • w = s by simp] at hq
      exact hq.comp (0 : ℂ) ((differentiableAt_const s).add (differentiableAt_id.smul_const w))
    · refine (coeffLeRange_2 F D hmonImpl hsep u s hs j).trans ?_
      calc (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
            F.natDegree
          ≤ (2 * (K * (1 + ‖s‖) ^ e)) ^ F.natDegree := by
            gcongr
            exact aevalPderiv_5 s
        _ = (2 * K) ^ F.natDegree * (1 + ‖s‖) ^ (e * F.natDegree) := by
            rw [pow_mul]; ring
  choose R hR using hR
  set P : Polynomial (MvPolynomial (Fin d) ℂ) :=
    ∑ j ∈ Finset.range (F.natDegree + 1), monomial j (R j) with hP
  have hDegreeEqWithBot : ∀ s, (arithmeticAbelianHeights_336 F u s).natDegree = (mvPolynomialEval_36 F u s).card := fun s => by
    rw [arithmeticAbelianHeights_336, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hRangeEqBy_3 : ∀ s, MvPolynomial.eval s D ≠ 0 → (mvPolynomialEval_36 F u s).card ≤ F.natDegree :=
    fun s hs => by
      rw [← mvPolynomialEqNatDegree hmonImpl hsep s hs, mvPolynomialEval_36]
      exact Finset.card_filter_le _ _
  have hMonicIdentity_11 : ∀ s, (arithmeticAbelianHeights_336 F u s).Monic := fun s =>
    monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hPQ : ∀ s, MvPolynomial.eval s D ≠ 0 → ∀ j,
      MvPolynomial.eval s (P.coeff j) = (arithmeticAbelianHeights_336 F u s).coeff j := by
    intro s hs j
    rw [hP, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · exact (hR j s hs).symm
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hDegreeEqWithBot]; have := hRangeEqBy_3 s hs; omega)]
  have hMvPolynomialDistinct_20 : ∀ s₀, MvPolynomial.eval s₀ D ≠ 0 →
      ∀ᶠ s in 𝓝 s₀, (mvPolynomialEval_36 F u s).card = (mvPolynomialEval_36 F u s₀).card := by
    intro s₀ hs₀
    obtain ⟨I, g, -, logHeightLeFinrank⟩ := hloc s₀ hs₀
    have h0 := logHeightLeFinrank.self_of_nhds
    filter_upwards [logHeightLeFinrank] with s hs
    rw [hs.1, h0.1, Finset.card_image_of_injOn hs.2, Finset.card_image_of_injOn h0.2]
  have realInProof_40 : ∀ s₁ s₂, MvPolynomial.eval s₁ D ≠ 0 → MvPolynomial.eval s₂ D ≠ 0 →
      (mvPolynomialEval_36 F u s₁).card = (mvPolynomialEval_36 F u s₂).card := by
    intro s₁ s₂ h₁ h₂
    refine (hconn d D hD).isPreconnected.constant (f := fun s => (mvPolynomialEval_36 F u s).card) ?_ h₁ h₂
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    exact hMvPolynomialDistinct_20 s hs
  have hMvPolynomialIdentity_137 : ∀ p : (Fin d → ℂ) × ℂ, mvPolynomialInProof_21 F p.1 p.2 = 0 →
      p.2 ∈ (F.map (MvPolynomial.eval p.1)).roots.toFinset :=
    fun p hp => Multiset.mem_toFinset.mpr ((mem_roots (hmonImpl.map _).ne_zero).mpr hp)
  obtain ⟨p₁, ⟨hProdEqMultisetProd_3, hProdEqMultisetProd⟩, hProdEqMultisetProd_5⟩ := hsuImpl
  set k := (mvPolynomialEval_36 F u p₁.1).card with hk
  have hk1Impl : 1 ≤ k := Finset.card_pos.mpr
    ⟨p₁.2, by rw [mvPolynomialEval_36]; exact Finset.mem_filter.mpr ⟨hMvPolynomialIdentity_137 p₁ hProdEqMultisetProd, hProdEqMultisetProd_5⟩⟩
  have hk' : ∀ s, MvPolynomial.eval s D ≠ 0 → (mvPolynomialEval_36 F u s).card = k :=
    fun s hs => realInProof_40 s p₁.1 hs hProdEqMultisetProd_3
  have coneInProof_46 : P.coeff k = 1 := pEqQ_37 hD fun s hs => by
    rw [hPQ s hs, map_one, ← hk' s hs, ← hDegreeEqWithBot]
    exact (hMonicIdentity_11 s).coeff_natDegree
  have argumentInProof_22 : ∀ j, k < j → P.coeff j = 0 := fun j hj => pEqQ_37 hD fun s hs => by
    rw [hPQ s hs, map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hDegreeEqWithBot, hk' s hs]; exact hj)]
  have hPle : P.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr argumentInProof_22
  have hMonicEqMonicProdOfMonic : P.Monic := monic_of_natDegree_le_of_coeff_eq_one k hPle coneInProof_46
  have hPdeg : P.natDegree = k :=
    natDegree_eq_of_le_of_coeff_ne_zero hPle (by rw [coneInProof_46]; exact one_ne_zero)
  have hMvPolynomialIdentity_39 : ∀ s, MvPolynomial.eval s D ≠ 0 → P.map (MvPolynomial.eval s) = arithmeticAbelianHeights_336 F u s :=
    fun s hs => Polynomial.ext fun j => by rw [coeff_map]; exact hPQ s hs j
  have hMvPolynomialEqBy_10 : ∀ s, arithmeticAbelianHeights_336 F u s ∣ F.map (MvPolynomial.eval s) := by
    intro s
    refine dvd_trans ?_ (prod_multiset_X_sub_C_dvd _)
    rw [arithmeticAbelianHeights_336, Finset.prod_eq_multiset_prod]
    refine Multiset.prod_dvd_prod_of_le (Multiset.map_le_map ?_)
    exact (Multiset.le_iff_subset (Finset.nodup _)).mpr fun y hy =>
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1
  have hdvd : P ∣ F := by
    rw [← modByMonic_eq_zero_iff_dvd hMonicEqMonicProdOfMonic]
    refine Polynomial.ext fun j => ?_
    rw [coeff_zero]
    refine pEqQ_37 hD fun s hs => ?_
    rw [map_zero, ← coeff_map, map_modByMonic _ hMonicEqMonicProdOfMonic, hMvPolynomialIdentity_39 s hs,
      (modByMonic_eq_zero_iff_dvd (hMonicIdentity_11 s)).mpr (hMvPolynomialEqBy_10 s), coeff_zero]
  obtain ⟨G, hG⟩ := hdvd
  have injRingHom : k = F.natDegree := by
    rcases hirr.isUnit_or_isUnit hG with h | h
    · have := natDegree_eq_zero_of_isUnit h
      omega
    · have h' := congrArg natDegree hG
      rw [hMonicEqMonicProdOfMonic.natDegree_mul' h.ne_zero, natDegree_eq_zero_of_isUnit h, hPdeg] at h'
      omega
  obtain ⟨p₂, ⟨hProdEqMultisetProd_4, hProdEqMultisetProd_2⟩, hValueDistinct_3⟩ := hsvImpl
  have hfull : mvPolynomialEval_36 F u p₂.1 = (F.map (MvPolynomial.eval p₂.1)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le (by rw [mvPolynomialEval_36]; exact Finset.filter_subset _ _)
      (by rw [mvPolynomialEqNatDegree hmonImpl hsep _ hProdEqMultisetProd_4, hk' _ hProdEqMultisetProd_4, injRingHom])
  have hByIdentity_389 : p₂ ∈ u := by
    have := hMvPolynomialIdentity_137 p₂ hProdEqMultisetProd_2
    rw [← hfull, mvPolynomialEval_36] at this
    exact (Finset.mem_filter.mp this).2
  exact hdis p₂ hProdEqMultisetProd_4 hProdEqMultisetProd_2 hByIdentity_389 hValueDistinct_3

end Arithmetic.AbelianHeights
