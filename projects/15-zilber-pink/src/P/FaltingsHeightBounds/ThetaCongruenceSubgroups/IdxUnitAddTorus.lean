module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def arithmeticAbelianHeights_346 (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def unitAddTorus (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def univIoc : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def expInProof_138 (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (eqnInProof k ⬝ᵥ z))

private lemma continuousInProof_74 : Continuous (arithmeticAbelianHeights_346 (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma addIdentity_1222 (x : Fin g → ℝ) (m : Fin g → ℤ) :
    arithmeticAbelianHeights_346 (x + fun j => (m j : ℝ)) = arithmeticAbelianHeights_346 x + eqnInProof m := by
  funext j; simp [arithmeticAbelianHeights_346, eqnInProof]

private lemma isOpenQuotientMapInProof : IsOpenQuotientMap (unitAddTorus (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def surjInvSurjective (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv isOpenQuotientMapInProof.surjective t)

private lemma surjInvSurjectiveEq (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    surjInvSurjective P (unitAddTorus x) = P x := by
  set y := Function.surjInv isOpenQuotientMapInProof.surjective (unitAddTorus x)
  have hy : unitAddTorus y = unitAddTorus x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma continuousInProof_82 (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (surjInvSurjective P) := by
  rw [← isOpenQuotientMapInProof.continuous_comp_iff]
  have h : surjInvSurjective P ∘ unitAddTorus = P := funext (surjInvSurjectiveEq P hP)
  rw [h]
  exact hPc

private lemma measurableSetUnivIoc : MeasurableSet (univIoc (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma univIoc_2 : univIoc (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma volumeUnivIoc : volume (univIoc (g := g)) = 1 := by
  simp [univIoc, volume_pi_pi, Real.volume_Ioc]

private lemma integrableOnUnivIoc {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F univIoc :=
  (hF.continuousOn.integrableOn_Icc).mono_set univIoc_2

private lemma addEqUnivIoc :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = univIoc := by
  ext x; simp [univIoc]

private lemma integralEqUnivIoc (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, surjInvSurjective P t = ∫ x in univIoc, P x := by
  rw [integral_preimage _ 0, addEqUnivIoc]
  congr 1 with x
  exact surjInvSurjectiveEq P hP x

private lemma univIocIdentity_2 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in univIoc, P (t + x) = ∫ x in univIoc, P x := by
  have hEvalGtElim : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← integralEqUnivIoc P hP, ← integralEqUnivIoc (fun x => P (t + x)) hEvalGtElim]
  have h : ∀ s, surjInvSurjective (fun x => P (t + x)) s = surjInvSurjective P (unitAddTorus t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := isOpenQuotientMapInProof.surjective s
    rw [surjInvSurjectiveEq _ hEvalGtElim]
    have : unitAddTorus t + unitAddTorus x = unitAddTorus (t + x) := rfl
    rw [this, surjInvSurjectiveEq _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (surjInvSurjective P) (unitAddTorus t)

private lemma singleIdentity_75 (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma differentiableAtGtUnivIoc (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have hmapImpl : Continuous (fun p : (Fin g → ℝ) × ℂ => arithmeticAbelianHeights_346 p.1 + (w + p.2 • e)) :=
    (continuousInProof_74.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => arithmeticAbelianHeights_346 p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image hmapImpl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (arithmeticAbelianHeights_346 x + (w + s • e))) :=
    fun s => hd.continuous.comp (continuousInProof_74.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (arithmeticAbelianHeights_346 x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (arithmeticAbelianHeights_346 x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (arithmeticAbelianHeights_346 x + (w + s • e))) s =
        fderiv ℂ h (arithmeticAbelianHeights_346 x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => arithmeticAbelianHeights_346 x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (arithmeticAbelianHeights_346 x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (arithmeticAbelianHeights_346 x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (continuousInProof_74.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (arithmeticAbelianHeights_346 x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (integrableOnUnivIoc (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSetUnivIoc).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨univIoc_2 hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact integrableOnUnivIoc continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma univIocIdentity_3 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + eqnInProof m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + (w + s • Pi.single j 1)) =
      ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + w) := by
  set φ := fun s : ℂ => ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + (w + s • Pi.single j 1)) with hφ
  have hHasDerivAtEqDifferentiableAt := differentiableAtGtUnivIoc h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (arithmeticAbelianHeights_346 (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (arithmeticAbelianHeights_346 x + (w + s • Pi.single j 1)) := by
      intro x m; rw [addIdentity_1222, add_right_comm, hp]
    have key := univIocIdentity_2 (fun x => h (arithmeticAbelianHeights_346 x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have hvImpl : ∀ x : Fin g → ℝ, arithmeticAbelianHeights_346 (Pi.single j t + x) + (w + s • Pi.single j 1) =
        arithmeticAbelianHeights_346 x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [arithmeticAbelianHeights_346]; ring
      · simp [arithmeticAbelianHeights_346, hi]
    simp only [hvImpl] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (hHasDerivAtEqDifferentiableAt s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => hHasDerivAtEqDifferentiableAt s) hderiv s 0
  simpa [hφ] using this

private lemma univIocIdentity (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + eqnInProof m) = h z) (w : Fin g → ℂ) :
    ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + w) = ∫ x in univIoc, h (arithmeticAbelianHeights_346 x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in univIoc, h (arithmeticAbelianHeights_346 x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in univIoc, h (arithmeticAbelianHeights_346 x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), singleIdentity_75,
        univIocIdentity_3 h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma prodGt_5 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hrestImpl := prodGt_5 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hrestImpl (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summableGtExp_16 :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma sumIdentity_526 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    eqnInProof k ⬝ᵥ arithmeticAbelianHeights_346 x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [eqnInProof, arithmeticAbelianHeights_346, dotProduct]

private lemma expIdentity_252 (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    expInProof_138 k (z + z') = expInProof_138 k z * expInProof_138 k z' := by
  simp only [expInProof_138, dotProduct_add, mul_add, exp_add]

private lemma expIdentity_180 (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_138 (k + l) z = expInProof_138 k z * expInProof_138 l z := by
  have h : eqnInProof (k + l) = eqnInProof k + eqnInProof l := by funext j; simp [eqnInProof]
  simp only [expInProof_138, h, add_dotProduct, mul_add, exp_add]

private lemma expEqOne_32 (z : Fin g → ℂ) : expInProof_138 0 z = 1 := by
  simp [expInProof_138, eqnInProof, dotProduct]

private lemma expEqOne_29 (k : Fin g → ℤ) : expInProof_138 k 0 = 1 := by
  simp [expInProof_138]

private lemma expEqOne_20 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_138 (-k) z * expInProof_138 k z = 1 := by
  rw [← expIdentity_180, neg_add_cancel, expEqOne_32]

private lemma expEqOne_31 (k m : Fin g → ℤ) : expInProof_138 k (eqnInProof m) = 1 := by
  have h : eqnInProof k ⬝ᵥ eqnInProof m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [eqnInProof, dotProduct]
  rw [expInProof_138, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma expIdentity_306 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖expInProof_138 k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [expInProof_138, Complex.norm_exp]
  congr 1
  simp [eqnInProof, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma expEqOne_15 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖expInProof_138 k (arithmeticAbelianHeights_346 x)‖ = 1 := by
  rw [expIdentity_306]
  simp [arithmeticAbelianHeights_346]

private lemma differentiableExp_3 (k : Fin g → ℤ) : Differentiable ℂ (expInProof_138 k) := by
  unfold expInProof_138 dotProduct
  fun_prop

private lemma mFourierEqExp_2 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (unitAddTorus x) = expInProof_138 k (arithmeticAbelianHeights_346 x) := by
  simp only [mFourier, ContinuousMap.coe_mk, unitAddTorus, fourier_coe_apply, expInProof_138,
    sumIdentity_526]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def univIocExp (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in univIoc, expInProof_138 (-k) (arithmeticAbelianHeights_346 x) * f (arithmeticAbelianHeights_346 x)

private lemma univIocEqExp (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + eqnInProof m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in univIoc, expInProof_138 (-k) (arithmeticAbelianHeights_346 x) * f (arithmeticAbelianHeights_346 x + w) =
      expInProof_138 k w * univIocExp f k := by
  have hh : Differentiable ℂ (fun z => expInProof_138 (-k) z * f z) :=
    (differentiableExp_3 _).mul hd
  have hEvalDistinct : ∀ z (m : Fin g → ℤ), expInProof_138 (-k) (z + eqnInProof m) * f (z + eqnInProof m) =
      expInProof_138 (-k) z * f z := by
    intro z m; rw [expIdentity_252, expEqOne_31, mul_one, hp]
  have key := univIocIdentity (fun z => expInProof_138 (-k) z * f z) hh hEvalDistinct w
  simp only [expIdentity_252] at key
  rw [univIocExp, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := expEqOne_20 k w
  linear_combination (-(expInProof_138 (-k) (arithmeticAbelianHeights_346 x) * f (arithmeticAbelianHeights_346 x + w))) * h1

private lemma normLeExp_38 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + eqnInProof m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖univIocExp f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have hmapImpl : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      arithmeticAbelianHeights_346 p.1 + I • arithmeticAbelianHeights_346 p.2) :=
    (continuousInProof_74.comp continuous_fst).add
      ((continuousInProof_74.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => arithmeticAbelianHeights_346 p.1 + I • arithmeticAbelianHeights_346 p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image hmapImpl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with hydef
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := univIocEqExp f hd hp k (I • arithmeticAbelianHeights_346 y)
  have hc : univIocExp f k = expInProof_138 (-k) (I • arithmeticAbelianHeights_346 y) *
      ∫ x in univIoc, expInProof_138 (-k) (arithmeticAbelianHeights_346 x) * f (arithmeticAbelianHeights_346 x + I • arithmeticAbelianHeights_346 y) := by
    rw [key, ← mul_assoc, expEqOne_20, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • arithmeticAbelianHeights_346 y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, arithmeticAbelianHeights_346, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖expInProof_138 (-k) (I • arithmeticAbelianHeights_346 y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [expIdentity_306]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in univIoc, expInProof_138 (-k) (arithmeticAbelianHeights_346 x) *
      f (arithmeticAbelianHeights_346 x + I • arithmeticAbelianHeights_346 y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := univIoc (g := g))
      (C := M) (by simp [volumeUnivIoc]) (f := fun x => expInProof_138 (-k) (arithmeticAbelianHeights_346 x) *
        f (arithmeticAbelianHeights_346 x + I • arithmeticAbelianHeights_346 y)) fun x hx => by
      rw [norm_mul, expEqOne_15, one_mul]
      exact hM _ ⟨(x, y), ⟨univIoc_2 hx, hy⟩, rfl⟩
    simpa [Measure.real, volumeUnivIoc] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma hasSumGtExp_7 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + eqnInProof m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => univIocExp f k * expInProof_138 k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (arithmeticAbelianHeights_346 x + z) with hPdef
  have hPc : Continuous P := hd.continuous.comp (continuousInProof_74.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [addIdentity_1222, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨surjInvSurjective P, continuousInProof_82 P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = univIocExp f k * expInProof_138 k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [addEqUnivIoc, mul_comm, ← univIocEqExp f hd hp k z]
    congr 1 with x
    change mFourier (-k) (unitAddTorus x) • surjInvSurjective P (unitAddTorus x) = _
    rw [surjInvSurjectiveEq P hP, mFourierEqExp_2, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with hSubmoduleConditionEqMaxSubmodule
  obtain ⟨M, hM⟩ := normLeExp_38 f hd hp R (by positivity)
  have hM0Impl : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have hHsumIdentity : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (prodGt_5 g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => summableGtExp_16).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded hHsumIdentity fun k => ?_
    rw [hcoeff, norm_mul, expIdentity_306, ← Real.exp_sum]
    have hexpImpl : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [hSubmoduleConditionEqMaxSubmodule, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖univIocExp f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpImpl) hM0Impl
  have key := hasSum_mFourier_series_apply_of_summable hsum (unitAddTorus 0)
  have h0 : arithmeticAbelianHeights_346 (0 : Fin g → ℝ) = 0 := by funext j; simp [arithmeticAbelianHeights_346]
  convert key using 1
  · funext k
    rw [hcoeff, mFourierEqExp_2, smul_eq_mul, h0, expEqOne_29, mul_one]
  · change _ = surjInvSurjective P (unitAddTorus 0)
    rw [surjInvSurjectiveEq P hP]
    simp [P, h0]

private lemma expIdentity_168 {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : DifferentiableExpCondition_4 a τ f) (k m : Fin g → ℤ) :
    expInProof_138 k (τ *ᵥ eqnInProof m) * univIocExp f k =
      exp (-(Real.pi * I * a * (eqnInProof m ⬝ᵥ τ *ᵥ eqnInProof m))) *
        univIocExp f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + eqnInProof m) = f z := fun z m => (hf.2 m z).1
  rw [← univIocEqExp f hf.1 hp k, univIocExp, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (arithmeticAbelianHeights_346 x)).2]
  have hm : eqnInProof (-((a : ℤ) • m)) = -((a : ℂ) • eqnInProof m) := by
    funext j; simp [eqnInProof]
  have h1 : expInProof_138 (-(k + (a : ℤ) • m)) (arithmeticAbelianHeights_346 x) = expInProof_138 (-k) (arithmeticAbelianHeights_346 x) *
      exp (-(2 * Real.pi * I * a * (eqnInProof m ⬝ᵥ arithmeticAbelianHeights_346 x))) := by
    rw [neg_add, expIdentity_180]
    congr 1
    rw [expInProof_138, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma dotProductMulVecMulVecTransposeEq_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma addEqPow_51 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := dotProductMulVecMulVecTransposeEq_2 hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def expInProof_129 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  univIocExp f k * exp (-(Real.pi * I / a * (eqnInProof k ⬝ᵥ τ *ᵥ eqnInProof k)))

private lemma expIdentity_220 {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : DifferentiableExpCondition_4 a τ f) (k m : Fin g → ℤ) :
    expInProof_129 a τ f (k + (a : ℤ) • m) = expInProof_129 a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := expIdentity_168 hf k m
  set A := Real.pi * I * a * (eqnInProof m ⬝ᵥ τ *ᵥ eqnInProof m)
  have hc : univIocExp f (k + (a : ℤ) • m) =
      exp A * expInProof_138 k (τ *ᵥ eqnInProof m) * univIocExp f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hvImpl : eqnInProof (k + (a : ℤ) • m) = eqnInProof k + (a : ℂ) • eqnInProof m := by
    funext j; simp [eqnInProof]
  rw [expInProof_129, expInProof_129, hc, hvImpl, addEqPow_51 hτ, expInProof_138]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem haNe : MatrixSiegelCondition_43 := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + eqnInProof m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have hrrImpl : r = r' := by exact_mod_cast h1
    subst hrrImpl
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have htermImpl : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      expInProof_129 a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      univIocExp f (idx (u, n)) * expInProof_138 (idx (u, n)) z := by
    intro z u n
    have hIdxEqAdd : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← expIdentity_220 ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← hIdxEqAdd]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • eqnInProof (idx (u, n)) := by
      funext j
      simp only [eqnInProof, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, expInProof_129, expInProof_138, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, expInProof_129 a τ f (fun j => ((u j : ℕ) : ℤ)) •
      expInProof_32 a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := hasSumGtExp_7 f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have hSLeUniv : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => univIocExp f k * expInProof_138 k z) ∘ e) (u, n))
          (expInProof_129 a τ f (fun j => ((u j : ℕ) : ℤ)) *
            expInProof_32 a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [expInProof_32, ← tsum_mul_left]
      exact tsum_congr fun n => htermImpl z u n
    have hsum := hs.prod_fiberwise hSLeUniv
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Arithmetic.AbelianHeights
