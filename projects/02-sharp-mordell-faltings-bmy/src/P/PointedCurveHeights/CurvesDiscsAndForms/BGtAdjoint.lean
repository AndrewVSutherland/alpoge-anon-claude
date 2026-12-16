import P.PointedCurveHeights.CurvesDiscsAndForms.ContainsSpecialLinearMatrixCondition

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.TupleHeightInequality
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma isEvenlyCoveredToIsEvenlyCovered (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma spaceOnePosMap {d : ℕ} {y : X → Space d} (hy : Continuous y) : ContinuousInjectiveCondition_2 y (id : X → X) := by
  refine ⟨⟨Space d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (Space d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuousOnInProof_4 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => detIdentity (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuousOnInProof_5 {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (sNeMass s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma oneLeDetIdentity_2 {d : ℕ} (v : Space (d + 2)) (hvImpl : v 1 = 1) : 1 ≤ detIdentity v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [hvImpl] using h

private lemma fMembership_8 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) : f ∈ U.isBoundedAtImInftyGtModularForm φ' := by
  obtain ⟨differentiableAtGtTop, zero, C, hC⟩ := hf
  refine ⟨differentiableAtGtTop, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma mulMemAdd_8 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) (hg : g ∈ U.isBoundedAtImInftyGtModularForm φ') :
    f * g ∈ U.isBoundedAtImInftyGtModularForm (φ + φ') := by
  obtain ⟨differentiableAtGtTop, zero, C, hC⟩ := hf
  obtain ⟨mulVecMulVecAddBoundGt, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (differentiableAtGtTop O σ hσ).mul (mulVecMulVecAddBoundGt O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma powMembership_19 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.isBoundedAtImInftyGtModularForm ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine fMembership_8 U (fun x _ => le_of_eq ?_) (mulMemAdd_8 U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem bGtAdjoint : ContainsSpecialLinearMatrixCondition_5 := by
  intro bGt adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have fderivIdentity_2 := bGt.fderivIdentity_2 n X U hU.1
  have finsuppSingle_54 : ∀ x, 0 ≤ maxLeRange y x := fun x => Real.log_nonneg (oneLeDetIdentity_2 (y x) ((hy.2.1 x).2.2))
  have finsuppSingle_55 : Continuous (maxLeRange y) := by
    have : Continuous fun x => detIdentity (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (oneLeDetIdentity_2 (y x) ((hy.2.1 x).2.2))).ne'
  have hContentIdentity : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (sNeMass W) U.Ω := continuousOnInProof_5 fun i => fderivIdentity_2.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (sNeMass W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (continuousOnInProof_4 U fderivIdentity_2.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have hCastPosIdentity : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, hValueNeZero_31⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, hCenterNeTop⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - maxLeRange y) + maxLeRange y with hΛ
  have hCardLePow_2 : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (hContentIdentity.sub finsuppSingle_55.continuousOn)).add finsuppSingle_55.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz hNeInProof
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hNeInProof
    exact ⟨x, by_contra fun icc_27 => hx (hz x icc_27), hx⟩
  obtain ⟨x₂, hx₂, hConnectedComponentIn⟩ := support h₂ hh₂.2.1 hCenterNeTop
  have dense := (fderivIdentity_2.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 hValueNeZero_31)).1 hx₂
  have isOpenMemTarget : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (fderivIdentity_2.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne hConnectedComponentIn
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (isOpenMemTarget.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, hContinuousOn_3, hByIdentity_22, hContinuousOn_2⟩ := ev.exists
  have hEffectiveFormEqBy_2 : U.EffectiveFormImpl Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine fMembership_8 U (fun x hx => ?_) (mulMemAdd_8 U (powMembership_19 U hh₁ _ (by positivity))
        (powMembership_19 U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := finsuppSingle_54 x
      have hqqImpl : (q : ℝ) * (1 / q) = 1 := by field_simp
      have hMStrictBound : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - maxLeRange y x) + maxLeRange y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - maxLeRange y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * maxLeRange y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * maxLeRange y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, hqqImpl,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * maxLeRange y x * hMStrictBound
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ hContinuousOn_2) (pow_ne_zero _ hContinuousOn_3) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb hCardLePow_2 hEffectiveFormEqBy_2
  have hbdImpl : U.countableLeIntermediateField (U.gramEqDet y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.isBoundedAtImInftyGtModularForm (κ + U.gramEqDet y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (isEvenlyCoveredToIsEvenlyCovered U) (spaceOnePosMap hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • maxLeRange y = U.gramEqDet y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, SpaceMvPolynomialIsCoveringMapOnData.gramEqDet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.gramEqDet y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • maxLeRange y := by
    funext x
    simp only [hM, SpaceMvPolynomialIsCoveringMapOnData.gramEqDet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ hbdImpl hg, hg0⟩

end Arithmetic.MilnorWood.TupleHeightInequality
