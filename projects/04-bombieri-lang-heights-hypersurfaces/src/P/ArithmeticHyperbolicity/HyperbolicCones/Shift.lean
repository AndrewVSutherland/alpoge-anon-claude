import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.AddIdentity
import P.ArithmeticHyperbolicity.HyperbolicCones.MulBound
import P.ArithmeticHyperbolicity.HyperbolicCones.StarRingEndDetIdentity

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open OneImContDiffWithinAtTheory

private lemma fderivIdentity_12 {N : ℕ} {ι : Type} [Fintype ι] (e : ι → Space N → ℝ) (p : ι → ℝ) (y V : Space N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    fderivInProof (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * fderivInProof (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [fderivInProof, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma contDiffAtInProof_10 {N n : ℕ} {ψ : Space N → ℝ} (hψ : ContDiffOnCondition ψ) {χ : Space n → Space N}
    {t : Space n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma fderivIdentity_44 {N : ℕ} {h : Space N → ℝ} (hh : ContDiffOnCondition h) {c : ℂ} (hc : c ≠ 0)
    {x : Space N} (hx : x ≠ 0) (W : Space N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : Space N →L[ℝ] Space N := (c • ContinuousLinearMap.id ℂ (Space N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma eqnConditionFderiv {N n : ℕ} (C : Cone N n) {χ : Space n → Space N} {t : Space n}
    (hF : C.OrthonormalCondition (χ t) (spaceInProof χ t)) (e : Space n) : C.EqnCondition (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • tendstoGtAtTop_3 k := by
    ext m
    simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [spaceInProof, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def arithmeticHyperbolic_16 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : Space N) : ℝ :=
  ∑ i, p i * starRingEndDetIdentity i y

private lemma contDiffOnSum {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    ContDiffOnCondition (arithmeticHyperbolic_16 p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (contDiffAtDiv i).1, fun c y hc => ?_⟩
  simp [arithmeticHyperbolic_16, (contDiffAtDiv _).2 c y hc]

private lemma addApply {N : ℕ} {f g : Space N → ℝ} (hf : ContDiffOnCondition f) (hg : ContDiffOnCondition g) :
    ContDiffOnCondition (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma finrankStrictBound_16 {n : ℕ} :
    finrank ℝ (Space n) < finrank ℝ (ℝ × (Space n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (Space n →L[ℝ] ℝ) = finrank ℝ (Space n) := by
    rw [← (LinearMap.toContinuousLinearMap : (Space n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma fderivIdentity_143 {N n : ℕ} (C : Cone N n) (hC : ConeIsCompactCondition)
    (f : Space N → ℝ) (hf : ContDiffOnCondition f)
    (y₀ : Space N) (hy₀ : y₀ ∈ C.pts) : ∃ S ∈ 𝓝[C.pts] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.pts ∩ S, f y + arithmeticHyperbolic_16 p y = 0 ∧
        ∀ V, C.EqnCondition y V → fderiv ℝ (f + arithmeticHyperbolic_16 p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, locInl⟩, -, hparImpl, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, hEvalSubringEqZero, hValueEqZero_20, hShift_3⟩ := hparImpl V₀ locInl
  have hEqInProof_49 : χ 0 = y₀ := by simpa [spaceInProof] using congrFun hValueEqZero_20 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.OrthonormalCondition (χ t) (spaceInProof χ t)}
  have hU0Impl : U ∈ 𝓝 0 := interior_mem_nhds.2 (hEvalSubringEqZero.eventually_analyticAt.and hShift_3)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.OrthonormalCondition (χ t) (spaceInProof χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.OrthonormalCondition (χ t) (spaceInProof χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 hEvalSubringEqZero hEqInProof_49 hShift_3 U hU0Impl, ?_⟩
  have hsmImpl : ∀ t ∈ U, ∀ ψ : Space N → ℝ, ContDiffOnCondition ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => contDiffAtInProof_10 hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : Space n → ℝ × (Space n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → Space n → ℝ × (Space n →L[ℝ] ℝ) :=
    fun i t => (starRingEndDetIdentity i (χ t), fderiv ℝ (starRingEndDetIdentity i ∘ χ) t)
  let L : Space n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (Space n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have hShiftIdentity_3 : ∀ t ∈ U, ∀ p, L t p = (arithmeticHyperbolic_16 p (χ t), fderiv ℝ (arithmeticHyperbolic_16 p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (arithmeticHyperbolic_16 p ∘ χ) (∑ i, p i • fderiv ℝ (starRingEndDetIdentity i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((hsmImpl t ht _ (contDiffAtDiv i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, arithmeticHyperbolic_16, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((hsmImpl t ht f hf).of_le (by simp)).prodMk ((hsmImpl t ht f hf).fderiv_right (by simp))
  have hvImpl : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((hsmImpl t ht _ (contDiffAtDiv i)).of_le (by simp)).prodMk
      ((hsmImpl t ht _ (contDiffAtDiv i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (hvImpl i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := existsSpace_2 (spaceInProof χ t) hF.2.2
      (Fin.cons 0 fun j => (l (tendstoGtAtTop_3 j) : ℂ) - I * l (I • tendstoGtAtTop_3 j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [spaceInProof] using hu 0
    obtain ⟨q, hq0Impl, hNatDegreeStrictBound⟩ := sumEqFderiv (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → arithmeticHyperbolic_16 q₁ y = 1 := fun y hy => by
      rw [← sumEqOne_3 y hy]
      simp [arithmeticHyperbolic_16, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [hShiftIdentity_3 t ht]
      have logHeightLeFinrank : arithmeticHyperbolic_16 q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [logHeightLeFinrank.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [hShiftIdentity_3 t ht]
      refine Prod.ext (by simpa [arithmeticHyperbolic_16] using hq0Impl) ?_
      ext e
      have hDLtQ : DifferentiableAt ℝ (arithmeticHyperbolic_16 q) (χ t) :=
        ((contDiffOnSum q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have hHasFDerivAtEqDifferentiableAt : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(hDLtQ.hasFDerivAt.comp t hHasFDerivAtEqDifferentiableAt).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * starRingEndDetIdentity i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [hNatDegreeStrictBound, star_star]
      have he : e = ∑ k, e k • tendstoGtAtTop_3 k := by
        ext m
        simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (tendstoGtAtTop_3 k) + (e k).im * l (I • tendstoGtAtTop_3 k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • tendstoGtAtTop_3 k = (e k).re • tendstoGtAtTop_3 k + (e k).im • (I • tendstoGtAtTop_3 k) := by
          ext m
          simp only [tendstoGtAtTop_3, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [spaceInProof, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (DimHDimHImageLeOfLocallyLipschitzTheory.addIdentity_310 U isOpen_interior a L ha hLc hsurj
    finrankStrictBound_16)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := addApply hf (contDiffOnSum p)
  refine ⟨t, ht, ?_⟩
  have hdfImpl := ((hsmImpl t ht f hf).differentiableAt (by simp))
  have torsionPoints := ((hsmImpl t ht _ (contDiffOnSum p)).differentiableAt (by simp))
  have hcomp : (f + arithmeticHyperbolic_16 p) ∘ χ = f ∘ χ + arithmeticHyperbolic_16 p ∘ χ := rfl
  have hDenLeH : DifferentiableAt ℝ (f + arithmeticHyperbolic_16 p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hHasFDerivAtEqDifferentiableAt : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [hShiftIdentity_3 t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (contDiffOnSum p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (arithmeticHyperbolic_16 p ∘ χ) t =
        fderiv ℝ ((f + arithmeticHyperbolic_16 p) ∘ χ) t := by
      rw [hcomp, fderiv_add hdfImpl torsionPoints]
    have h2 : fderiv ℝ ((f + arithmeticHyperbolic_16 p) ∘ χ) t e =
        fderiv ℝ (f + arithmeticHyperbolic_16 p) (χ t) (fderiv ℂ χ t e) := by
      rw [(hDenLeH.hasFDerivAt.comp t hHasFDerivAtEqDifferentiableAt).fderiv]
      rfl
    have hW := eqnConditionFderiv C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.EqnCondition (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, fderivIdentity_44 hh hc hx, hT _ hT']
    rfl

theorem mulBoundCard : ArithmeticHyperbolicCondition_20 := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    FderivOfIsOpenContinuousOnFderivOfTheory.mulBoundInProof_119 hL hG _ (contDiffAtDiv i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with hMaxSqrtEqMax
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have hCardIdentity_51 : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [hMaxSqrtEqMax]
    field_simp
  set notInPrime := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.pts, f y + arithmeticHyperbolic_16 p y = 0 ∧
    ∀ V, C.EqnCondition y V → fderiv ℝ (f + arithmeticHyperbolic_16 p) y V = 0}
  have hBad : volume notInPrime = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.pts) => fderivIdentity_143 C hC f hf y hy
    obtain ⟨T, hTs, isPreconnectedInProof_12, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff isPreconnectedInProof_12).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, hSupportEqBy_8, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, hSupportEqBy_8, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ notInPrime := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon hBad)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨arithmeticHyperbolic_16 p, contDiffOnSum p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |arithmeticHyperbolic_16 p y| ≤ ∑ i, |p i * starRingEndDetIdentity i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (oneBound_128 i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← hCardIdentity_51]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have hBallMembership_7 : 0 ≤ measurableEqCons y V := ((hG N 0).2 y hy).2 V |>.2.1
    have hsmImpl : ∀ i, ContDiffAt ℝ 2 (starRingEndDetIdentity i) y := fun i =>
      ((contDiffAtDiv i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |fderivInProof (fun z => ∑ i, p i * starRingEndDetIdentity i z) y V| ≤ η * measurableEqCons y V
    rw [fderivIdentity_12 _ p y V hsmImpl]
    calc |∑ i, p i * fderivInProof (starRingEndDetIdentity i) y V| ≤ ∑ i, |p i * fderivInProof (starRingEndDetIdentity i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * measurableEqCons y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hBallMembership_7
      _ = (∑ i, |K i|) * ρ * measurableEqCons y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * measurableEqCons y V := by
          refine mul_le_mul_of_nonneg_right ?_ hBallMembership_7
          rw [← hCardIdentity_51]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact hpB ⟨y, hy, h0, hcon⟩

end Arithmetic.Hyperbolic
