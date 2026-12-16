import P.MilnorWoodMethod.RootMonodromy.BirationalData
import P.MilnorWoodMethod.RootMonodromy.Separable
import P.MilnorWoodMethod.RootMonodromy.IsClosedMapGt
import P.MilnorWoodMethod.RootMonodromy.ExistsContinuousOnBall
import P.MilnorWoodMethod.RootMonodromy.HdiscIsOpen

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy
open AddOfLeftResultantEqZeroIffTheory IsClosedMapIsProperMapTheory ImageMemToOpenPartialHomeomorphTheory CoeEqCoeConnectedComponentsLiftTheory

variable {k d : ℕ}

private theorem derivativeEqSum (u : ComputableIrreducibleCondition k d) (T Y : ℂ) : (derivative (u.F T)).eval Y =
    k * Y ^ (k - 1) + ∑ p : CardZModCondition k, u.1 p * T ^ (p.1.1 : ℕ) * ((p.1.2 : ℕ) * Y ^ ((p.1.2 : ℕ) - 1)) := by
  have h0 : ∀ n : ℕ, derivative (C T ^ n) = 0 := fun n => by rw [← C_pow, derivative_C]
  simp [ComputableIrreducibleCondition.F, derivative_X_pow, eval_finsetSum, mul_assoc, h0]

private theorem isCoveringMapOnGtSeparable (hk : 0 < k) :
    IsCoveringMapOn (fun z : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable} := by
  apply (isClosedMapGt hk).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w _
    have hNeInProof : w.1.F w.2 ≠ 0 := (monicEqK hk w.1 w.2).1.ne_zero
    refine Set.Finite.of_finite_image (f := fun z => z.1.2) ((Polynomial.finite_setOfPred_isRoot hNeInProof).subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hz
      have := z.2
      rw [hz] at this
      exact this
    · intro z hz z' hz' h
      simp only [mem_preimage, mem_singleton_iff] at hz hz'
      exact Subtype.ext (Prod.ext (hz.trans hz'.symm) h)
  · rintro ⟨⟨w₀, Y₀⟩, hr⟩ hw
    obtain ⟨S, V, g, hS, hV, h0S, hHuniq_2, hg, -, hgV, huniq⟩ := existsContinuousOnBall hw hr
    classical
    refine ⟨{ toFun := fun z => z.1.1
              invFun := fun w => if h : w ∈ V then ⟨(w, g w), (hgV w h).2⟩ else ⟨(w₀, Y₀), hr⟩
              source := {z | z.1 ∈ S}
              target := V
              map_source' := fun z hz => (huniq z.1 hz z.2).1
              map_target' := fun w hw => by simp [hw, (hgV w hw).1]
              left_inv' := fun z hz => by
                obtain ⟨h1, h2⟩ := huniq z.1 hz z.2
                apply Subtype.ext
                simp [h1, h2]
              right_inv' := fun w hw => by simp [hw]
              open_source := hS.preimage continuous_subtype_val
              open_target := hV
              continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
              continuousOn_invFun := ?_ }, h0S, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsInducing.subtypeVal.continuous_iff.2
    refine (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hg)).congr fun w => ?_
    simp [Set.domRestrict]
    rfl

private theorem isOpenSeparable_2 (hk : 0 < k) : IsOpen {w : ComputableIrreducibleCondition k d × ℂ | (w.1.F w.2).Separable} := by
  have hcont : Continuous fun z : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} =>
      (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 := by
    simp only [derivativeEqSum]
    fun_prop
  have hC := isClosedMapGt (d := d) hk {z | (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 = 0}
    (isClosed_eq hcont continuous_const)
  convert hC.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Subtype.exists, exists_prop]
  rw [← not_iff_not, not_not, separableIffIsRoot]
  constructor
  · rintro ⟨Y, h1, h2⟩
    exact ⟨(w, Y), h1, h2, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩
    exact ⟨z.2, h1, h2⟩

theorem hopenSeparable : ArithmeticCondition_472 := by
  intro _ haveILimUnder k d hk
  obtain ⟨ρ, W, hρ, -, hinf⟩ := haveILimUnder k d hk
  have hopen := isOpenSeparable_2 (d := d) hk
  refine ⟨isCoveringMapOnGtSeparable hk, hopen, fun u => ⟨monicEqK hk u, ?_, ?_, ?_, ?_⟩⟩
  · refine separableInProof hk u ⟨((|ρ u| + 1 : ℝ) : ℂ) ^ k, (hinf u _ ?_).2.1⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self (ρ u)]
  · set R := max (ρ u + 1) 1
    refine ⟨R ^ k, ?_⟩
    filter_upwards [hρ.continuousAt.eventually (gt_mem_nhds (lt_add_one (ρ u)))] with u' hu' T hT
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T hk
    refine (hinf u' t ?_).2.1
    rw [norm_pow] at hT
    have : R < ‖t‖ := lt_of_pow_lt_pow_left₀ k (norm_nonneg t) hT
    linarith [le_max_left (ρ u + 1) 1]
  · exact fun β hβ => hdiscIsOpen hk (isCoveringMapOnGtSeparable hk) hopen u β hβ
  · intro O Y hO hY hPolynomialMembership T₀ hT₀
    obtain ⟨-, hs, hr⟩ := hPolynomialMembership T₀ hT₀
    obtain ⟨S, V, g, hS, -, h0S, -, -, hgd, -, huniq⟩ := existsContinuousOnBall (w₀ := (u, T₀)) hs hr
    have hLocGt : ContinuousAt Y T₀ := hY.continuousAt (hO.mem_nhds hT₀)
    have logHeightLeFinrank : ∀ᶠ T in 𝓝 T₀, ((u, T), Y T) ∈ S :=
      (continuousAt_const.prodMk continuousAt_id |>.prodMk hLocGt).eventually (hS.mem_nhds h0S)
    have heq : (fun T => g (u, T)) =ᶠ[𝓝 T₀] Y := by
      filter_upwards [logHeightLeFinrank, hO.mem_nhds hT₀] with T h1 h2
      exact (huniq _ h1 (hPolynomialMembership T h2).2.2).2
    have hd : DifferentiableAt ℂ (fun T => g (u, T)) T₀ :=
      hgd.comp T₀ (differentiableAt_const _ |>.prodMk differentiableAt_id)
    exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end Arithmetic.MilnorWood.RootMonodromy
