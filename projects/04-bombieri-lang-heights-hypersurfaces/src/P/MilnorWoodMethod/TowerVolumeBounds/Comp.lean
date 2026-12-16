import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Core

section ModelIsAdmissibleCondition
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {x : X}

private lemma SpaceMvPolynomialIsCoveringMapOnData.OpensDifferentiableAtToMulData.comp {f : X → ℂ} (h : U.OpensDifferentiableAtToMulData f) : (U.comp x).OpensDifferentiableAtToMulData f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_3.comp {f : X → ℂ} (h : U.MvPolynomialEvalCondition_3 f) : (U.comp x).MvPolynomialEvalCondition_3 f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨SpaceMvPolynomialIsCoveringMapOnData.OpensDifferentiableAtToMulData.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma SpaceMvPolynomialIsCoveringMapOnData.LinearIndependentCondition.comp {B : X → ℝ} (h : U.LinearIndependentCondition B) : (U.comp x).LinearIndependentCondition B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_3.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition.comp {φ : X → ℝ} (h : U.ContinuousOnClosedBallCondition φ) : (U.comp x).ContinuousOnClosedBallCondition φ :=
  Submodule.span_mono (fun _ hB => SpaceMvPolynomialIsCoveringMapOnData.LinearIndependentCondition.comp hB) h

private lemma SpaceMvPolynomialIsCoveringMapOnData.IsCoveringMapOnCondition.comp {φ : X → ℝ} (h : U.IsCoveringMapOnCondition φ) : (U.comp x).IsCoveringMapOnCondition φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', SpaceMvPolynomialIsCoveringMapOnData.LinearIndependentCondition.comp hB, SpaceMvPolynomialIsCoveringMapOnData.LinearIndependentCondition.comp hB', hφ⟩

private lemma isOpenConnectedComponentIn {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (hWInclusion : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v hvImpl
  have hvW : v ∈ W := connectedComponentIn_subset W x hvImpl
  obtain ⟨N, hNW, hN, aevalInProof_81⟩ := hloc v (hWInclusion hvW) W (hW.mem_nhds hvW)
  rw [connectedComponentIn_eq hvImpl]
  exact Filter.mem_of_superset aevalInProof_81 (hN.subset_connectedComponentIn (mem_of_mem_nhds aevalInProof_81) hNW)

private lemma isCoveringMapOnConnectedComponent {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (mvPowerSeriesPderiv : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (hMem_49 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have scaleInProof_5 : C ⊆ P := connectedComponentIn_subset _ _
  have hgcImpl : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (hMem_49 _ (scaleInProof_5 c.2))).comp (continuous_inclusion scaleInProof_5).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := isOpenConnectedComponentIn hloc (hU.inter mvPowerSeriesPderiv) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have hVpImpl : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have hSubtypeMk_3 : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have hSubtypeMk_4 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have hContinuousEqContinuousSubtypeVal : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have fderivIdentity_2 : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w hvImpl
    have : PreconnectedSpace V := Subtype.preconnectedSpace hVpImpl
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (hContinuousEqContinuousSubtypeVal j)
    rw [hC, connectedComponentIn_eq hvImpl]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have detIdentity_7 : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have hJImpl : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, scaleInProof_5 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    fderivIdentity_2 _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (detIdentity_7 ⟨c.1, scaleInProof_5 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, scaleInProof_5 c.1.2⟩, (hVU c.2).1⟩).2, hJImpl c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, fderivIdentity_2 _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [hSubtypeMk_3]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (detIdentity_7 ⟨c.1.1, scaleInProof_5 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (hSubtypeMk_3 _ _)) (Subtype.ext (hSubtypeMk_4 _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((hgcImpl.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion scaleInProof_5).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage hgcImpl, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma isCoveringMapOnDistinct (hU : U.MvPolynomialEvalCondition) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : Hyperbolic.Space n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine isCoveringMapOnConnectedComponent U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma connectedComponentInSubsetIs (hU : U.MvPolynomialEvalCondition) (hx : x ∈ U.Ω) : (U.comp x).IsConnectedCondition := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), isCoveringMapOnDistinct hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end ModelIsAdmissibleCondition

private lemma hBSubmodule {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ}
    (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma oneLeFactorial_5 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hlowImpl : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have hAddBound_17 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert hAddBound_17 using 2
    field_simp

private lemma tendstoGtFactorial (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have hupImpl : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupImpl ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (oneLeFactorial_5 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (oneLeFactorial_5 n μ hμ).2

theorem bGtCore : ModelConditionCondition_14 := by
  intro bGt coreInProof_3 levels primaryInProof star components n X _ A U ψ L hvar hbound bGtCore_3 hψ hL η hη
  obtain ⟨c, hc⟩ := primaryInProof n X A U hvar bGtCore_3
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have hBlockTriangularEqBy : U.ContinuousOnClosedBallCondition L := hBSubmodule hL
  obtain ⟨-, -, -, -, -, -, hDim_2, -⟩ := bGt.detIdentityZeroLeOne (n + 1) X U hvar.1
  have hαt : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span hDim_2
  have hSubmoduleIdentity_90 : U.ContinuousOnClosedBallCondition φ₀ := Submodule.sub_mem _ hBlockTriangularEqBy (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have hIntegralIdentityIdentity_4 : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.integralIdentity (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.integralIdentity φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((coreInProof_3.diamondInProof n X U φ₀ hvar hSubmoduleIdentity_90).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := hIntegralIdentityIdentity_4.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.ContinuousOnClosedBallCondition φ := Submodule.add_mem _ hSubmoduleIdentity_90 (Submodule.smul_mem _ _ hαt)
  have hMinpolyIdentity_13 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.integralIdentity φ < U.integralIdentity φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (tendstoGtFactorial n).mul_const (U.integralIdentity φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, hSubmoduleSpan⟩ := hMinpolyIdentity_13.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, hCastGtIdentity⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, hLevels_4, -⟩ := levels X A i
  have hcov := bGt.cover (n + 1) X (A.GenElimCondition i) U (A.proj i) _ hvar.1 (hLevels_4 (n + 1) U)
  have hSubtypeMk : V.IsConnectedCondition := connectedComponentInSubsetIs hcov.1 hz
  have hMapsToEqConnectedComponentInSubset : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have hProjIdentity : V.ContinuousOnClosedBallCondition (ψ ∘ A.proj i) := SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have hVMemL : V.IsCoveringMapOnCondition (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', hlowerEq⟩ := hL
    exact SpaceMvPolynomialIsCoveringMapOnData.IsCoveringMapOnCondition.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [hlowerEq]; rfl⟩
  obtain ⟨r, hr, hContinuousIdentity_5⟩ := components n i X A U z hvar hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with cellInProof_7
  have existsCongr : 0 < η' := by positivity
  have hstar := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound hSubtypeMk hMapsToEqConnectedComponentInSubset rfl hProjIdentity hVMemL hμ ht hCastGtIdentity η' existsCongr
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have hCoreIdentity_13 := coreInProof_3.diamondInProof_10 n X (A.GenElimCondition i) U (A.proj i) _ φ hvar (hLevels_4 (n + 1) U) hφt
  have hInfMatrixEqMult := (hContinuousIdentity_5 φ hφt).1
  filter_upwards [hstar, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, hLevels_6⟩ := levels X A j
  have hBInProof_3 : (L ∘ A.proj i) ∘ A.polynomialIdentity_2 hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (hLevels_6 i hij).1]
  have hSubtypeMk_2 := hj hij
  rw [hBInProof_3, hw] at hSubtypeMk_2
  have hdim := (hContinuousIdentity_5 L hBlockTriangularEqBy).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hFactorialIdentity_11 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [cellInProof_7]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).isBoundedAtImInftyGtModularForm (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.polynomialIdentity_2 hij)).isBoundedAtImInftyGtModularForm (L ∘ A.proj j)) := by exact_mod_cast hdim
  have hCircleMapIdentity_2 : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).isBoundedAtImInftyGtModularForm (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.polynomialIdentity_2 hij)).isBoundedAtImInftyGtModularForm (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.integralIdentity (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSubtypeMk_2 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.integralIdentity (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.integralIdentity φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hInfMatrixEqMult.trans hCoreIdentity_13) hK0
        · rw [hFactorialIdentity_11]
          exact mul_le_mul_of_nonneg_right hCircleMapIdentity_2 (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.integralIdentity φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.integralIdentity (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Arithmetic.MilnorWood.Core
