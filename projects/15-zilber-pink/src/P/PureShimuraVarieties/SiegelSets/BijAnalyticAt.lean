import P.SiegelModularVarieties.AnalyticZeroLoci.Congr
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul
import P.PureShimuraVarieties.SiegelSets.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.valuationSubringInProof
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.Z.subringInProof
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {s : ℕ} {w : CsImpl s}

lemma existsAlgebraicIndependentFind {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), MvPolynomialMemEvalIsPrimeData η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma analyticAtGtSum_2 {ι : Type} {f : ι → CsImpl s → ℂ} {u : ι → ℝ} {r : ℝ} (tendstoGtAtTop : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtInProof_8 tendstoGtAtTop (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.aevalNeIdeal (d i) hx j) isOpen_ball fun i _ ht => b i _ (SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.valuationEqOne_6 hx ht)
lemma oneBound_131 {κ : Type} [Fintype κ] {β : CsImpl s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, FrameValuationCondition (hasFDerivAtIdentity s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖mulIdentity_9 (hasFDerivAtIdentity s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (analyticAtMulIdentity analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : Dt} {M M' : ℕ} {γ δ : memPts D.n} {x p : MatrixMvPolynomialCondition D.n ℝ}
lemma subMembershipLePow (h : M' ∣ M) (g : γ ∈ D.subMembership M) : γ ∈ D.subMembership M' := subMembershipMembership_2 g fun i j => (Int.natCast_dvd_natCast.2 h).trans (zModEqOne g i j)
lemma computableGtTail {a : memPts D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.subMembership M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.subMembership M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.subMembership M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.subMembership (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (zModEqOne g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.subMembership (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have e3Impl : ∑' γ : D.subMembership (M' * (B + 1)), (D.subMembership M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (subMembershipLePow (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans e3Impl), norm_neg] at this
  exact this.false

variable (c : MatrixIsOpenConvexIsConnectedData D) {z z' : CsImpl s → CsImpl c.N}
def arithmeticActionBij (γ : memPts D.n) (z : CsImpl s → CsImpl c.N) (w : CsImpl s) : CsImpl c.N := c.cd (arithmeticAction γ (c.pt (z w)))
open Classical in
def matrixGtCoeff (W : Set (MatrixMvPolynomialCondition D.n ℝ)) (F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ) (z : CsImpl s → CsImpl c.N) (w : CsImpl s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma bijSubMembershipMem {v : CsImpl c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma arithmeticActionIdentity_55 (g : γ ∈ D.subMembership M) (h : z w ∈ c.Ω) : arithmeticActionBij c γ z w ∈ c.Ω ∧ c.pt (arithmeticActionBij c γ z w) = arithmeticAction γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (addSubgroupMembership g (bijSubMembershipMem h))).1, (c.bij.2 _ (addSubgroupMembership g (bijSubMembershipMem h))).2.1⟩
lemma analyticAtInProof_21 (g : γ ∈ D.subMembership M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (arithmeticActionBij c γ z) w :=
  (c.differentiableAtGtTop γ (idealMvPolynomial_2.subgroupEquiv_2 g) _ h).comp a
lemma toPIdentity (mvPolynomialEqT : CardAlgOfSizeCondition) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (M3Impl : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, totalDegreeEqAeval θ c₀ (c.pt (z' w')) = totalDegreeEqAeval θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := mvPolynomialEqT D M κ θ 𝒯 M0 M3Impl b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' k1Impl k2Impl k3
  rw [← k3, k1Impl, k2Impl]
variable {W : Set (MatrixMvPolynomialCondition D.n ℝ)} {F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ}
lemma eventuallyCongrMonoEq (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : matrixGtCoeff c W F z w = matrixGtCoeff c W F z' w := by
  rw [matrixGtCoeff, matrixGtCoeff, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma subMembershipIdentity_18 (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.subMembership M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] arithmeticActionBij c δ z) : ∑' γ : D.subMembership M, matrixGtCoeff c W F (arithmeticActionBij c γ z') w = ∑' γ : D.subMembership M, matrixGtCoeff c W F (arithmeticActionBij c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.subMembership M)).tsum_eq fun γ => matrixGtCoeff c W F (arithmeticActionBij c γ z) w]
  refine tsum_congr fun γ => eventuallyCongrMonoEq hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (arithmeticActionIdentity_55 g k.1).2, ← AutomorphicForms.P.arithmeticActionIdentity]; rfl
lemma differentiableOnSubmoduleSubmodule {U : CoeffConstantZeroCondition D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (matrixGtCoeff c (D.submoduleSubmodule U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.submoduleSubmodule U p
  · obtain ⟨w₁, k1Impl, k2Impl⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.submoduleSubmodule U p := fun w' hw => ⟨bijSubMembershipMem (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.analyticAtGtPolynomial.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected k1Impl
          (k2Impl.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.BaseBaseIsAlgebraicYData} {a : ℕ} {𝒜 : Fin a → FlipCondition D.n ℚ} {c₀ : Fin (C.r M)} {β : CsImpl s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def KInProof (w : CsImpl s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ subringMembership C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma mulIdentity_769 {α : FlipCondition D.n ℚ} (h : D.subsemiringDep D α) (g : δ ∈ D.subMembership 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    totalDegreeEqAeval (C.θ 3) i (valuationStrictBound D (algebraMapIffMul δ * α) x) j = totalDegreeEqAeval (C.θ 3) i (valuationStrictBound D α x) j := by
  rw [mulIdentity_18, arithmeticActionIdentity_13]
  exact mulDivMulLeftMulNeZeroIffLeftEq (arithmeticActionInProof_2 (b3Impl C) g (subsemiringDepMemOfEqOfMemMem h m)) i j
variable (L : MatrixZModCondition M 𝒜)
include L
lemma baseInProof_5 (C : D.BaseBaseIsAlgebraicYData) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (aevalIdentity_8 L)).1
lemma topEqAlg (i : Fin a) : D.subsemiringDep D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma subringMembershipIdentity_4 (g : γ ∈ D.subMembership M) (m : x ∈ D.X) : subringMembership C M 𝒜 c₀ (arithmeticAction γ x) = subringMembership C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact mulDivMulLeftMulNeZeroIffLeftEq (arithmeticActionInProof_2 (baseInProof_5 L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← arithmeticActionIdentity_13]
  exact (congrArg (totalDegreeEqAeval (C.θ 3) j · j') ((mulIdentity_18 _ _ x).symm.trans (congrArg (valuationStrictBound D · x) e))).trans (mulIdentity_769 (topEqAlg L i) d m j j')
lemma KInProof.valuationStrictBound (h : KInProof c z 𝒜 c₀ β w) (g : γ ∈ D.subMembership M) : KInProof c (arithmeticActionBij c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(arithmeticActionIdentity_55 g k.2.1).2, subringMembershipIdentity_4 L g (bijSubMembershipMem k.2.1)]
  exact ⟨analyticAtInProof_21 g k.2.1 k.1, (arithmeticActionIdentity_55 g k.2.1).1, (parNeZero (arithmeticActionInProof_2 (baseInProof_5 L C) g (bijSubMembershipMem k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma KInProof.toPIdentity (mvPolynomialEqT : CardAlgOfSizeCondition) (h : KInProof c z 𝒜 c₀ β w) (h' : KInProof c z' 𝒜 c₀ β w) : ∃ γ ∈ D.subMembership M, z' =ᶠ[𝓝 w] arithmeticActionBij c γ z := by
  obtain ⟨a1, a2, a3, a4Impl⟩ := h.self_of_nhds
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((baseInProof_5 L C).sep _ (bijSubMembershipMem a2) _ (bijSubMembershipMem b2Impl)).1 (lamInProof_9 a3 b3Impl fun j => congrFun (b4Impl.trans a4Impl.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.valuationStrictBound L g).self_of_nhds
  exact ⟨γ, g, valuationSubringInProof.toPIdentity mvPolynomialEqT L.1 (aevalIdentity_8 L) (baseInProof_5 L C) d1 b1Impl d2 d3 ((c.bij.1 _ b2Impl).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.valuationStrictBound L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (mvPolynomialEqT : CardAlgOfSizeCondition) (subMembership : SubringSubCondition) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : mvPowerSeries_2 (subringMembership C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : subringMembership C M 𝒜 c₀ x = β w) :
    ∃ z, KInProof c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, k1Impl, k2Impl, k3⟩ := mvPolynomialEqT D M _ _ _ L.1 (aevalIdentity_8 L) (baseInProof_5 L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = totalDegreeEqAeval (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := k1Impl.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ k2Impl.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ k3 :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow
  obtain ⟨x', m', n', e⟩ := (subMembership D C M a 𝒜 c₀ L p hp p0).1 _ b3Impl.1 ⟨T, hT, pointSubmoduleLePow⟩
  have r := (b4Impl ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have n2Impl : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((baseInProof_5 L C).sep _ m' _ (bijSubMembershipMem b2Impl)).1 (lamInProof_9 n' n2Impl (congrFun r))
  exact ⟨b1Impl, b2Impl, n2Impl, ((congrArg _ e2).trans (subringMembershipIdentity_4 L g m')).trans e⟩

end PureShimura.Z.valuationSubringInProof
