import P.ArithmeticMiyaokaYau.ResidueFieldModels.FrameFinitePlaceCondition
import P.ArithmeticMiyaokaYau.ResidueFieldModels.GamSubmodule2Lam
import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem closedInProof_22 : IsDiscreteValuationRingLinear → ClosedImpl → SubmoduleSpanCondition_13 → ValuationSubringAbsoluteValue → FinitePlaceValuationSubringCondition_2 := by
  intro hTB hHquot_2 hAlgebraMapMemO nonunitsInProof_2 F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s hONeTop hd hg hO toSInProof hA
  obtain ⟨ν, m, MatrixAevalIffCondition, hν, hm, hs, hBaseMembership, hvan, hcoImpl⟩ := hTB F K₀ logHeightInProof_9 O d hONeTop hd n B θ ch s _ hA
    fun w hw => (hAlgebraMapMemO F K₀ logHeightInProof_9 K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue AlgebraicClosureCarrier ℝ), PluricanonicalDegree.HermiteCondition v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → DisjointSubgroupEquivCondition v X n₀ n₁ (fun w j => algebraMap K₀ K (MatrixAevalIffCondition w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v hvImpl _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have oneMemPow : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (hvImpl.finitePlaceLeOne _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (hvImpl.valuationIffComap _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (oneMemPow b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have smImpl : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, y1Impl, y2⟩ := (hcoImpl n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, y1Impl, map_sum, smImpl]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), oneMemPow _]
    · obtain ⟨y, y1Impl, y2⟩ := (hcoImpl n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, y1Impl, map_sum, smImpl]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), oneMemPow _]
  choose inrInl isPreconnectedInProof_12 using fun i => hHquot_2 F K₀ logHeightInProof_9 O d hONeTop hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (MatrixAevalIffCondition w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion inrInl).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (toSInProof _).2 ⟨_, rfl⟩⟩
    rw [(hAlgebraMapMemO F K₀ logHeightInProof_9 K X d hadj hx hD w).1]
    have hsetImpl : {φ | CoeffEvalCondition d w φ} = (Submodule.span F (Set.range (MatrixAevalIffCondition w)) : Set K₀) := by
      ext φ; exact (hBaseMembership w hw).2.1 φ
    rw [hsetImpl, gamSubmodule_2.submoduleIdentity_97]; rfl
  intro v hvImpl
  have elimInrSubfield : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hvImpl a).trans (hO a).symm
  refine ⟨fun w hw a U ha1Impl ha2Impl => nonunitsInProof_2 F K₀ logHeightInProof_9 K X d hadj hx hD O n B θ hONeTop hA.1 w _ (MatrixAevalIffCondition w)
    (hBaseMembership w hw) v elimInrSubfield a U ha1Impl ha2Impl, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with hWdef
  have hmemW : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have hFV : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K, hV]; exact elimInrSubfield a
  have hWO : HermiteCondition O W := by
    intro a; rw [hmemW, ← IsScalarTower.algebraMap_apply]; exact hFV a
  set i := ch W with hi
  have hBMemW : (B i : Set K₀) ⊆ W := hA.2.1 W hWO
  have P := hA.1 i
  obtain ⟨c, hcWImpl, u, hθ⟩ := P.log W hBMemW
  have hAlgebraMapMemV : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have hNNRealDistinct : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have hGNotMemIdeal : ∀ w, 2 ≤ w → ∀ j, MatrixAevalIffCondition w j / θ i ^ w ∈ B i := fun w hw j =>
    gamSubmodule_2.powMembership_14 O d B θ (hBaseMembership w hw) j i
  have hmapImpl : ∀ w j, algebraMap K₀ K (MatrixAevalIffCondition w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (MatrixAevalIffCondition w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), hNNRealDistinct,
    ⟨algebraMap K₀ K c, (hmemW c).1 hcWImpl, algebraMap K₀ K u, by rw [pow_one]; exact hAlgebraMapMemV⟩, ?_, ?_⟩
  · intro w hw j
    rw [hmapImpl]; exact (hmemW _).1 (hBMemW (hGNotMemIdeal w hw j))
  intro hT
  have hWT : W ∉ inrInl i := by
    intro coeffReverse
    apply hT
    have hsetImpl : {φ ∈ V | C.RationalPointInProof F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, toSInProof]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (hmemW f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(hmemW f).1 hf, f, rfl⟩
    rw [hsetImpl]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, coeffReverse⟩, rfl⟩
  have hclImpl := isPreconnectedInProof_12 i W hWT hWO hBMemW
  have valuationAlgebraMap_5 : ∀ b ∈ B i, ∃ a : AlgebraicClosureCarrier, algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, hpmImpl, hpb⟩ := hclImpl b hb
    refine gamSubmodule_2.algebraMapMemNonunits O V (fun a => (hFV a).2 a.2) _ ((hmemW b).1 (hBMemW hb)) p hpmImpl ?_
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := valuationAlgebraMap_5 _ (hGNotMemIdeal w hw j)
    exact ⟨a, by rw [hmapImpl]; exact ha⟩
  have hAevalEqZero_5 : algebraMap K₀ K (MatrixAevalIffCondition 2 j) =
      algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← hmapImpl, div_mul_cancel₀ _ (pow_ne_zero _ hNNRealDistinct)]
  have hq : algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) ∈ V := (hmemW _).1 (hBMemW (hGNotMemIdeal 2 le_rfl j))
  by_cases hsingImpl : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have hvan : MatrixAevalIffCondition 2 j / θ i ^ 2 ∈ W.nonunits := hvan j hj W hWO hsingImpl
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hvan
    have h2 := gamSubmodule_2.mulMemNonunits_3 V (V.pow_mem ((hmemW c).1 hcWImpl) 2) hvan
    refine ⟨algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [hAevalEqZero_5, hAlgebraMapMemV]; ring
  ·
    push Not at hsingImpl
    obtain ⟨b, hb, hbnImpl⟩ := hsingImpl
    obtain ⟨a, ha⟩ := valuationAlgebraMap_5 b hb
    set u' := algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K a with hu'
    have hValuationEqOne : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hbnImpl
    obtain ⟨hs0, hLeSupRightIdentity⟩ := gamSubmodule_2.oMembership_10 V hbnImpl
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, hValuationEqOne]
    have hCastNeZeroDistinct_3 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply hCastNeZeroDistinct_3; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact gamSubmodule_2.mulMemNonunits_3 V hLeSupRightIdentity ha
    have hIcoMembership : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := gamSubmodule_2.mulMemNonunits_3 V hq hc'
    have h2 := gamSubmodule_2.mulMemNonunits_3 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [hAevalEqZero_5, hIcoMembership]; ring

end Arithmetic.Parshin.Scheme
