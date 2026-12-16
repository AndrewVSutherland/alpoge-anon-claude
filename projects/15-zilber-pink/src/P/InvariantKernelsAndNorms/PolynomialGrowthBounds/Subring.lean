import P.InvariantKernelsAndNorms.FixedLocusForms.MatrixCarrier
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open scoped BoundedContinuousFunction
theorem subringInProof_300 : AutomorphicForms.BasisAevalIdentityCondition → InvariantKernel.MatrixSubringCondition_2 → MvPolynomialTopCondition_163 → MvPolynomialTopCondition_69 → NormedAddCommGroupNormedSpace → MvPolynomialTopCondition_97 := by
  intro hclosedInProof_3 germInProof_18 boundedContinuousFunctionInProof_4 finrankLog_3 boundedContinuousFunctionInProof_5 η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨isAdicCompleteIdeal_2, powMembership, -, hA⟩ := boundedContinuousFunctionInProof_4 η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨algebraMapInProof, mvPolynomialInProof_1027, -, hL⟩ := finrankLog_3 D₀ y₀ t₀ hCutEqMin n
  obtain ⟨countableMvPolynomial, hM⟩ := germInProof_18 D₀ hCutEqMin.existsMvPolynomialIdeal.1 n
  obtain ⟨c, hCNotMemAdjoin, hAlgebraMapLeT, hc⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 <| show ∃ c : ℕ, isAdicCompleteIdeal_2 ≤ c ∧ algebraMapInProof ≤ c ∧ 3 * (isAdicCompleteIdeal_2 + (algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) +
      2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) * ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2 + 1).factorial) + 1 ≤ c from
    ⟨3 * (isAdicCompleteIdeal_2 + (algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) + 2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) *
      ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2 + 1).factorial) + 1 + isAdicCompleteIdeal_2 + algebraMapInProof, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ N z f hk hk₀ hB spanInProof_20 hf
  have hΓ : Γ ≤ D.subMembership 3 := hstabInProof.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := hclosedInProof_3 D
  have transvectionInProof_6 : ∀ y ∈ D.X, 0 < cardEqT D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have hs2Impl : 2 ≤ X + Y + 2 := by omega
  have h2InProof_4 : c < 2 ^ c := Nat.lt_two_pow_self
  have hXc : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left hs2Impl c
  have hBoundedContinuousFunction_2 : isAdicCompleteIdeal_2 ≤ k₀ := by omega
  have hKStrictBound : (X + 2) ^ algebraMapInProof ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) algebraMapInProof) (Nat.pow_le_pow_right (by omega) hAlgebraMapLeT)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, hBoundedContinuousFunction_5, hBoundedContinuousFunction_3, hBoundedContinuousFunction_4⟩ := hL D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx B k₀ hKStrictBound
  have hUnfoldIdentity_20 : mvPowerSeries_2 D Γ 1 k₀ u₀ := unfoldInProof_16 hBoundedContinuousFunction_5.1 hΓ
  have hde : existsFderivContDiff D ≤ n := by
    unfold existsFderivContDiff complexDimension
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ countableMvPolynomial * Y * (k₀ + k + 1) ^ existsFderivContDiff D := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hd₀
  have hPowEqBy_275 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (countableMvPolynomial + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ countableMvPolynomial ≤ (X + Y + k + k₀ + 2) ^ countableMvPolynomial := Nat.pow_le_pow_left (by omega) countableMvPolynomial
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ existsFderivContDiff D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ countableMvPolynomial * Y * (k₀ + k + 1) ^ existsFderivContDiff D ≤ (X + Y + k + k₀ + 2) ^ countableMvPolynomial * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (countableMvPolynomial + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ algebraMapInProof := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hP
  have hBoundedContinuousFunction : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have hLogEqBy : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hκ
  have hOneStrictBound_3 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have hCardBound_13 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ algebraMapInProof + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 hLogEqBy)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ isAdicCompleteIdeal_2 ≤ B := by
    have := powLeB_2 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y isAdicCompleteIdeal_2 algebraMapInProof (countableMvPolynomial + n + 1) c (by omega) (by omega) (by omega)
      hPowEqBy_275 (by omega) hc hB hCardBound_13
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F boundedContinuousFunctionInProof_3 hn hBC hstabInProof h1 h2
  have ncardInProof_5 : ∀ a, NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ c) k (boundedContinuousFunctionInProof f a) := fun a => sumGt_44 (fun j => (hf j).1) a
  have hAevalIffIdentity_4 : ∀ a, NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ isAdicCompleteIdeal_2) k (boundedContinuousFunctionInProof f a) :=
    fun a => unfoldInProof_20 (ncardInProof_5 a) (Nat.pow_le_pow_right hB1 hCNotMemAdjoin)
  have hLe : ∀ j i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold ForAllDataFamCondition ForAllDataInProof at this; exact this
  have hSumIdentity_35 : ∀ a i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => sumBound_88 a (fun j => f j i l) y (fun j => hLe j i l hl y hy)
  have hByIdentity_291 : ∀ a i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → mvPowerSeries_2 D Γ l k (boundedContinuousFunctionInProof f a i l) := by
    intro a i l y hl hy
    have h := ncardInProof_5 a
    unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at h
    unfold mvPowerSeries_2
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [mulEqL hcomm] at e
  have hlowImpl : ∀ a i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → ∀ M : ℝ,
      (∀ y' ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * boundedContinuousFunctionInProof f a i l) y' ≤ M) →
        idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have hNeInProof : (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact hSumIdentity_35 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (hBoundedContinuousFunction_4 Γ Y k (boundedContinuousFunctionInProof f a i l) _ i l hstabInProof hl (hByIdentity_291 a i l y hl hy)).2 hk
      (isLUB_csSup hNeInProof hbdd)
    calc idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ sSup (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : MatrixCarrier_3 D t B), ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [normIdentity_57]
    show idealEqLog D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [addEqMul_31]
    have a1 := hBoundedContinuousFunction_3 _ (yMembership_18 p.2.2)
    have a2 := hLe j _ _ p.2.1 _ p.2.2
    have a3 := valueNonneg_287 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have a4Impl := valueNonneg_287 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (MatrixCarrier_3 D t B →ᵇ ℂ),
      g = fun j => matrixCarrier_4 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have hLogEqBy_10 : ∀ (a : Fin (N + 1) → ℂ) (p : MatrixCarrier_3 D t B),
      (∑ j, a j • g j) p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, matrixCarrierIdentity_4, boundedContinuousFunctionInProof_2, boundedContinuousFunctionInProof, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (MatrixCarrier_3 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', unfoldHy_3 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold boundedContinuousFunctionInProof_2; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, unfoldUnfoldMapMap_2, fun p => by simp [boundedContinuousFunctionInProof_2]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, unfoldHy_4 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold boundedContinuousFunctionInProof_2; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hmemV : ∀ φ, φ ∈ V ↔ ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have hRankEqBy : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : MatrixCarrier_3 D t B →ᵇ ℂ) p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p := fun φ => (hmemV _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : MatrixCarrier_3 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(cardEqT D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold boundedContinuousFunctionInProof_2; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (yMembership_18 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => spanInProof_20.2 _ (hW φ).1
    choose b hb using hb
    have hLinearIndependentEqBy_4 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := hLinearIndependentEqBy_4.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (MatrixCarrier_3 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have orderTopInProof_2 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have monicInProof_33 : ∀ i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hlowImpl a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (matrixCarrier_2 i l y' hl hy')
      rw [hLogEqBy_10, normIdentity_57] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have hHaIdentity : ∀ i l, boundedContinuousFunctionInProof f a i l = (m : ℂ) • boundedContinuousFunctionInProof f a' i l := by
      intro i l; funext y
      have hmneImpl : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [boundedContinuousFunctionInProof, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hmC : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hPowIdentity_64 : ForAllDataFamCondition D t B k (boundedContinuousFunctionInProof f a') 1 := by
      unfold ForAllDataFamCondition ForAllDataInProof; intro i l hl y hy
      have h1 := monicInProof_33 i l y hl hy
      rw [hHaIdentity, normIdentity_43, hmC] at h1
      nlinarith [valueNonneg_287 D k (boundedContinuousFunctionInProof f a' i l) y]
    obtain ⟨v', hv', hHv⟩ := hA D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ κ (boundedContinuousFunctionInProof f a') u₀ hBoundedContinuousFunction_2 hBA (hAevalIffIdentity_4 a')
      hPowIdentity_64 hUnfoldIdentity_20 hBoundedContinuousFunction_3
    unfold ForAllDataFamCondition ForAllDataInProof at hHv
    have hExpIdentity_8 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p -
        boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (hHaIdentity p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p - boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a' i l - v') p := by
        unfold boundedContinuousFunctionInProof_2
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(cardEqT D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, hmC, normIdentity_57]
      exact mul_le_mul_of_nonneg_left (hHv _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [hLogEqBy_10] at h2
      have h3 := norm_sub_norm_le (boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p)
        (boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (hmemV _).mpr ⟨(m : ℂ) • v', unfoldHy_4 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, matrixCarrierIdentity_4, hLogEqBy_10]
      exact hdiff p
    have hNdImpl : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have hd2Impl : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have hExpEqBy_13 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log hd2Impl, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul hNdImpl hnorm (norm_nonneg _) hd2Impl.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hExpEqBy_13 hd2Impl.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ hd2Impl.ne', one_mul]
  have unitInProof_4 := boundedContinuousFunctionInProof_5 (MatrixCarrier_3 D t B →ᵇ ℂ) U V (min N d₀) hRankEqBy orderTopInProof_2
  have hDepPos_3 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have linearIndependentInProof_54 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := linearIndependentInProof_54.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans unitInProof_4
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold ForAllDataInProof
  intro i l hl y hy
  have hzeroImpl : ∀ y' ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * boundedContinuousFunctionInProof f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (matrixCarrier_2 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [hLogEqBy_10] at h1
    have h2 := normIdentity_57 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) (matrixCarrier_2 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hlowImpl a i l y hl hy 0 hzeroImpl
  rw [mul_zero] at h1
  have h2 : idealEqLog D k (boundedContinuousFunctionInProof f a i l) y = 0 := le_antisymm h1 (valueNonneg_287 _ _ _ _)
  unfold idealEqLog at h2
  have hsq : 0 < √(cardEqT D y ^ k) := Real.sqrt_pos.mpr (pow_pos (transvectionInProof_6 y (yMembership_18 hy)) k)
  have h3 : ‖boundedContinuousFunctionInProof f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [boundedContinuousFunctionInProof, Finset.sum_apply] using h3
end PureShimura.FixedLocusForms
