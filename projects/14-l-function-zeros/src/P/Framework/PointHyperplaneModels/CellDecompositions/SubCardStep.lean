module

public import P.Framework.PointHyperplaneModels.CellDecompositions.PowPosOut
public import P.Framework.PointHyperplaneModels.CellDecompositions.SignType

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : L2Filtration.IsOpposite α α') {ϱ : ℕ}

def subCardStep (ϱ f : ℕ) (x : submonoidEnd_2 (Frobenius.ofPerfectRing K p) M) (i : ℕ) : ℝ :=
  subCard (fun n => (supportMonomial_3 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) (supportMonomial_3 p h (f + i) 0 ϱ) x)

theorem submonoidEndBound_17 {I : Type} [Fintype I] {e c : BinaryForms.TopIntSmulSubData M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : EtaleCoordinates e α α' ϱ Γ I) (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : SupportMonomialComapBoundStepStep e c fun m => supportMonomial_3 p h (f + i) (τ m) ϱ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree)
    (hXe : ∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) →
      ∀ q, (X.b q).subInProof_3 u ≤ X.b q)
    (g₀ : normLePow (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, normLePow (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : normLePow (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.finitePlaceEqFinrank Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.finitePlaceEqFinrank Γ₁ δ₁)) ≤ β) :
    RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub (f + i') (0 : K) (supportMonomial_3 p h (f + i') 0 ϱ) (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
      ((supportMonomial_3 p h (f + i') 0 ϱ).subInProof_27 Unit
        (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) i' -
          subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => signType (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => signType (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => signType (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.powBoundInProof_187 (p := p) f
  have hY : C.finrankIdentityLowRange C.m (C.subInProof_91 x (ϱ * p ^ f) (X.supportMemIdeal (toZeroMatrix (0 : K)) _)) :=
    SubalgebraEndIdemSupportIdentityData_3.hsSumIff fun n => submoduleSystemSub_11 X (by rw [SubalgebraEndIdemSupportIdentityData_3.mulEqInter_2, Set.inter_self])
      (fun q => iffSubEnd.2 (hXe _ (C.comapBound n) q)) _ _
  have r' := C.inlConditionGtSignType h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.existsSupportMonomialInlCondition fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p (w := w₀) hx f i₀ hX (fun k => signTypeNonneg (hp i₀) le_rfl _)
    (C.inlConditionGtSignType h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p (w := w') hx f i' hX (fun k => signTypeNonneg (hp i') le_rfl _) r'
  have e₂ := SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p (w := w) hx f i hX (fun k => signTypeNonneg (hp i) (hτ _).1 _) hc₂
  have hcrImpl := C.inlConditionGt (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.inlConditionGtPow h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have isOpenMemTarget := C.stepLeMul hc₂ hcrImpl (fun k hk =>
      (C.addEqSignType hN (hp i) (hτ _) ((powInclusion p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (powPosOut_4 K p i)) (γ := toZeroMatrix (0 : K))
    (by simp [matrixEqOne_2])
  simp only [← submonoidEndEqPull p f i hX, e₂] at isOpenMemTarget
  have hSupportMonomialIdentity_16 : ∀ n : ℤ, (supportMonomial_3 p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.inlConditionGtPow h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((powInclusion p f i').trans g')).stepIdentity_8 (-n)
  have core := C.subCardBound_2 (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.signTypeIdentity_4 hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.signTypeIdentity_4 hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [subCardStep, hSupportMonomialIdentity_16]
  rw [r'.subInProof_27, e', e₀]
  refine (RealValuedLattice.relBound_4 _ _ _).trans
    ((add_le_add core ((C.subBoundSubLe _ _ _).trans isOpenMemTarget)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem submonoidEndBound_2 (ϱ f : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) →
        ∀ q, (X.b q).subInProof_3 u ≤ X.b q) →
      L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' → SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub j' (0 : K) (supportMonomial_3 p h j' 0 ϱ) (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
          ((supportMonomial_3 p h j' 0 ϱ).subInProof_27 Unit (submonoidEnd_2.submonoidEndSub j (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤
            η := by
  have h8Impl : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX)) fun i => by
      unfold subCardStep subCard; exact Finset.sum_nonneg fun n _ => CompleteRankLattice.padicValRatNonneg _)
    (sub_lt_self _ h8Impl)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ h8Impl)
    (isBoundedUnder_of (u := subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
      ⟨_, fun i => maxLeLog _ _ _⟩)
  obtain ⟨β, hβ, effectiveForm_25⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have hStepSubDistinct := icc_7 (powStrictBound_2 p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := asIdealIdentity α α' ϱ hStepSubDistinct hβ
  obtain ⟨i₁, hi₁⟩ := powGe_3 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, hIntegrableOnGtRel_2, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → normLePow ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, normLePow ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => icc_7 (powStrictBound_2 p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := asIdealIdentity α α' ϱ hIntegrableOnGtRel_2 hβ
  obtain ⟨i₂, hi₂⟩ := powGe_3 p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := exists_etaleChart p h ϱ e h₁ h₂ (Γ := normLePow ((p : ℝ) ^ (f + i')) 0 ∪
    normLePow ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((icc_7 (powStrictBound_2 p _) 0 _ _).union hStepSubDistinct).union hIntegrableOnGtRel_2)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (submonoidEndBound_17 h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.natAbsLeSubgroup k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
