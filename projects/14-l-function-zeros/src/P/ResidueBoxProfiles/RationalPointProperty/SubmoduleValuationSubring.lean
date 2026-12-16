module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.OrderReduction.DistIdentity
public import P.ResidueBoxFamilies.OrderReduction.SubmoduleSystemStep
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ElimInr
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.CoeUnionCoeImageTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem distIdentity_184 (g : mixedRenamingGroup) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [ArithmeticProofFramework.GaussianGeometry.arithmeticActionLeftMulMatrix, ArithmeticProofFramework.GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact (w.A.toGaussianGeometry.isometryInProof_2 g).dist_eq a b

private theorem dependsOnLoc_3 {Δ : Type} {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : EquivPermCondition g I I')
    {Z : MixedSampleSpace → Δ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) : DependsOn (moveVar g Z) (I' : Set MixedAlphabetIndex) := by
  obtain ⟨τ, hτ, -, himgImpl, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply hZImpl
  intro n hn
  rw [ExportDependsOnTheory.equivPermIdentity, ExportDependsOnTheory.equivPermIdentity]
  apply hω
  rw [← himgImpl, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem submoduleMatrix_7 {Γ : Type} {Z : MixedSampleSpace → Γ} {a : w.A.M.F} (h : ResidueGeometry.IsFixedByStabilizer Z a ∧ a.firstMoment = 0) (c : ℝ≥0) :
    ResidueGeometry.IsFixedByStabilizer Z (c • a) ∧ (c • a).firstMoment = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [L2Filtration.mulIdentity_2, h.2, mul_zero]

private theorem toExtInProof_8 {I : Finset MixedAlphabetIndex} {a : w.A.M.F} (h : RenamingDisjointCondition I a ∧ a.firstMoment = 0) (c : ℝ≥0) :
    RenamingDisjointCondition I (c • a) ∧ (c • a).firstMoment = 0 :=
  ⟨(isClosedInProof I).1.smul c a h.1, by rw [L2Filtration.mulIdentity_2, h.2, mul_zero]⟩

private theorem isRatLeSqrt {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : MixedSampleSpace → (Fin N → Γ)) (hValuationIdentity_3 : IsUniformLocal X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : MixedSampleSpace → (Fin N → Γ), IsUniformLocal X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (boxSum Finset.univ fun i => c i • u i) ((FamImpl.productSubmodules fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (iffCardSubmoduleIndep (E := fun i ω => X₀ ω i)).1 hValuationIdentity_3
  have hX₁ : IsUniformLocal fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, minimalPeriodInProof, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := minimalPeriodInProof.fin.existsElimInrSubring
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, hJImpl⟩ := ILeSqrtOfSqLeTheory.disjointGt (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have hZImpl : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have hLogLeAbcStatement : ∀ i : Fin N, DependsOn (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set MixedAlphabetIndex) :=
    fun i => dependsOnLoc_3 (hσ i) hZImpl
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => hJImpl (Fin.val_injective.ne hij)
  have hX : IsUniformLocal fun ω (i : Fin N) => moveVar (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (iffCardSubmoduleIndep (E := fun (i : Fin N) => moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.locInProof (σ i), ExportDependsOnTheory.keyInductionOn hLogLeAbcStatement hJ'⟩
  have hU' := (iffCardSubmoduleIndep (E := fun (i : Fin N) => moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, distIdentity_184]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.bGt minimalPeriodInProof (σ i), ?_⟩
  have hx : ∀ i : Fin N, RenamingDisjointCondition (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).firstMoment = 0 := fun i =>
    toExtInProof_8 ⟨moveIdentity_3 fun a => FiniteMassSubmoduleSystem.aMembership_7
      (PairwiseDisjointTheory.PairwiseNodupToListTheory.submoduleSystemStep (hσ i) hw₀ a), (IsRat.g w.bGt minimalPeriodInProof (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, RenamingDisjointCondition (J i) (c i • y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)).firstMoment = 0 := fun i =>
    toExtInProof_8 ⟨IsFixedByStabilizer.renamingZIdentity (fun g hg => y.fix _ (hU'.1 i) g hg) (hLogLeAbcStatement i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := PairwiseDisjointTheory.PairwiseNodupToListTheory.distIdentity_97 hJ' hx hx'
  change dist (boxSum Finset.univ fun i => c i • σ i • u₀)
    (boxSum Finset.univ fun i => c i • y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [RadialMetricAction.distIdentity]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (boxSum Finset.univ fun i => c i • σ i • u₀)
        (boxSum Finset.univ fun i => c i • y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem oneBound_71 (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight_2 β r by unfold artinLSeriesCutOutInWeight_2; omega)

private theorem spanEqZero_4 {ι : Type} (s : Finset ι) : boxSum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact RadialMetricAction.boxEqTop 0

private theorem valuationSubringInProof_87 {q : ℕ} [NeZero q] (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q))
    (hBoxGtQ : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q) (X : MixedSampleSpace → (Fin (artinLSeriesCutOutInWeight β r + 1) → BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : IsUniformLocal X) (g : mixedRenamingGroup) (hg : moveVar g X = fun ω => boxInProof_16 q (hBoxGtQ ω)) :
    (valuationSubringInProof_9 (β := β) y).Y hBoxGtQ = g • (FamImpl.productSubmodules fun l => y.smul (artinLSeriesCutOutInWeight_4 β r l)).Y X := by
  rw [(FamImpl.productSubmodules fun l => y.smul (artinLSeriesCutOutInWeight_4 β r l)).eqv g X hX, hg]
  rfl

theorem rationalPointValuationSubring {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) {q : ℕ} [NeZero q]
    {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * D + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : RationalPointInProof y R D o) :
    RationalPointInProof (valuationSubringInProof_9 (β := β) y) (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (R + δ))
      ((∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + δ) := by
  intro hBoxGtQ hInrMvPolynomial
  have hX' : IsUniformLocal fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) :=
    comapGt (FamilyOperations.uniqueApplySymmApply _) hBoxGtQ hInrMvPolynomial
  obtain ⟨X, hX, u, hu, hd⟩ := isRatLeSqrt h (Nat.succ_pos _) _ hX' (fun l => artinLSeriesCutOutInWeight_4 β r l) oneBound_71
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hS0 : (0 : ℝ) < S := by linarith
  have hMulNonnegIdentity : (0 : ℝ) < S₁ := by linarith
  have hValueNonneg : 0 ≤ δ := le_trans (by positivity) hr.hLe_9
  have differentiableOnEqExp : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hR0Impl : 0 ≤ R := (hu 0).range.sizeLePow (subEqOne w.A)
  set n : ℝ := (artinLSeriesCutOutInWeight β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)]
  have hCardEqCardLeUniv_3 : ((Finset.univ : Finset (Fin (artinLSeriesCutOutInWeight β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast oneBound_71 l
  have hc0 : ∀ l, (0 : ℝ) ≤ artinLSeriesCutOutInWeight_4 β r l := fun l => (artinLSeriesCutOutInWeight_4 β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have hDS : D ≤ S := by
    have h6Impl : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (artinLSeriesCutOutInWeight β r + 1))).card : ℝ) ≤ S := by
    rw [hCardEqCardLeUniv_3]; nlinarith
  have hSBound_5 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hMulNonnegIdentity hSBound_8) hr.hLe_9
  have hValueNonneg_27 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hr.hOneBound Finset.univ hcard
    (u := fun l => artinLSeriesCutOutInWeight_4 β r l • u l) (R := fun l => (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R)
    (B := fun l => (artinLSeriesCutOutInWeight_4 β r l : ℝ) * D) (fun l _ => IsRat.smul w.bGt (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left hR0Impl (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) hDS
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) hValueNonneg_27
  have hMinEqCard : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left hR0Impl (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, hCardEqCardLeUniv_3]
  have hSumIdentity_90 : 0 ≤ ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) hR0Impl
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have hFinrankIdentity : 2 * 10 ^ 5 * (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.bGt hvImpl g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [hCardEqCardLeUniv_3, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left hFinrankIdentity (mul_nonneg (by linarith : (0 : ℝ) ≤ n) differentiableOnEqExp)
    nlinarith
  · rw [valuationSubringInProof_87 y hBoxGtQ X hX g hg, distIdentity_184]
    have hN : Real.sqrt ((artinLSeriesCutOutInWeight β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (boxSum Finset.univ fun l => artinLSeriesCutOutInWeight_4 β r l • u l) +
          dist (boxSum Finset.univ fun l => artinLSeriesCutOutInWeight_4 β r l • u l)
            ((FamImpl.productSubmodules fun l => y.smul (artinLSeriesCutOutInWeight_4 β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add hRangeNotMem hd
      _ = Real.sqrt n * o + δ := by ring

theorem submoduleValuationSubring_3 {q : ℕ} [NeZero q] (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) :
    submoduleInProof_46 (valuationSubringInProof_9 (β := β) y) ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * submoduleInProof_46 y := by
  have hy0 : 0 ≤ submoduleInProof_46 y := by
    unfold submoduleInProof_46
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : MixedSampleSpace → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q), IsUniformLocal X
  · obtain ⟨hBoxGtQ, hInrMvPolynomial⟩ := hex
    have hX' : IsUniformLocal fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) :=
      comapGt (FamilyOperations.uniqueApplySymmApply _) hBoxGtQ hInrMvPolynomial
    have hU := (iffCardSubmoduleIndep (E := fun l ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l)).1 hX'
    have hx : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
        ResidueGeometry.IsFixedByStabilizer (fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l)
          (artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) ∧
        (artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l).firstMoment = 0 :=
      fun l => submoduleMatrix_7 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
        ResidueGeometry.IsFixedByStabilizer (fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).firstMoment = 0 := fun l => ⟨fun g _ => valueEqZero_4 g, L2Filtration.valueEqZero_6⟩
    have hb := (distIdentity_26 w.A hU.2 hx hx0).1
    rw [spanEqZero_4] at hb
    rw [submoduleIdentity_5 _ hBoxGtQ hInrMvPolynomial]
    change radius (boxSum Finset.univ fun l => artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) ≤ _
    have htermImpl : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
        dist (artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) 0 ^ 2 ≤ submoduleInProof_46 y ^ 2 := by
      intro l
      have e1 : dist (artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) 0 =
          (artinLSeriesCutOutInWeight_4 β r l : ℝ) * submoduleInProof_46 y := by
        rw [submoduleIdentity_5 y _ (hU.1 l), ← RadialMetricAction.valuationIdentity_3]
        rfl
      rw [e1]
      have h1 : (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by exact_mod_cast oneBound_71 l
      have h2 : (artinLSeriesCutOutInWeight_4 β r l : ℝ) * submoduleInProof_46 y ≤ submoduleInProof_46 y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (artinLSeriesCutOutInWeight_4 β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1),
        dist (artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) 0 ^ 2 ≤
        ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * submoduleInProof_46 y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), submoduleInProof_46 y ^ 2 := Finset.sum_le_sum fun l _ => htermImpl l
        _ = ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * submoduleInProof_46 y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hn0Impl : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by positivity
    calc radius (boxSum Finset.univ fun l => artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω => boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l)
        ≤ |dist (boxSum Finset.univ fun l => artinLSeriesCutOutInWeight_4 β r l • y.Y fun ω =>
            boxInProof_16 (Φ := Φ) (β := β) (r := r) q (hBoxGtQ ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * submoduleInProof_46 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * submoduleInProof_46 y := by rw [Real.sqrt_mul hn0Impl, Real.sqrt_sq hy0]
  · have h0 : submoduleInProof_46 (valuationSubringInProof_9 (β := β) y) = 0 := by
      unfold submoduleInProof_46
      simp [hex]
    rw [h0]
    positivity

end ArtinLSeries.CutOutInWeightImpl.CoeUnionCoeImageTheory
