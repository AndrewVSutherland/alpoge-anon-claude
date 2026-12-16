module

public import P.AbcPolynomialMethod.RankDimensionComparison.FinrankBound

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteRankLattice L] {C : MeasurableSpaceMeasureFinCellData Ω L} {g : L ≃o L}
variable (C g) in
def ArithmeticAbelianHeightsCondition_2 (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem ArithmeticAbelianHeightsCondition_2.aevalIdentity_24 {E F : Set Ω} (hE : ArithmeticAbelianHeightsCondition_2 C g E) (hF : ArithmeticAbelianHeightsCondition_2 C g F) :
    ArithmeticAbelianHeightsCondition_2 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.hCellIdentity _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem ArithmeticAbelianHeightsCondition_2.mvPolynomialNeAeval_2 {E F : Set Ω} (hE : ArithmeticAbelianHeightsCondition_2 C g E) (hF : ArithmeticAbelianHeightsCondition_2 C g F) :
    ArithmeticAbelianHeightsCondition_2 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.hCellIdentity_2 _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem ArithmeticAbelianHeightsCondition_2.memIInter {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ArithmeticAbelianHeightsCondition_2 C g (E β)) :
    ArithmeticAbelianHeightsCondition_2 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.hCellEqTop]⟩ (fun _ ha _ hb => ha.aevalIdentity_24 hb)
    fun β _ => h β
theorem ArithmeticAbelianHeightsCondition_2.indicatorInProof_2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ArithmeticAbelianHeightsCondition_2 C g (E β)) :
    ArithmeticAbelianHeightsCondition_2 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.cellEqBot]⟩ (fun _ ha _ hb => ha.mvPolynomialNeAeval_2 hb)
    fun β _ => h β
end Fixed

section mEInProof
variable {B : Type} [Fintype B] [DecidableEq B]
theorem singleEqMorGt (β : B) (ω : subringInProof B) :
    natDegreeNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [morGt]
theorem singleIdentity_52 (β : B) (ω : subringInProof B) : natDegreeNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sumIdentity_406 (t : B → ℝ≥0) (ω : subringInProof B) : natDegreeNeEval 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [natDegreeNeEval]
omit [DecidableEq B] in
theorem sumIdentity_175 (s : B → ℝ≥0) (ω : subringInProof B) : natDegreeNeEval s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [natDegreeNeEval]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ)
  (P : IdealIndRenameBindData)

theorem zModIdentity_3 (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.idealMvPowerSeries P) = X.idealMvPowerSeries P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ natDegreeNeEval s t ω} := fun s t c hst =>
    ⟨measurableSetBound_2 s t c, by rw [← X.oneIdentity_7, hY, X.fix z s t c hst]⟩
  have hvImpl : ∀ c β, ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ morGt ω β} := fun c β => by
    simpa only [singleEqMorGt] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, ArithmeticAbelianHeightsCondition_2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [singleIdentity_52] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : ArithmeticAbelianHeightsCondition_2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sumIdentity_406] using hfix 0 1 P.N zero_le
  have primeCondition_23 : ArithmeticAbelianHeightsCondition_2 X.C g P.subringInProof_28 := by
    convert ArithmeticAbelianHeightsCondition_2.memIInter fun β => (hvImpl P.A β).aevalIdentity_24 (hx β) using 1
    ext ω
    simp [IdealIndRenameBindData.subringInProof_28]
  have hAintInProof : ArithmeticAbelianHeightsCondition_2 X.C g P.subringInProof_50 := by
    convert primeCondition_23.aevalIdentity_24 ((ArithmeticAbelianHeightsCondition_2.indicatorInProof_2 fun β => hvImpl (P.A + P.Δ) β).mvPolynomialNeAeval_2 hn) using 1
    ext ω
    simp [IdealIndRenameBindData.subringInProof_50]
  exact ⟨g, hlg, hY, primeCondition_23.2, hAintInProof.2⟩

theorem cellEqFIff {E : Set (subringInProof B)} (hE : MeasurableSet E) : rank (X.C.cell E) = (existsCastSubmatrix j κ).real E := by
  rw [← subCardEq, X.C.hCellEqReal E hE, X.law]

theorem realIdentity_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.idealMvPowerSeries P) =
      (existsCastSubmatrix j κ).real (P.subringInProof_28 ∩ {ω | c ≤ natDegreeNeEval s t ω} ∪ P.subringInProof_50) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := zModIdentity_3 X P z
  have primeCondition_23 := P.measurableSetSubring (B := B)
  have hL := measurableSetBound_2 s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.oneIdentity_7, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries,
    ← X.C.hCellIdentity _ _ primeCondition_23 hL,
    ← X.C.hCellIdentity_2 _ _ (primeCondition_23.inter hL) P.measurableSetSubring_3,
    cellEqFIff X ((primeCondition_23.inter hL).union P.measurableSetSubring_3)]

omit [DecidableEq B] in
theorem subringStrictBound_2 {ω : subringInProof B} (h : ω ∈ P.subringInProof_28) (h' : ω ∉ P.subringInProof_50) :
    ω ∈ P.subringInProof_49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [IdealIndRenameBindData.subringInProof_50, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem aevalIdentityLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (aevalIdentity_3 T) 0 (T.card * P.A - θ) ⊔ X.idealMvPowerSeries P) - rank (X.idealMvPowerSeries P) ≤
      (existsCastSubmatrix j κ).real (P.subringInProof_55 (CoeffEvalCondition (fun β => aevalIdentity_3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realIdentity_7, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, cellEqFIff X P.measurableSetSubring_3, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨prodMulDistribHprod, hx, hN⟩ := subringStrictBound_2 P hM hO
  refine ⟨prodMulDistribHprod, hx, hN, ?_⟩
  have hz := sumIdentity_175 (aevalIdentity_3 T) ω
  show ∑ β, (aevalIdentity_3 T β : ℝ) * (ω β).2 ≤ _
  rw [aevalIdentityEqSum] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (prodMulDistribHprod β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) :
    rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.idealMvPowerSeries P) - rank (X.idealMvPowerSeries P) ≤
      X.analyticAtInProof P - (existsCastSubmatrix j κ).real (P.subringInProof_55 (CoeffEvalCondition (fun β => t β) (γ - 1) P.N)) := by
  have primeCondition_23 := P.measurableSetSubring (B := B)
  have hAintInProof := P.measurableSetSubring_3 (B := B)
  rw [realIdentity_7, MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, ← X.C.hCellIdentity _ _ primeCondition_23 hAintInProof,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.subringInProof_50 ⊆ _), subCardEq, subCardEq, cellEqFIff X hAintInProof,
    cellEqFIff X primeCondition_23]
  set R := P.subringInProof_28 ∩ {ω | γ ≤ natDegreeNeEval 0 t ω} ∪ P.subringInProof_50
  set K := P.subringInProof_55 (CoeffEvalCondition (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨prodMulDistribHprod, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [sumIdentity_406 t ω, hγ.out]
    · linarith [(prodMulDistribHprod β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.subringInProof_28 := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurableSetSubring_6 (measurableSetInProof_3 (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := existsCastSubmatrix j κ) hdisj hK
  have h2 := measureReal_mono (μ := existsCastSubmatrix j κ) hsub
  linarith
end mEInProof

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
