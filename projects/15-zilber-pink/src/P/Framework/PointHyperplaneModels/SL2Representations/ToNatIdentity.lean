module
public import P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
import P.Framework.PointHyperplaneModels.SL2Representations.IsCoprimeIdentity

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
open RadialMetricAction BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem leTopSubmoduleSystem (u : M.toSubmoduleSystem.subalgebraEndˣ) {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) : IsIntegerStepWithin (subalgebraEndStep u x) R := by
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [stepIdentity_6, stepIdentity_6, hint a]
  · rw [stepIdentity_6, htop]
    exact FiniteMassSubmoduleSystem.aEqB_4 le_top (appIdentitySubalgebraEnd u _).ge
  · rw [stepIdentity_6, hbot, SubmoduleSystem.Sub.subEqBot_5]

theorem mulGe_2 {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) (n : ℕ) (l : OnePoint K) :
    IsIntegerStepWithin (((2 * n : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter l) (2 * n * m) := by
  rw [SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, ← subalgebraEndMatrixEq]
  exact leTopSubmoduleSystem _ (hS.mulGeValuation n)

theorem valuationIdentity_52 (S : SpecialLinearGroupSubalgebraEndOne M) (l : OnePoint K) : radius (S.isWeightedHomogeneousIffFilter l) = radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 := by
  have h := matrixIdentity_219 (S.ρ (specialLinearGroup_4 l)) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2
  rw [matrixEqPow, matrixEqPow] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem backOnePointEq [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = onePointEmbedding p v) (z : OnePoint K → OneCoordFiltration M)
    (D : Data M C.card) (hg : ∀ v, D.g v = toZeroMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (onePointEmbedding p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) = D.saturatedFiltration.fiber (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • onePointEmbedding (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := imageIdentity (p := p) (N := (C.map (onePointEmbedding p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, singleLeSumZeroLeEq (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, hvImpl, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, hvImpl⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [Data.natDegreeNeEval, hg, toZeroMatrix, homogeneousCoords]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem equivFinIdentity (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → OneCoordFiltration M) (hz : ∀ v ∈ C, ∃ R, IsIntegerStepWithin (z (onePointEmbedding p v)) R) : ∃ D : Data M C.card,
      (∀ v, D.g v = toZeroMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (onePointEmbedding p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => toZeroMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (onePointEmbedding p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [toZeroMatrix, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [toZeroMatrix] using h.symm

theorem toNatIdentity {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (powMemO : IsMaxOrderIndexSet (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → OneCoordFiltration M} (int : ∀ v ∈ C, ∃ R, IsIntegerStepWithin (z (onePointEmbedding p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((z (onePointEmbedding p v)).step a))
    (hz : ∀ v ∈ C, z' (onePointEmbedding p v) = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p v) ⊞₂ z (onePointEmbedding p v)) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z' (onePointEmbedding p s) = ((matrixIdentityOnePoint (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePoint_4 f g s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := onePointIdentity_20 (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = onePointEmbedding p v := hb
  have hInjectiveIdentity_55 : Function.Injective b := fun v w h => (onePointEmbedding p).injective (by rw [← hb', ← hb', h])
  have isIntegralIff : ∀ v ∈ C, ∃ R, IsIntegerStepWithin (z' (onePointEmbedding p v)) R := fun v hvImpl => by
    obtain ⟨R, hR⟩ := int v hvImpl
    rw [hz v hvImpl]
    exact ⟨_, (mulGe_2 hS (n v) _).box hR⟩
  obtain ⟨D, hg, hzDImpl⟩ := equivFinIdentity p C hInjectiveIdentity_55 z int
  obtain ⟨D', hg', hSupportMonomialIdentity_4⟩ := equivFinIdentity p C hInjectiveIdentity_55 z' isIntegralIff
  obtain ⟨F, G, hFG, hMatrixBound, hvalImpl, hbest⟩ :=
    isCoprimeIdentity (algebraMap (ZMod p) K) powMemO γ (fun v => (b v : OnePoint K)) hb
  have logHeightLeNum : ∀ v, onePointEmbedding (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have valuationEqOne_7 := fun F' G' : K[X] => equivFinIdentity_3 (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := SpecialLinearGroupSubalgebraEndOne.univIdentity_5 S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [hzDImpl]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [hSupportMonomialIdentity_4, hzDImpl, ← logHeightLeNum]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [valuationEqOne_7, valuationEqOne_7, hMatrixBound]; exact hbest f' g' h) (b s)
  rw [backOnePointEq p C hb' z' D' hg' hSupportMonomialIdentity_4 s, backOnePointEq p C hb' z D hg hzDImpl s, key, valuationEqOne_7, hMatrixBound, hvalImpl, logHeightLeNum]

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
