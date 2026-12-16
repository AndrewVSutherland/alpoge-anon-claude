module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime]

namespace OneNsmulAddNsmulTheory

variable {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem ofEqInProof {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : AtTopCondition p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : AtTopCondition p x' y' :=
  ((AtTopCondition.of_eqImpl fun D i => (hx D i).symm).trans h).trans (AtTopCondition.of_eqImpl hy)

theorem yGt_2 {N : MatrixZModCondition Ω} {y : Ω.F} (h : AtTopOfForallCondition N p fun _ (_ : Unit) => y) (ι : Type) :
    AtTopOfForallCondition N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem commutePowBound_2 (X : SubfieldActSubgroupZModModulesData m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (PrimeFieldClosure p)ˣ) :
    Commute ((X.powBoundInProof_16 k).tor p D s) ((X.powBoundInProof_16 k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow]
  exact ((X.powBoundInProof_116 k' k _) _).symm.eq

theorem subgroupSubGtY (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type} {y : Ω.F} (h : AtTopOfForallCondition (X.powBoundInProof_16 0) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) : AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := SubfieldActSubgroupZModModulesData.powBoundGt h h t
  have hn := subgroupSubGt X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => subgroupSub ((X.powBoundInProof_16 0).tor p D (t i))
  refine ha.trans (ofEqInProof hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem subgroupSubGt_4 (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (n • k)).tor p D (t i)) • y)
      fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using subgroupSubGtY X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := SubfieldActSubgroupZModModulesData.powBoundGt (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i))
    refine ha.trans (ofEqInProof hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem subgroupSubGt_6 (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) (j : ℕ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => subgroupSub (torInProof_4 (fun l => X.nlImpl l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [torInProof_4] using subgroupSubGtY X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.nlImpl j = X.powBoundInProof_16 (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [torInProof_4, hnl]
    have ha := SubfieldActSubgroupZModModulesData.powBoundGt (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (subgroupSubGt_4 X hy t (Finsupp.single j 1) j).smul fun D i =>
      subgroupSub ((X.powBoundInProof_16 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => subgroupSub ((X.powBoundInProof_16 (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.powBoundInProof_16 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => subgroupSub ((X.powBoundInProof_16 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          subgroupSub ((X.powBoundInProof_16 (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine ofEqInProof hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (commutePowBound_2 X _ _ D (t i) (t i)).eq]
    have e2 : AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          subgroupSub ((X.powBoundInProof_16 (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => subgroupSub ((X.powBoundInProof_16 (Finsupp.single j 1)).tor p D (t i) ^ j *
          torInProof_4 (fun l => X.nlImpl l) p D (t i) j) • y := by
      refine ofEqInProof hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((commutePowBound_2 X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end OneNsmulAddNsmulTheory

open OneNsmulAddNsmulTheory in
theorem subgroupSubGt_3 {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => y) (t : ℕ → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D (_ : Unit) =>
            subgroupSub ((X.powBoundInProof_16 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => subgroupSub (torInProof_4 (fun l => X.nlImpl l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : ℕ) => y := fun k => yGt_2 (hy k) ℕ
  rw [hs]
  have h1 := subgroupSubGt X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := subgroupSubGt_6 X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
