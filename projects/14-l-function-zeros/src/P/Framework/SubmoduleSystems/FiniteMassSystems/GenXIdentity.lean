module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cardIdentity_119 (x y : M.F) :
    L2Filtration.jointRankMeasure (subInProof_49 ι x) (subInProof_49 ι y) = (Fintype.card ι : ℝ≥0) • L2Filtration.jointRankMeasure x y := by
  refine L2Filtration.measureIdentity _ _ fun a b => ?_
  rw [stepIdentity_9, stepIdentity_9, ← subSubmoduleEq, subCardEq, subEqCard_2, ← subCardEq, ← L2Filtration.jointRankMeasure_Ici_prod_Ici]
  simp

theorem cardIdentity_83 (x : M.F) : (subInProof_49 ι x).rankMeasure = (Fintype.card ι : ℝ≥0) • x.rankMeasure := by
  simp only [L2Filtration.rankMeasure, cardIdentity_119]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem cardIdentity_179 (x : M.F) : (subInProof_49 ι x).firstMoment = Fintype.card ι * x.firstMoment := by
  simp only [L2Filtration.firstMoment, cardIdentity_83, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem lawCardIdentityEq (x y : M.F) : subInProof_49 ι (x ⊞₂ y) = subInProof_49 ι x ⊞₂ subInProof_49 ι y := by
  refine (L2Filtration.zIdentity_6 (fun a b => ?_) ?_).symm
  · rw [stepIdentity_9, stepIdentity_9, stepIdentity_9, ← subSubmoduleEq]
    exact spanBound_2 (L2Filtration.stepBoundInProof_3 x y a b)
  · rw [cardIdentity_179, cardIdentity_179, cardIdentity_179, L2Filtration.addIdentity, mul_add]

theorem valueEqZero_665 : subInProof_49 ι (0 : M.F) = 0 := by
  refine L2Filtration.xEqY_3 dense_univ fun a _ => ?_
  rw [stepIdentity_9, L2Filtration.stepEqBot, L2Filtration.stepEqBot]
  split_ifs <;> simp

theorem atomInProof {x x' : M.F} (h : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (subInProof_49 ι x) (subInProof_49 ι x') := by
  unfold L2Filtration.IsOpposite at *
  rw [← lawCardIdentityEq, h, valueEqZero_665]

theorem xIdentity_28 (x : M.F) : subInProof_49 Unit x = x :=
  L2Filtration.xEqY_3 dense_univ fun a _ => by rw [stepIdentity_9, nIdentity]

theorem subIff_33 {x x' : M.F} (h : L2Filtration.IsOpposite x x') : ∃ E : Set M.toSubmoduleSystem.subalgebraEnd,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S ↔ ∀ e ∈ E, S.subInProof_3 e ≤ S := by
  refine ⟨{e | ∃ a, x.rankMeasure {a} = 0 ∧ e * e = e ∧ subInProof_3 e ⊤ = x.step a ∧
    subInProof_3 (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(atomInProof h).sEqStep_2]
  simp only [cardIdentity_83, stepIdentity_9]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [subIff_10 he, subIdentity_68, subIdentity_68 (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.rankMeasure {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := mulEqSub (h.isComplLinearMap h0)
      have := (subIff_10 he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [subIdentity_68, subIdentity_68 (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem subIffSub {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S) :
    L2Filtration.PairingsCancelAt (subInProof_49 κ x) (subInProof_49 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := subIff_33 h
  refine (hE κ _).2 fun e he => ?_
  rw [subtypeSubmoduleEq]
  exact monoIdentity t ((hE ι S).1 hS e he)

theorem comapSubmodule_13 {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : L2Filtration.PairingsCancelAt (subInProof_49 κ x) (subInProof_49 κ x') S) :
    L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') (S.comap t) := by
  obtain ⟨E, hE⟩ := subIff_33 h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [iffIffConst]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := iffIffSub.1 hy
  rw [submoduleSystemIffArithmeticAction] at hz ⊢
  have hc : arithmeticAction _ t (fun i => e.1 (z i)) = fun k => e.1 (arithmeticAction _ t z k) := by
    funext k
    simp [arithmeticActionEqSum, map_sum, map_smul]
  rw [hc]
  exact iffIffConst.1 hS' (iffIffSub.2 ⟨_, hz, rfl⟩)

theorem genXIdentity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S := by
  induction hS with
  | @gen U hU => rw [xIdentity_28, xIdentity_28]; exact h𝒰 U hU
  | bot ι => exact (atomInProof h).supClosedInclusion.1
  | inf _ _ ha hb => exact (atomInProof h).supClosedInclusion.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (atomInProof h).supClosedInclusion.2.2.1 ha hb
  | map t _ ha => exact subIffSub h t ha
  | comap t _ hb => exact comapSubmodule_13 h t hb

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
