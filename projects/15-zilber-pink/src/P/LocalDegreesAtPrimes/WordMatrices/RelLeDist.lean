module

public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.GeometryPlace.InfSupAssocOfLeSupMemTheory
open ClosedSubmoduleSystem ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z z' : L2Filtration 𝔏}

theorem mvPolynomialNeIsHomogeneous (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1

theorem subIdentityMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := by simpa only [ClosedSubmoduleSystem.nIdentity] using (v.pure S).2.1

theorem placeMem (z : L2Filtration 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C Unit (v.realizeFiltration z).pt.2

theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) :
    v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have hB := InfSupAssocOfLeSupMemTheory.mvPolynomialNeIsHomogeneous v (z.step c)
  rw [← sIdentity hB, ← add_neg_cancel c, singleEqMul c (-c) hB]
  exact (monotoneInProof c (v.T.scale_mem_C _ _ hB) (placeMem v z)).2 ((v.isLUB_realizeFiltration z hz).1 ⟨c, rfl⟩)

theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (L2Filtration.stepInProof_2 hz).filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFiltration z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := InfSupAssocOfLeSupMemTheory.mvPolynomialNeIsHomogeneous v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, GeometryPlace.subEqBot, subEqBot_4, bot_le]
    refine le_sup_of_le_left (((monotoneInProof _ (hB _) (hB _)).2 (v.realize.monotone (z.anti hc))).trans ?_)
    exact subAddCancelSubNonnegLe (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((monotoneInProof _ (hB _) lubMem).2 (subIdentityMonoLe v _)).trans
      (subAddCancelSubNonnegLe (by linarith) lubMem))

theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subInProof φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := grpOverBound_3 v hz (c - φ) c
  have hB := InfSupAssocOfLeSupMemTheory.mvPolynomialNeIsHomogeneous v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.scale_mem_C (-M) _ hB) (v.T.scale_mem_C (-(c - φ)) _ lubMem)
  have h1 := (monotoneInProof c (placeMem v z) hs).2 hle
  rw [supMemHSEq c (v.T.scale_mem_C _ _ hB) (v.T.scale_mem_C _ _ lubMem), ← singleEqMul _ _ hB,
    ← singleEqMul _ _ lubMem, show c + -(c - φ) = φ by ring] at h1
  have h2 := pureSubNonnegEq (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, sIdentity lubMem, sIdentity hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.nIdentity, ← h2, inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ lubMem)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.realize (z.step c)) (v.T.subInProof φ (v.realize (z'.step (c - φ))))).toReal
      ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  have h1 := le_inf (grpOverBound_10 v hz c) (subIdentityMonoLe v (z.step c))
  have h2 := inf_comm (v.T.scale c (v.realizeFiltration z').pt.1) v.T.o ▸ grpOverBound_11 v hz' c hφ
  refine (ENNReal.toReal_mono (LatticeSystem.relDistinct _ _) ?_).trans (ClosedSubmoduleSystem.relLeDist_2 _ _)
  exact ((MeasuredSubmoduleSystem.relBound_3 _ h1 _).trans (MeasuredSubmoduleSystem.relBound _ _ h2)).trans
    ((MeasuredSubmoduleSystem.relBound_7 _ _ _ _).trans (relEqENNReal c (placeMem v z) (placeMem v z')).le)

end ArithmeticProofFramework.GeometryPlace.InfSupAssocOfLeSupMemTheory
