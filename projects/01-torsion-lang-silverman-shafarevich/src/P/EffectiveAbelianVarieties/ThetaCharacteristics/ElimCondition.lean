import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ValueNeZero
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ValuationIdentity

set_option linter.unusedSectionVars false
open Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ChartsAndUniformization.AddSubAssocZsmulOneTheory Polynomial
noncomputable section
namespace ThetaConstants.K.subgroupInProof_4

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem normEqOne_11 [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k} (h : ratFuncSubmodule E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, algebraMapIdentity_8 a → ∃ b, 2 • b ∈ submoduleInProof_19 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : toLexInProof n 4, θ (a + natDegreeEqEval b) ≠ 0) (a : ZmultiplesCarrier n) : ∃ b : toLexInProof n 4, ‖θ (a + natDegreeEqEval b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : toLexInProof n 4 => ‖θ (A + natDegreeEqEval i)‖
  have valuationBound (A β) (m : 4 • β ∈ submoduleInProof_19 n) : ‖θ (A + β)‖ ≤ ‖θ (A + natDegreeEqEval (ν A))‖ := by
    obtain ⟨i, w, e⟩ := mulIdentity_381 E m
    simpa [T, u] using (congrArg norm (e θ h.matrixInProof_21 A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : toLexInProof n 4 => castNeZeroFieldSimpMem four_ne_zero i
  have up {A A'} (l : A - A' ∈ submoduleInProof_19 n) : ‖θ (A + natDegreeEqEval (ν A))‖ ≤ ‖θ (A' + natDegreeEqEval (ν A'))‖ := by
    convert valuationBound A' (A - A' + natDegreeEqEval (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := nNeSubmodule a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : toLexInProof n N => ‖θ (natDegreeEqEval c + natDegreeEqEval (ν (natDegreeEqEval c)))‖
  have lo (A) (o : N • A ∈ submoduleInProof_19 n) : ‖θ (natDegreeEqEval c + natDegreeEqEval (ν (natDegreeEqEval c)))‖ ≤ ‖θ (A + natDegreeEqEval (ν A))‖ :=
    (NatCastPosMemZmultiplesIffTheory.subMembership_4 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • natDegreeEqEval c) (smul_comm N 2 (natDegreeEqEval c) ▸ nsmul_mem (castNeZeroFieldSimpMem z c) 2)
  generalize natDegreeEqEval c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-natDegreeEqEval (ν (2 • B))) (algebraMapIdentity_8.existsCharZeroIsAlgClosed ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize natDegreeEqEval (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ submoduleInProof_19 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.prodLeSum ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + natDegreeEqEval (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + natDegreeEqEval (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := submoduleMembership_72 (castNeZeroFieldSimpMem two_ne_zero b)
      have x₃ := submoduleMembership_72 x₁
      have valuationSubringInProof_2 (γ) (o : 4 • γ ∈ submoduleInProof_19 n) : ‖θ (-(B + γ) + natDegreeEqEval b)‖ ≤ ‖θ (B + natDegreeEqEval (ν B))‖ := by
        rw [← h.matrixInProof_21.even, show -(-(B + γ) + natDegreeEqEval b) = B + (γ - natDegreeEqEval b) by abel]
        exact valuationBound _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := valuationBound B (β - δ - x + natDegreeEqEval b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := valuationSubringInProof_2 (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := valuationSubringInProof_2 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem elimCondition_8 [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k} (h : ratFuncSubmodule E θ) (t : (2 : k) ≠ 0) (s : submoduleAddSubmonoid θ)
    (ne : ∀ a, ∃ b : toLexInProof n 4, θ (a + natDegreeEqEval b) ≠ 0) : ElimCondition 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (natDegreeEqEval i) ⟨2, castNeZeroFieldSimpMem four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := submoduleNeZero_5 h t ![-a + natDegreeEqEval i, -a + natDegreeEqEval i, natDegreeEqEval i + x, -(natDegreeEqEval i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.matrixInProof_21.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end ThetaConstants.K.subgroupInProof_4

end
