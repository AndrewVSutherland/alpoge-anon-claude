module

public import P.AbcPolynomialMethod.GradedOperatorSlices.DepNonneg

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section CompleteMeasuredSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) :
    GaloisConnection (Sub.subInProof_34 t : M.Sub ι → M.Sub κ) (Sub.subInProof_53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem subBound_40 (f : M.toSubmoduleSystem.subalgebraEnd) {A F : M.Sub ι} (h : F ≤ Sub.subInProof_18 f ⊥) :
    rank (A.subInProof_3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  have h₁ := subIdentity_6 f (A ⊔ F)
  have h₂ := strictMono_rank.monotone ((Sub.galoisConnectionSub f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := strictMono_rank.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.subInProof_18 f ⊥)
  linarith

theorem subIdentity_41 (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.subInProof_34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.subInProof_53 t) := by
  have h := congrArg ENNReal.toReal (MeasuredSubmoduleSystem.relIdentity_26 _ t A B)
  rwa [relIdentity_4, relIdentity_4, RealValuedLattice.rel, RealValuedLattice.rel, inf_eq_right.2 le_sup_right] at h

theorem singleSubLe (t : Matrix Unit ι M.toSubmoduleSystem.subalgebraEnd) (U : M.Sub Unit) (i : ι) :
    U.subInProof_3 (t () i) ≤ (U.pow ι).subInProof_34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aevalMemSubmodule_3.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [sumIdentity_15, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end CompleteMeasuredSubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)
  (t : WittCoordinatePolynomials.elimInr dep → ℕ)

theorem subIdentity_155 (f : S.m.N.toSubmoduleSystem.subalgebraEnd) :
    (S.oneLeValuation t).subInProof_3 f = Sub.subInProof_3 (f * S.m.a.G.degreeOfEqMinpoly (S.integralBound t)) ⊤ :=
  (Sub.mulIdentity_15 f _ ⊤).symm

theorem subLeMvPolynomial {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤
      rank (((S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))).subInProof_3
        (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)))) := by
  rw [← Sub.mulIdentity_15, subIdentity_155, S.integralBoundEqMvPolynomial, ← subIdentity_155]
  have h₁ := subIdentity_6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeValuation t)
  have h₂ := strictMono_rank.monotone (inf_le_inf_left (S.oneLeValuation t) (S.subBound_14 h))
  linarith

theorem cardLeSup (𝒜 : Finset (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    𝒜.card * (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittCoordinatePolynomials.affineHeightImpl S.p) with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | x_2 => infer_instance
  | insert a 𝒜 ha hminImpl ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (subBound_40 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.galoisConnectionSub _ _ _).1 (by rw [← Sub.mulIdentity_15, subIdentity_155,
        S.integralBoundEqZero_3 (by rintro rfl; exact ha ha') (hminImpl a' ha') t, Sub.botIdentity])))
    linarith [subLeMvPolynomial S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem mvPolynomialLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (ha : WittCoordinatePolynomials.finsuppWeight S.p 1 a <
      S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) :
    (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.intermediateFieldGt {d | ∑ β, S.comapInProof d β < S.P.N - 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep)} := by
  refine (S.mvPolynomialLeDep a t).trans (S.m.a.G.sBoundSubLe fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.comapInProof d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.toCMemIntegralBound.1 hd) β).2
      have h₂ := (div_le_one (by linarith [oneLeLam S β])).2 (oneLeLam S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← sumIdentity_100, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.factorialBoundValuePosLe)]

theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).ncard *
        (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) + rank (S.m.lift (S.X.idealMvPowerSeries S.P)) ≤
      rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.factorialBoundValuePosLe, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep))]
  have fin := pts_2 (fun β => oneLeLam S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35 := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.submoduleInProof_35 : ℝ) := Nat.le_ceil _
    have hp := oneLeLam S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.submoduleInProof_35 by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => ptsIff.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 := Finset.sup_le fun a ha =>
    singleSubLe S.matrixDep_2 _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => mvPolynomialLeComap S t ht (deg a ha))
    S.liftLeCard_2).trans ((S.m.a.G.interIdentity_3 _ _).symm.le.trans ((S.m.a.G.sBoundSubLe fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.emptyEqBot.le)))
  have h₁ := rank_sup_add_rank_inf F (S.m.lift (S.X.idealMvPowerSeries S.P))
  have h₂ := strictMono_rank.monotone (sup_le_sup_right inside (S.m.lift (S.X.idealMvPowerSeries S.P)))
  have h₃ := cardLeSup S t _ low
  rw [meet, FiniteMassSubmoduleSystem.rank_bot] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
