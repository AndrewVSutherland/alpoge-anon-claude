module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction FiniteMassSubmoduleSystem SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqCard_2 (X : M.Sub Unit) : rank (M := M) (X.pow ι) = Fintype.card ι * rank X := by
  simpa [rank, subEqBot_8, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.toMeasuredSubmoduleSystem.relEqCard ι X ⊥)

theorem comapSubmoduleInfLeInfLeft (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    rank (M := M) (A ⊓ X.pow ι) ≤
      rank (M := M) (A ⊓ comap t ⊥ ⊓ X.pow ι) + rank (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := RealValuedLattice.strictMonotoneLe (le_inf (monoIdentity t (@inf_le_left _ _ A _))
    ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t X)))
  rw [subCardEq, subCardEq] at h
  linarith [rank_eq_rank_map_add_rank_inf_ker t (A ⊓ X.pow ι)]

theorem comapSubmoduleEqSub_2 (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ : M.Sub ι) + rank (M := M) (B ⊓ map t ⊤) =
      rank (M := M) (B.comap t) + rank (M := M) (map t ⊤) := by
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (⊤ : M.Sub ι)
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (comap t B)
  rw [← top_inf_eq (comap t B), comapSubmoduleIdentity_2, inf_assoc, ← comapSubmoduleIdentity_3, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem comapSubmoduleLeInf (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ ⊓ X.pow ι) + rank (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      rank (M := M) (B.comap t ⊓ X.pow ι) + rank (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (X.pow ι ⊓ comap t B)
  rw [comapSubmoduleIdentity_2, inf_assoc, ← comapSubmoduleIdentity_3, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := RealValuedLattice.subLeAdd B (le_inf (monoIdentity t le_top) (arithmeticActionSumMemLe t X))
  simp only [subCardEq] at h₃
  rw [top_inf_eq, inf_comm (comap t B), inf_assoc B]
  linarith [rank_eq_rank_map_add_rank_inf_ker t (X.pow ι)]

def stepSub_3 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  rank (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then rank S else 0

def stepSub (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, stepSub_3 x S a

theorem matrixIdentity_250 (x : M.F) (S : M.Sub Unit) : stepSub x S = conePairing (L2Filtration.ofLatticeElement S) x := by
  rw [L2Filtration.stepIdentity_3, stepSub]
  congr 1 with a
  rw [stepSub_3, nIdentity, subCardEq, subCardEq]

theorem stepSubEqZero [IsEmpty ι] (x : M.F) (S : M.Sub ι) : stepSub_3 x S = 0 := by
  funext a
  simp [stepSub_3, sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]

section Power

variable (M ι) [Nonempty ι]

theorem cardNeZero_9 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev TendstoDistinctSubCarrier : Type := (M.tendstoDistinct _ (cardNeZero_9 ι)).Sub ι

variable {M ι}

def subCard_2 (S : M.Sub ι) : TendstoDistinctSubCarrier M ι := S

theorem subCardEqCard (S : M.Sub ι) : val (subCard_2 S) = rank S / Fintype.card ι :=
  (tendstoDistinctENNReal M _ (cardNeZero_9 ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def subInProof_147 : M.Sub Unit →o TendstoDistinctSubCarrier M ι := ⟨fun U => U.pow ι, fun _ _ h => spanBound_2 h⟩

theorem cardMulDivCancelLeftEq (U : M.Sub Unit) : val (subInProof_147 ι U) = val U := by
  change RealValuedLattice.val (subCard_2 (SubmoduleSystem.Sub.pow ι U)) = _
  rw [subCardEqCard, subEqCard_2, FiniteMassSubmoduleSystem.subCardEq, mul_div_cancel_left₀ _ (by positivity)]

theorem subEqTop_18 : subInProof_147 ι (⊤ : M.Sub Unit) = ⊤ := SubmoduleSystem.Sub.subEqTop_3

def subInProof_49 (x : M.F) : L2Filtration (TendstoDistinctSubCarrier M ι) := L2Filtration.mapRankPreserving (subInProof_147 ι) (cardMulDivCancelLeftEq ι) (subEqTop_18 ι) x

theorem distIdentity_133 (x y : M.F) : dist (subInProof_49 ι x) (subInProof_49 ι y) = dist x y :=
  L2Filtration.distIdentity_30 _ (cardMulDivCancelLeftEq ι) (subEqTop_18 ι) (fun U V => SubmoduleSystem.Sub.subSubmoduleEq U V) x y

theorem matrixIdentityMatrixEq_5 (x : M.F) : radius (subInProof_49 ι x) = radius x := by
  have h0 : subInProof_49 ι (0 : M.F) = 0 := L2Filtration.valueEqZero_47 _ (cardMulDivCancelLeftEq ι) (subEqTop_18 ι)
  rw [RadialMetricAction.radius, RadialMetricAction.radius, ← h0, distIdentity_133]

theorem lawCardIdentityEq (x y : M.F) : subInProof_49 ι (x ⊞₂ y) = subInProof_49 ι x ⊞₂ subInProof_49 ι y :=
  L2Filtration.rangeStepEq_2 _ (cardMulDivCancelLeftEq ι) (subEqTop_18 ι) (fun U V => SubmoduleSystem.Sub.subSubmoduleEq U V) x y

variable {ι}

theorem stepSubEqCard (x : M.F) (S : M.Sub ι) (a : ℝ) : stepSub_3 x S a = Fintype.card ι *
    (val (subCard_2 S ⊓ (subInProof_49 ι x).step a) - if a ≤ 0 then val (subCard_2 S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (subInProof_49 ι x).step a = SubmoduleSystem.Sub.pow ι (x.step a) from
    L2Filtration.stepIdentity_2 _ (cardMulDivCancelLeftEq ι) (subEqTop_18 ι) x a, stepSub_3]
  change _ = _ * (RealValuedLattice.val (subCard_2 (S ⊓ SubmoduleSystem.Sub.pow ι (x.step a))) - _)
  rw [subCardEqCard, subCardEqCard, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem cardIdentity_72 (x : M.F) (S : M.Sub ι) :
    stepSub x S = Fintype.card ι * conePairing (L2Filtration.ofLatticeElement (subCard_2 S)) (subInProof_49 ι x) := by
  rw [stepSub, L2Filtration.stepIdentity_3, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (stepSubEqCard x S))

end Power

theorem integrableStepSub (x : M.F) (S : M.Sub ι) : Integrable (stepSub_3 x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact stepSubEqZero x S ▸ integrable_zero _ _ _
  · exact funext (stepSubEqCard x S) ▸ (L2Filtration.integrableGtStep (subCard_2 S) (subInProof_49 ι x)).const_mul _

private theorem stepSubEqZero_3 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : stepSub x S = 0 := by
  simp [stepSub, stepSubEqZero x S]

theorem addBound_190 (x y : M.F) (S : M.Sub ι) : stepSub x S + stepSub y S ≤ stepSub (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [stepSubEqZero_3]
  · rw [cardIdentity_72, cardIdentity_72, cardIdentity_72, lawCardIdentityEq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (RadialMetricAction.matrixBound _ _ _) (Nat.cast_nonneg _)

theorem mulNonneg (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, stepSub x S ≤ C * radius x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [stepSubEqZero_3]⟩
  refine ⟨Fintype.card ι * RadialMetricAction.radius (L2Filtration.ofLatticeElement (subCard_2 S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [cardIdentity_72, mul_assoc, ← matrixIdentityMatrixEq_5 ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RadialMetricAction.matrixLeMul _ _)) (by positivity)

theorem natAbsIdentity_19 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    stepSub ((L2Filtration.ofLatticeElement U).shift c) S = rank (M := M) (S ⊓ U.pow ι) + c * rank S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [stepSubEqZero_3, sIdentity_2 S ⊥, sIdentity_2 (S ⊓ U.pow ι) ⊥, FiniteMassSubmoduleSystem.rank_bot]
  have hP : subInProof_49 ι ((L2Filtration.ofLatticeElement U).shift c) = (subInProof_49 ι (L2Filtration.ofLatticeElement U)).shift c := rfl
  have hV : val (subCard_2 S ⊓ subInProof_147 ι U) = FiniteMassSubmoduleSystem.rank (S ⊓ SubmoduleSystem.Sub.pow ι U) / Fintype.card ι :=
    subCardEqCard (S ⊓ SubmoduleSystem.Sub.pow ι U)
  rw [cardIdentity_72, hP, L2Filtration.matrixIdentity_26, show subInProof_49 ι (L2Filtration.ofLatticeElement U) = L2Filtration.ofLatticeElement (subInProof_147 ι U)
    from L2Filtration.stepIdentityApplyIteEq _ _ _ _, L2Filtration.matrixIdentity_29, L2Filtration.matrixIdentityEq, hV, subCardEqCard]
  field_simp

theorem subEqCard_5 (x : M.F) : stepSub x (⊤ : M.Sub ι) = Fintype.card ι * x.firstMoment := by
  rw [← L2Filtration.topIdentity_3, ← matrixIdentity_250, stepSub, stepSub, ← integral_const_mul]
  congr 1 with a
  simp only [stepSub_3, top_inf_eq, subEqCard_2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass]; split_ifs <;> simp [mul_sub]

theorem subEqZero_17 (x : M.F) : stepSub x (⊥ : M.Sub ι) = 0 := by
  simp [stepSub, stepSub_3, FiniteMassSubmoduleSystem.rank_bot]

theorem integralAdd {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, rank (M := M) (A ⊓ X.pow _) + rank (M := M) (B ⊓ X.pow _) ≤
      rank (M := M) (C ⊓ X.pow _) + rank (M := M) (D ⊓ X.pow _)) (e : rank A + rank B = rank C + rank D) :
    stepSub x A + stepSub x B ≤ stepSub x C + stepSub x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := integrableStepSub x T
  rw [stepSub, stepSub, stepSub, stepSub, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [stepSub_3]; split_ifs <;> linarith [h (x.step a)]

theorem addBound_281 (x : M.F) (A B : M.Sub ι) :
    stepSub x A + stepSub x B ≤ stepSub x (A ⊔ B) + stepSub x (A ⊓ B) := by
  refine integralAdd (fun X => ?_) (by rw [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf])
  have h1 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (A ⊓ SubmoduleSystem.Sub.pow ι X) (B ⊓ SubmoduleSystem.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (sup_le (inf_le_inf_right (SubmoduleSystem.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (SubmoduleSystem.Sub.pow ι X) (le_sup_right (a := A))))]

theorem comapSubmoduleBound_8 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    stepSub x A ≤ stepSub x (A ⊓ comap t ⊥ : M.Sub ι) + stepSub x (A.map t : M.Sub κ) := by
  simpa [subEqZero_17] using integralAdd (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [FiniteMassSubmoduleSystem.rank_bot] using comapSubmoduleInfLeInfLeft X t A)
    (by rw [FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A]; ring)

theorem subLeComapSubmodule (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    stepSub x (⊤ : M.Sub ι) + stepSub x (B ⊓ map t ⊤ : M.Sub κ) ≤
      stepSub x (B.comap t : M.Sub ι) + stepSub x (map t ⊤ : M.Sub κ) :=
  integralAdd (fun X => comapSubmoduleLeInf X t B) (comapSubmoduleEqSub_2 t B)

theorem valueEqZero_301 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), GeneratedBy 𝒰 ι S → stepSub x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, stepSub x U = 0) {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : stepSub x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact subEqZero_17 x
  | @inf ι _ A B hA hB hIhy ihBImpl | @sup ι _ A B hA hB hIhy ihBImpl =>
    linarith [addBound_281 x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA hIhy =>
    linarith [comapSubmoduleBound_8 x t A, le _ _ (SubmoduleSystem.GeneratedBy.map t hA),
      le _ _ (hA.inf (SubmoduleSystem.GeneratedBy.comap t (SubmoduleSystem.GeneratedBy.bot _)))]
  | @comap ι κ _ _ t B hB ihBImpl =>
    have htop := subEqCard_5 (ι := ι) x
    have hT : SubmoduleSystem.GeneratedBy 𝒰 κ (SubmoduleSystem.Sub.map t ⊤) := SubmoduleSystem.GeneratedBy.map t (SubmoduleSystem.GeneratedBy.top ι)
    rw [hm, mul_zero] at htop
    linarith [subLeComapSubmodule x t B, addBound_281 x B (SubmoduleSystem.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (SubmoduleSystem.GeneratedBy.comap t hB)]

private theorem matrixEqZero_168 {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, GeneratedBy 𝒰 Unit S → stepSub x S = 0) {T : M.Sub Unit} (hT : T ∈ M.genClosure 𝒰 Unit) :
    conePairing (L2Filtration.ofLatticeElement T) x = 0 := by
  by_contra hNeInProof
  have hp : 0 < |conePairing (L2Filtration.ofLatticeElement T) x| := abs_pos.2 hNeInProof
  have hn : 0 ≤ radius x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|conePairing (L2Filtration.ofLatticeElement T) x| / (radius x + 1)) ^ 2) (by positivity)
  have h1 := L2Filtration.matrixTopIdentity T B x
  rw [← matrixIdentity_250 x B, h B hB, sub_zero] at h1
  have hs : √(RealValuedLattice.rankDistance T B) < |conePairing (L2Filtration.ofLatticeElement T) x| / (radius x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : radius x * (|conePairing (L2Filtration.ofLatticeElement T) x| / (radius x + 1)) < |conePairing (L2Filtration.ofLatticeElement T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem matrixEqZero_56 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (h : ∀ S, GeneratedBy 𝒰 Unit S → stepSub x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.genClosure 𝒰 Unit) :
    conePairing x y = 0 := by
  rw [RadialMetricAction.matrixIdentity, L2Filtration.integrableEqStep y x]
  simp [matrixEqZero_168 h (hy _), hm]

end ArithmeticProofFramework.ResidueGeometry
