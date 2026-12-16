import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.IdealMvPolynomial
import P.TranscendenceValuations.CurvePlaces.EvalIff
set_option autoImplicit false

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial IntermediateField DynamicalSetting Set UniformBounds.DerivativeMonomialSuccGenTheory
open UniformBounds.GeneralPosition (CutOutInWeight points)
open UniformPoints.W (ackIterateSuccApply Bd ackMonoRightIterateLeOfLeLe)

theorem totalDegreeEqZero {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, UniformBounds.GeneralPosition.Dominates e X) → UniformPoints.ValFrameCondition c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (matrixInProof_81 : CutOutInWeight δ Z) (dom : ∃ e, UniformBounds.GeneralPosition.Dominates e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ points (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, hZImpl⟩ := matrixInProof_81
  obtain ⟨hMvPolynomialTotalDegree_2, mvPowerSeriesPderiv⟩ : ∃ hMvPolynomialTotalDegree_2 : Set (MvPolynomial (Fin N) k), hMvPolynomialTotalDegree_2 = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ points (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ hMvPolynomialTotalDegree_2, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ hMvPolynomialTotalDegree_2, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [hZImpl]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := mulEqSubring (Ω := adjoin ℚ t) A
      have mBImpl : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ hMvPolynomialTotalDegree_2 := fun i => by
        rw [mvPowerSeriesPderiv]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (hZImpl ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (evalIff_31 li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (mBImpl i), mul_zero]
    obtain ⟨P, p1, p2, p3Impl⟩ := H Z ⟨hMvPolynomialTotalDegree_2, fun A hA => (mvPowerSeriesPderiv ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, p3Impl⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [mvPowerSeriesPderiv] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def MvPolynomialCardCondition_2 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (MvPolynomialCardCondition_2 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + MvPolynomialCardCondition_2 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem algebraicIndependentNeZero {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (c₁ δ) Z)
    (aevalIdentity : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), CutOutInWeight δ Z → (∃ e, UniformBounds.GeneralPosition.Dominates e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ points Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (idealMvPolynomial_28 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ MvPolynomialCardCondition_2 c₁ c₂ n δ ∧ points Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (MvPolynomialCardCondition_2 c₁ c₂ n δ) Z ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z hZImpl => ((h Z (h3 Z hZImpl).1).not_ge ?_).elim⟩
    simpa using heightLeN (h3 Z hZImpl).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = MvPolynomialCardCondition_2 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : MvPolynomialCardCondition_2 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ points Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ CutOutInWeight (B₁ + B₃) Y ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Y := fun Z hZImpl => by
      obtain ⟨iZ, matrixInProof_81⟩ := powMemAddSubmonoid Z hZImpl
      by_cases q : ∃ e, UniformBounds.GeneralPosition.Dominates e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, p3Impl⟩ := aevalIdentity B₁ n₁ Z (univInProof_2 l₁ matrixInProof_81) q
        rw [← e₂] at p1
        obtain ⟨𝒴, y1Impl, y2, hRLeY⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixInProof_81
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := isPrimeInProof_5 iZ
            have := isPrimeInProof_5 iY
            have lt : idealMvPolynomial_28 Z < idealMvPolynomial_28 Y := ⟨fun A hA => evalIff_22.2 fun y hy => evalIff_22.1 hA y (zSubsetX iY hy).1,
              fun le => p2 (evalIff_22.1 (le (evalIff_22.2 fun y hy => (zSubsetX iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at y1Impl hRLeY
        refine ⟨𝒴, y1Impl.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, p3Impl y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, ratFunc_6, oneLeMulOfOneLeOfOneLe⟩ := hRLeY Y hY
        refine ⟨⟨?_, iY.2⟩, univInProof_2 (Nat.le_add_left _ _) ratFunc_6, oneLeMulOfOneLeOfOneLe⟩
        obtain ⟨T, -, hT⟩ := ratFunc_6
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨zSubsetX iZ (zSubsetX iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, univInProof_2 (l₁.trans (Nat.le_add_right _ _)) matrixInProof_81, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 f3Impl using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encardBound_3 (finite_of_encard_le_coe z1Impl) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (z1Impl.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, hZImpl, subringInProof_101⟩ := z2Impl.ge hx.1
      obtain ⟨Y, hY, toNNRealInProof_9⟩ := f2 Z hZImpl ⟨subringInProof_101, hx.2⟩
      exact ⟨Y, mem_biUnion hZImpl hY, toNNRealInProof_9⟩
    · obtain ⟨Z, hZImpl, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, ratFunc_6, q⟩ := f3Impl Z hZImpl Y hY
      exact ⟨iY, univInProof_2 (Nat.le_add_left _ _) ratFunc_6, q⟩

theorem addBound_710 {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ ackIterateSuccApply 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ ackIterateSuccApply 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, MvPolynomialCardCondition_2 c₁ c₂ n δ ≤ ackIterateSuccApply 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (ackMonoRightIterateLeOfLeLe (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = MvPolynomialCardCondition_2 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : MvPolynomialCardCondition_2 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : Bd 20 1000000 δ B₁ := e₁ ▸ Bd.max (Bd.subInProof_2 le_rfl) ((b₁ δ).trans (ackMonoRightIterateLeOfLeLe (by norm_num) (by norm_num) le_rfl))
    have h2 : Bd 20 1000100 δ (c₂ B₁) := Bd.mono (Bd.eNNRealIdentity (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : Bd 20 1000100 δ B₂ := e₂ ▸ Bd.max (Bd.mono h1 (by norm_num)) h2
    have h4 : Bd 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ Bd.eNNRealIdentity (ih B₂) h3 le_rfl
    have h5 : Bd 20 (1000200 * (n + 1) + 1000100) δ B₁ := Bd.mono h1 (by omega)
    rw [eB]
    exact Bd.mono (Bd.add (Bd.mul (Bd.mono h5 (Nat.le_succ _)) (Bd.succImpl h4 (by norm_num) (by norm_num)) (by norm_num)) (Bd.mono (Bd.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem evalEqFderiv (uniformPoints_81 : UniformPoints.Y.MvPolynomialTotalDegreeCondition_34) (valuationSubringGtMax : UniformPoints.Y.SubmoduleCutOutInWeightCondition) : UniformPoints.Y.SubringCharZeroCondition := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := uniformPoints_81 v w
  obtain ⟨c₁, b₁, h₁⟩ := valuationSubringGtMax
  refine ⟨fun s => MvPolynomialCardCondition_2 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X mvPolynomialBound_4 => ?_⟩
  · have n1 : Bd 21 1 s 250 := Bd.ackBound (j := 0) (by norm_num) (by norm_num)
    have n2Impl : Bd 21 2 s (250 * 250) := Bd.mul n1 n1 (by norm_num)
    have toNNRealSubmodule : Bd 21 3 s (250 * 250 * 250) := Bd.mul n2Impl (Bd.mono n1 (by norm_num)) (by norm_num)
    have s2 : Bd 21 3 s (s + 1 + 1) := Bd.mono (Bd.succImpl (Bd.succImpl (Bd.subInProof_2 (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : Bd 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (Bd.mul toNNRealSubmodule s2 (by norm_num))
    exact Bd.mono (Bd.isHomogeneousEqMatrix (addBound_710 b₁ b₂ (s + 1) s) (Bd.subInProof_2 le_rfl) hb (by norm_num)) (by norm_num)
  · exact algebraicIndependentNeZero (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => totalDegreeEqZero t (h₂ δ k N hδ t ht)) (s + 1) s hN X mvPolynomialBound_4
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end UniformPoints.MapEvalPushNegTheory.Y
