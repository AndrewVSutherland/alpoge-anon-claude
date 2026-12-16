module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem signTypeIdentity_8 (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : signType P j a T = signType P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold signType
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem addEqSignType_4 (j : ℕ) (ω : MixedSampleSpace) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - signType S.P j (L.posOfNeZero j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - signType S.P j (L.posOfNeZero j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, SubSumMatrixCases.signTypeIdentity_3, sub_self, Int.zero_emod]
  simp only [RedData.T]
  exact Int.mul_ediv_cancel' hd

theorem subEqPow_8 (ω ω' : MixedSampleSpace) (c : D) (i : ℕ)
    (h : ∀ l < i, signType S.P l (L.posOfNeZero l ω c) (L.T l ω c) = signType S.P l (L.posOfNeZero l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := addEqSignType_4 L i ω c
    have e2 := addEqSignType_4 L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem finrankBoundIffCenterInvariant (k : ℕ) (ω ω' : MixedSampleSpace) (c : D) :
    L.finrankBound k ω c = L.finrankBound k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ hSumLeSum : MixedSampleSpace, L.finrankBound k hSumLeSum c = ((L.T 0 hSumLeSum c : ℤ) : ZMod (S.P ^ k)) := fun hSumLeSum => by
    simp [RedData.finrankBound, expIdentity_12, RedData.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem iffUnfoldMulPow (l : ℕ) (ω ω' : MixedSampleSpace) (c : D) (ha : L.posOfNeZero l ω c = L.posOfNeZero l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : mulEqSubmonoid l * mulEqSubmonoid l = 1 := by
    unfold mulEqSubmonoid
    rw [← mul_pow]
    norm_num
  simp only [RedData.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.posOfNeZero l ω' c) h).mul_left (mulEqSubmonoid l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (mulEqSubmonoid l)).add_left (L.posOfNeZero l ω' c)

theorem finrankBoundGt_2 (j : ℕ) (hj : j < S.r) :
    IsDeterminedBy (fun ω => (L.finrankBound (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.posOfNeZero l ω c = L.posOfNeZero l ω' c := fun l => by simp only [RedData.posOfNeZero, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (iffUnfoldMulPow L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have hcongInProof_3 : ∀ l < j + 1,
      signType S.P l (L.posOfNeZero l ω' c) (L.T l ω' c) = signType S.P l (L.posOfNeZero l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact signTypeIdentity_8 _ _ _ _ _ (hT l (by omega)).symm
  rw [finrankBoundIffCenterInvariant L, subEqPow_8 L ω' ω c (j + 1) hcongInProof_3]
  exact dvd_mul_right _ _

theorem finrankBoundGt (j : ℕ) (hj : j < S.r) :
    IsDeterminedBy (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.finrankBound (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.posOfNeZero l ω c = L.posOfNeZero l ω' c := fun l => by simp only [RedData.posOfNeZero, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (finrankBoundIffCenterInvariant L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have hcongInProof_3 : ∀ l' < m,
            signType S.P l' (L.posOfNeZero l' ω' c) (L.T l' ω' c) = signType S.P l' (L.posOfNeZero l' ω c) (L.T l' ω c) := by
          intro l' hWEqBy
          rw [ha l']
          exact signTypeIdentity_8 _ _ _ _ _ (ih' l' hWEqBy).symm
        rw [subEqPow_8 L ω' ω c m hcongInProof_3] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (iffUnfoldMulPow L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink
