module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.EntropyEstimates.ScaleWindowEstimates.UnivFilter2
public import P.EntropyEstimates.ScaleWindowEstimates.AddLePow2
public import P.EntropyEstimates.ScaleWindowEstimates.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RevPermNonemptyOfSumNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

open ArtinLSeries.RevInjImageUnivOfSurjectiveTheory

section CoprimeCardCondition

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem errMatrix {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} (hB : IsUniformLocal B) {K : ℝ} (hK : 0 < K)
    (hF : UnivFilterCondition_2 K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, ZModCondition_2 τ' (E' α) (lieLeNorm fun o => existsEquivPerm b (B o) α)) →
        dist (w.A.reduceFiltration P (boxSum Finset.univ fun α : matrixInProof_2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => existsEquivPerm b (B o) α)))
          (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.coneImpl P sc.n a (E' α)) ≤ err)
    (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (hE : SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.reduceFiltration P ((famInProof_7 (κ := κ) J (some b)).Y B))
        ((w.core P).evalEqZero_2 (boxSum Finset.univ fun k : Fin κ =>
          coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (boxSum Finset.univ fun k : Fin κ =>
          coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).firstMoment = 0 := by
  classical
  have hInfinitePlaceIdentity : IsUniformLocal fun o α =>
      existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    ExportDependsOnTheory.submoduleIndep hE.1 (Equiv.ofBijective _ (bijectiveInProof (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have submoduleZMod_124 : ∀ α : matrixInProof_2 κ m, ZModCondition_2 τ' (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (lieLeNorm fun o => existsEquivPerm b (B o) α) := fun α =>
    ⟨(iffCardSubmoduleIndep.1 hInfinitePlaceIdentity).1 α, (neZeroMatrix hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ submoduleZMod_124
  obtain ⟨𝒦, hOfApply_2, hmem, hIn⟩ := sysMemMatrixCondition (w := w) h7 (J 0).of_applyInProof hInfinitePlaceIdentity
  have hidImpl := coreSys h7 (J 0).of_applyInProof b E hInfinitePlaceIdentity hOfApply_2 hmem
  have hcone : (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.coneImpl P sc.n a
      (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).evalEqZero_2 (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        spanRange (w.sys P h7) sc.n a
          (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.spanIdentity_10]
    refine spanIdentity fun α _ => ?_
    rw [Core.isometryDistEqEq]
    simp only [PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [hidImpl, ← hcone]
    exact hd
  · rw [hidImpl]
    exact IsPolarToInvariants.eNNRealLeBall (hIn _ (hOfApply_2.spanMembership fun α _ => hOfApply_2.smul _ _ (hmem α)))

private theorem errMatrix_2 {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, ZModCondition_2 τ' (E' α) (lieLeNorm fun o => matrixZMod_12 (B o) α)) →
        dist (w.A.reduceFiltration P (boxSum Finset.univ fun α : matrixInProof_2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => matrixZMod_12 (B o) α)))
          (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.coneImpl P sc.n a (E' α)) ≤ err)
    (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (hE : SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.reduceFiltration P ((famInProof_7 (κ := κ) J none).Y B))
        ((w.core P).evalEqZero_2 (boxSum Finset.univ fun k : Fin κ =>
          coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (boxSum Finset.univ fun k : Fin κ =>
          coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).firstMoment = 0 := by
  classical
  set σ : matrixInProof_2 κ m ≃ matrixInProof_2 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have hInfinitePlaceIdentity : IsUniformLocal fun o (α : matrixInProof_2 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := ExportDependsOnTheory.submoduleIndep hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have squarefreeInProof_10 : ∀ α, IsUniformLocal (E α) := fun α => (iffCardSubmoduleIndep.1 hE.1).1 α
  have submoduleZMod_124 : ∀ α : matrixInProof_2 κ m, ZModCondition_2 τ' (E (α.1, Fin.rev α.2)) (lieLeNorm fun o => matrixZMod_12 (B o) α) := fun α =>
    ⟨squarefreeInProof_10 _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ submoduleZMod_124
  obtain ⟨𝒦, hOfApply_2, hmem, hIn⟩ := sysMemMatrixCondition (w := w) h7 (J 0).of_applyInProof hInfinitePlaceIdentity
  have hidImpl := spanIdentity_134 h7 (J 0).of_applyInProof E squarefreeInProof_10 hOfApply_2 hmem
  have hcone : (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.coneImpl P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).evalEqZero_2 (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        spanRange (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.spanIdentity_10]
    refine spanIdentity fun α _ => ?_
    rw [Core.isometryDistEqEq]
    simp only [PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [hidImpl, ← hcone]
    exact hd
  · rw [hidImpl]
    exact IsPolarToInvariants.eNNRealLeBall (hIn _ (hOfApply_2.spanMembership fun α _ => hOfApply_2.smul _ _ (hmem α)))

end CoprimeCardCondition

private theorem oneBound_40 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num)
  have h1 := (sc.existsComputableEffectiveCase P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
  linarith


theorem existsNeZeroLog_9 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q), IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
        SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.reduceFiltration P ((famInProof_7 (κ := κ) J (mulEqZero v)).Y B))
            ((w.core P).evalEqZero_2 (boxSum Finset.univ fun k : Fin κ =>
              coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (mulEqZero v))) ≤ ResidueFamilyEstimates.oneInProof sc 2 ∧
          (boxSum Finset.univ fun k : Fin κ =>
              coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (mulEqZero v)).firstMoment = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowLeT κ m hm1 hMBound_6 hLe_51 Q _ hF _ a J B hB
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  have hE2Nonneg : sc.e ≤ (sc.T ^ 20)⁻¹ := hMaxEqBy_2.logBound.1.1
  have hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ := hMaxEqBy_2.logBound.1.2
  have inlInProof_57 := sc.valuePos_2
  have filterInProof_54 := g.hValuePos
  have hPowBound_3 : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans hPowLeT
  have hMulLeT : (m : ℝ) ≤ sc.T := hMBound_6.trans hPowBound_3
  have hMulLeOne_3 : (κ : ℝ) ≤ sc.T := hLe_51.trans hPowBound_3
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by simp [matrixInProof_2]
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul hMulLeOne_3 this (by positivity) hT0Impl.le
    nlinarith
  have hPowBound_4 : (Fintype.card (matrixInProof_2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
    nlinarith
  have realInProof_59 : (m : ℝ) ≤ sc.G := hMulLeT.trans hIndepGt
  have hPowEqLeTrans_4 : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hme : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul hMulLeT hE2Nonneg he0.le hT0Impl.le).trans hPowEqLeTrans_4
  have hltInProof_2 := addLePow_62 hT he0.le hE2Nonneg inlInProof_57.le sc.hPowBound_2 hMulLeT
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with matrixInProof_983
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [matrixInProof_983]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with hLogIdentity_4
  have hK0 : 0 < K := by positivity
  have hAddBound_30 : sc.τ ≤ 1 := by linarith
  have hIsCompactEqIsCompactBiUnion : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ filterInProof_54 inlInProof_57).1 hArithmeticActionMemSubmodule
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ inlInProof_57).2 hAddBound_30
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right filterInProof_54.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 inlInProof_57).2 (by linarith)
  have hY := oneBound_40 sc
  have hScEqBy_3 : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have hAddEqBy_157 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := hScEqBy_3 i
    nlinarith
  have hwt : ∀ α : matrixInProof_2 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have hXc : ∀ b : ℤ, ∀ α : matrixInProof_2 κ m, IsUniformLocal fun o => existsEquivPerm b (B o) α := fun b α =>
    (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleIndep hB (Equiv.ofBijective _ (bijectiveInProof (κ := κ) (Q := Q) b)))).1 α
  have hAlgebraMapIdentity_10 : ∀ α : matrixInProof_2 κ m, IsUniformLocal fun o => matrixZMod_12 (B o) α := fun α =>
    (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleIndep hB (Equiv.ofBijective _ (bijectiveMatrixZMod (κ := κ) (Q := Q))))).1 α
  have M0 := isUnitIdentity_3 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => existsEquivPerm (-1) (B o) α)
    (hXc (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hPowBound_4 realInProof_59 hme
  have M1Impl := isUnitIdentity_3 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => existsEquivPerm (-2) (B o) α)
    (hXc (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hPowBound_4 realInProof_59 hme
  have M2 := isUnitIdentity_3 (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => matrixZMod_12 (B o) α) hAlgebraMapIdentity_10 (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hPowBound_4 realInProof_59 hme
  have hsh : ((Fintype.card (matrixInProof_2 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have memComplSingletonIff_4 : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (matrixInProof_2 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) hE2Nonneg he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hk0Impl : 0 ≤ toFunToLex (2 * τ') sc.T := Real.sqrt_nonneg _
  have hErrBound := addLePow_79 hT he0.le hE2Nonneg hN2 hm0 hMulLeT hk0Impl (powBoundInProof_470 hT)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M0 M1Impl) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := errMatrix (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) hAddEqBy_157 h0 E hE
    exact ⟨h.1.trans hErrBound, h.2⟩
  · have h := errMatrix (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) hAddEqBy_157 h1 E hE
    exact ⟨h.1.trans hErrBound, h.2⟩
  · have h := errMatrix_2 (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans hErrBound, h.2⟩

end ArtinLSeries.Filter.RevPermNonemptyOfSumNeZeroTheory
