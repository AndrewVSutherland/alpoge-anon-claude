module
public import P.Framework.DyadicCycleBound.SparseCompaction.IsSaturated

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma idealMvPowerSeries.cardGtSum_4 (h : idealMvPowerSeries M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    idealMvPowerSeries (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  have hf : ∀ j n β, f j n β < 2 ^ (w + 1) := fun j n β =>
    (Finset.single_le_sum (f := fun j' => f j' n β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
      (hw n fun _ => β)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuationLeOne (w + 1) (∑ j, f j (ν ω) fun b => ω (r j b)), normedFieldEqNorm,
    by simp, fun ω => (kIdentity (hw _ _)).symm, ?_⟩
  have hμ' : submoduleInProof_4 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (.inl i) := by
    have := submoduleGt_5 hμ (Sum.map (Sum.inl : R → R ⊕ Fin (w + 1)) id)
    exact this
  have : Nonempty (((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1)) := ⟨.inl (.inl (.inr 0))⟩
  have hj : ∀ j, submoduleInProof_14 (8 * 2 ^ card (B ⊕ I ⊕ Fin (w + 1))) fun z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F =>
      adjoinEqTop (normedFieldEqNorm (fun t => z (.inr (j, t))) =
        f j (dec fun i => z (.inl (.inr i))) fun b => z (.inl (.inl (.inl (r j b))))) := fun j =>
    submoduleCard_3 (g := fun (z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) =>
        Sum.elim (fun b => z (.inl (.inl (.inl (r j b)))))
        (Sum.elim (fun i => z (.inl (.inr i))) fun t => z (.inr (j, t))))
      (by rintro (b | i | t) <;> exact ⟨_, id, fun _ => rfl⟩)
      (fun v => adjoinEqTop (normedFieldEqNorm (fun t => v (.inr (.inr t))) = f j (dec fun i => v (.inr (.inl i))) fun b => v (.inl b)))
  have hsum := submoduleGt_3 (submoduleGt hj) (submoduleGtSum (J := ι) (w := w + 1)
    (a := fun z j t => z (.inr (j, t))) (o := fun z k => z (.inl (.inl (.inr k))))
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) fun _ => ⟨_, id, fun _ => rfl⟩)
  have hq := submoduleGt_6 hsum
    (q := fun y => normedFieldEqNorm (fun k => y (.inl (.inr k))) =
      ∑ j, f j (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r j b))))
    (fun y a => valuationLeOne (w + 1) (f a.1 (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r a.1 b)))) a.2) (by
      intro y a
      simp only [Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun ⟨j, t⟩ => congrFun (aIdentity_2 (h1 j)) t, ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => h1 j
      · rintro ⟨rfl, h2⟩
        refine ⟨fun j => by dsimp only; exact kIdentity (hf _ _ _), ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => by dsimp only; exact (kIdentity (hf _ _ _)).symm)
  have hallImpl := submoduleInProof_4.use hμ' hq
  refine submoduleInProof_27 (submoduleInProof_40 hallImpl fun x => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact congrArg adjoinEqTop (propext ⟨fun h => by rw [h, kIdentity (hw _ _)], aIdentity_2⟩)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hM1 : 1 ≤ M := Nat.one_le_two_pow.trans hI
    have hP : M ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc M = 1 * M * 1 := by ring
        _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
    have hQ : 2 ^ (w + 1) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc 2 ^ (w + 1) = 1 * 1 * 2 ^ (w + 1) := by ring
        _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
    have h1 : card I ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self).le.trans (hI.trans hP)
    have h2 : w + 2 ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self (n := w + 1)).trans_le hQ
    have h3 : 2 ^ (card B + (card I + (w + 1))) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      rw [pow_add, pow_add, ← mul_assoc]; gcongr
    nlinarith

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z}

lemma MonoCondition.cardGt_12 (h : MonoCondition Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : subringInProof_5 z c' ι) :
    MonoCondition Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  have hz2 : 2 ≤ z := hz.out
  set w := Nat.log 2 (z ^ c') with algebraMapInProof_188
  have hzcImpl : 0 < z ^ c' := by positivity
  have hlt : z ^ c' < 2 ^ (w + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hOneStrictBound_8 : 2 ^ (w + 1) ≤ z ^ (c' + 1) := by
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 hzcImpl.ne') hz2
  have hι' : card ι ≤ z ^ c' := hι
  have hOneLeInvIdentity : card ι + 1 ≤ z ^ (c' + 1) := by omega
  have hw : ∀ n (b : ι → B → F), ∑ j, (if p j n (b j) then 1 else 0) < 2 ^ (w + 1) := by
    intro n b
    rw [← Finset.card_filter]
    exact ((card_filter_le _ _).trans (by simpa using hι')).trans_lt hlt
  have key := idealMvPowerSeries.cardGtSum_4 h r (fun j n β => if p j n β then 1 else 0) w hw
  simp only [← Finset.card_filter] at key
  refine key.mono (hOneStrictBound_8.trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz2 _
  have hPowEqLeTrans_16 : 400 ≤ z ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left hz2 9)
  have hb : 400 * (card ι + 1) * (2 ^ card B * z ^ (c + 2)) * 2 ^ (w + 1) ≤
      Γ.logHeightLeFinrank_2 (2 * c' + card B + c + 13) := by
    refine le_trans ?_ powBoundInProof_79
    calc _ ≤ z ^ 9 * z ^ (c' + 1) * (z ^ card B * z ^ (c + 2)) * z ^ (c' + 1) := by gcongr
      _ = z ^ (2 * c' + card B + c + 13) := by ring
  exact (addBound_80 le_rfl hb).trans (powBoundLe (by omega))

lemma MonoCondition.cardGt_9 (r : B → R) : MonoCondition Γ (card B * 414 + 412) fun ω b => ω (r b) := by
  exact MonoCondition.productSubmodules fun b => MonoCondition.subInProof_8 (Γ := Γ) (r b)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
