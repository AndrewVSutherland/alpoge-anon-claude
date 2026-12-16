module

public import P.Framework.DyadicCycleBound.SumProductFormulas.Submodule2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
variable {R X Λ C T matrixSubmodule_2 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matrixSubmodule_2] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → submoduleInProof_6 l) → submoduleInProof_3}

lemma submoduleGt_87 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    submoduleInProof_4 s fun κ (_ : Unit) => g (st v i κ) :=
  (DecCardCondition.selImpl (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma submoduleGt_55 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → submoduleInProof_6 l) → submoduleInProof_3) → Option Λ)
    (g : ((Λ → submoduleInProof_6 l) → submoduleInProof_3) → Option (Option (Option T)) → F) :
    submoduleInProof_4 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (DecCardCondition.selImpl (hopImpl v c) (hst v) sl g).le hs fun _ => rfl

lemma submoduleGt_61 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    submoduleInProof_4 s fun κ (_ : Unit) => adjoinEqTop (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun w _ => adjoinEqTop (w ≠ 1)
  · exact submoduleGt_87 hst hs v i fun o => adjoinEqTop (o ≠ none)
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun _ _ => adjoinEqTop ((none : Option T) ≠ none)
  · exact submoduleGt_87 hst hs v i fun o => adjoinEqTop (o.join ≠ none)

lemma submoduleGtElim_5 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (valuationBound_5 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : CoeffConstantZeroCondition cardFactorial l (a + 1) J ⊕ U) :
    submoduleInProof_4 s fun κ (_ : Unit) =>
      Sum.elim (cardFactorial_9 e cd (st v · κ) (op v · κ) cl j) (valuationBound_5 (integrableOnGtNorm (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun w _ => cardFactorial_11 e cd w k
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun w _ => elimIdentityInjective_2 e cd w p
  · exact submoduleGt_55 hst hopImpl hs v c (fun w => elimIdentityInjective e cd w p.1)
      fun w o => cl (if o = some none then none else elimIdentityInjective e cd w p.1) p.2
  · exact submoduleGt_55 hst hopImpl hs v c (fun _ => none) fun _ _ => valuationBound_5 none u
  iterate 2 exact submoduleGt_87 hst hs v i fun _ => 0
  · exact submoduleGt_87 hst hs v i fun _ => cl (some i) p.2
  · exact submoduleGt_87 hst hs v i fun o => valuationBound_5 o.join u

lemma cardLePow_33 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card matrixSubmodule_2 * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card S + card U ≤ q) :
    card ((Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (matrixSubmodule_2 × ((lstCardFactorial_2 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ lstCardFactorial J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have hZModIdentity_9 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hJImpl : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (lstCardFactorial_2 J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (lstCardFactorial J M) ≤ card (lstCardFactorial_2 J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : lstCardFactorial_2 J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans hZModIdentity_9.le)
  have hWP : card matrixSubmodule_2 * card (lstCardFactorial_2 J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card matrixSubmodule_2) hP, Nat.mul_le_mul h3 hJImpl]
  have : card matrixSubmodule_2 * card (lstCardFactorial J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card matrixSubmodule_2) hS, Nat.mul_le_mul_right q hWP]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) = card matrixSubmodule_2 * card (lstCardFactorial_2 J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card matrixSubmodule_2), ← mul_assoc (card matrixSubmodule_2), ← mul_assoc (card matrixSubmodule_2)]
  nb

lemma submoduleGtElim_4 (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c))
    (hJImpl : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {valuationBound_5 : Option T → U → F} (hd : valuationBound_5 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card matrixSubmodule_2 * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6Impl : card (CoeffConstantZeroCondition cardFactorial l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    submoduleInProof_4 (N * q ^ 1020) fun κ (y : matrixSubmodule_2 × (Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × U)) =>
      y.2.elim (elimCanonicalHeights e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => valuationBound_5 (bindCanonicalHeights γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hMapDivIdentity_2 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hZModIdentity_9 : 2 ^ J = 2 * 2 ^ m := by rw [hJImpl, pow_succ, mul_comm]
  have hmqImpl : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul hmqImpl.le hmqImpl.le, Nat.mul_le_mul_right (q * q) h8Impl])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hEquivFinIff := submoduleGtEquivFin (q := q ^ 10) _ _ (submoduleGt_61 hst hopImpl hs) (submoduleGtElim_5 e cd hst hopImpl hs cl valuationBound_5)
    (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) hγ (by simp; omega) (fun j => by simpa using (Nat.mul_le_mul_left _
                                                                (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans hMapDivIdentity_2) (by rw [Fintype.card_sum]; omega) (h7.trans hMapDivIdentity_2) (h8Impl.trans hMapDivIdentity_2) h9Impl h10Impl
  let r : matrixSubmodule_2 × (Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × U) →
      (Σ j, MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M j) × Bool × Fin (2 ^ J * γ + 1) × (CoeffConstantZeroCondition cardFactorial l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (submoduleInProof_4.comp hEquivFinIff (submoduleInProof_4.submoduleCard_2 fun y => submoduleInProof_4.submoduleGt_11 (κ := Unit) (fun _ => r y) fun w => w ())).le
    (cardLePow_33 hγ h3 h5 h6Impl) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, elimCanonicalHeights, bindCanonicalHeights, equivFinMatrixSubmodule, Sum.elim_inl, Sum.elim_inr, ofNatEqS hγ _ true] <;>
    cases equivFinInProof_2 γ (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ)) (MatrixSubmoduleArithmeticAction matrixSubmodule_2 J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases canonicalHeights_9 (arithmeticActionMatrixSubmodule (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
