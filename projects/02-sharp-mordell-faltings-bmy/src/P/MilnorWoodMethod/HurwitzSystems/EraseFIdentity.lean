import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs
import P.MilnorWoodMethod.HurwitzSystems.ColOrder

open Equiv Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.submoduleMatrix_2.PairwiseLeFinRangePowApplyEqSelfOfTheory

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof

section Parity
variable {d : ℕ}

private def orderDualNumber_3 (p : Fin d) : Order.DualNumberInProof d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem genEqMultiplicative (p i : Fin d) :
    orderDualNumber_3 p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem oneIdentity_421 {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.DualNumberInProof d}
    (hg : g ∈ intermediateFieldGt S) : orderDualNumber_3 p g = 1 := by
  have hle : intermediateFieldGt S ≤ (orderDualNumber_3 p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [genEqMultiplicative, hip]
  exact hle hg

private theorem toFinsetMembership (l : List (Fin d)) : matrixNeNatAbs l ∈ intermediateFieldGt l.toFinset := by
  unfold matrixNeNatAbs
  apply Subgroup.list_prod_mem (K := intermediateFieldGt l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem oneIdentity_316 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : orderDualNumber_3 p (endInProof_2 ε y (matrixNeNatAbs l)) = 1 :=
  oneIdentity_421 (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (matrixNeNatAbs l)).2.2.2.2.2 _ (toFinsetMembership l)).1

private theorem closedUniv_4 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : endInProof_2 ε w (cardLeAdd Finset.univ ^ z) = 1) : ClosedImpl ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : subalgebraMatrixInl ε w (cardLeAdd Finset.univ ^ z) = w := by rw [← arithmeticSubmoduleMatrixEq hW, h, wIdentity_17 hW]
    have h1 := mulIdentity_437 hW ε w (cardLeAdd Finset.univ ^ z) (cardLeAdd Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, oneIdentity_94 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem powIdentity_920 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.DualNumberInProof (d + 2))
    (h : ∀ x, ∃ m : ℤ, endInProof_2 ε x g = endInProof_2 ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, endInProof_2 ε x (g ^ n) = endInProof_2 ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (subalgebraMatrixInl ε x (g ^ n))
    have hd : subalgebraMatrixInl ε x (g ^ n) = subalgebraMatrixInl ε x (δ ^ M) := by
      rw [← arithmeticSubmoduleMatrixEq hW ε x (g ^ n), hM, arithmeticSubmoduleMatrixEq hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, mulIdentity_437 hW, hM, hm, hd, zpow_add, mulIdentity_437 hW ε x (δ ^ M)]

end Paths

theorem eraseFIdentity : CMFieldPropertiesCondition_10 := by
  intro uniformMordellCountSharpEqRoot erase d D V _ _ j ε ε' fIdentity col v hcyc hnc hcol H
  have hW := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  obtain ⟨π, σ, -, -, hclImpl, hvImpl⟩ := erase d D V j ε ε' fIdentity
  have hUnivIdentity_23 : π (cardLeAdd (Finset.univ : Finset (Fin (D + 2)))) = cardLeAdd (Finset.univ : Finset (Fin (d + 2))) := by
    rw [hclImpl]; congr 1; ext; simp
  have hVIdentity : ∀ x g, subalgebraMatrixInl ε' x g = subalgebraMatrixInl ε x (π g) := fun x g => ((hvImpl x).1 g).1.symm
  have hdel : ∀ x g, π (endInProof_2 ε' x g) = endInProof_2 ε x (π g) := fun x g => ((hvImpl x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, endInProof_2 ε' v (cardLeAdd Finset.univ ^ n * cardLeAdd {q | col q ≤ t}) =
        endInProof_2 ε' v (cardLeAdd Finset.univ ^ z) := by
      have h := H n t
      simp only [subalgebraMvPolynomial, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (cardLeAdd Finset.univ ^ n * cardLeAdd {q | col q ≤ t}) =
        cardLeAdd Finset.univ ^ n * cardLeAdd {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, hUnivIdentity_23, hclImpl]; congr 2; ext; simp
    rw [← hπ, ← hdel, hz, hdel, map_zpow, hUnivIdentity_23]
  · by_contra hallImpl
    push Not at hallImpl
    have hColIdentity_10 : π (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2)))) = cardLeAdd {i | col (j i) = col p} := by
      rw [hclImpl]; congr 1; ext; simp
    have hrunImpl : ∀ n t : ℕ, ∃ z : ℤ, endInProof_2 ε' v (cardLeAdd Finset.univ ^ n * cardLeAdd {q | col q < t}) =
        endInProof_2 ε' v (cardLeAdd Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, addEqOne_3, mul_one, zpow_natCast]
      | succ k =>
        have he : (cardLeAdd {q | col q < k + 1} : Order.DualNumberInProof (D + 2)) = cardLeAdd {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [subalgebraMvPolynomial, not_forall, not_not] at h
        rw [he]
        exact h
    have hSumEqZero : ∀ x, ∃ m : ℤ, endInProof_2 ε' x (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2)))) =
        endInProof_2 ε' x (cardLeAdd Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (subalgebraMatrixInl ε' x (cardLeAdd ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : subalgebraMatrixInl ε' v (cardLeAdd Finset.univ ^ n * cardLeAdd ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [mulIdentity_471 hW, hVIdentity v (cardLeAdd Finset.univ ^ n), map_pow, hUnivIdentity_23, hn, ← mulIdentity_471 hW, inv_mul_cancel,
          wIdentity_17 hW]
      obtain ⟨z1Impl, h1⟩ := hrunImpl n (col p)
      obtain ⟨z2Impl, h2⟩ := hrunImpl n (col p + 1)
      rw [colIdentity_7 hcol, ← mul_assoc, mulIdentity_437 hW, hx, h1] at h2
      have hd1Impl : subalgebraMatrixInl ε' v (cardLeAdd Finset.univ ^ z1Impl) = x := by
        rw [← arithmeticSubmoduleMatrixEq hW, ← h1, arithmeticSubmoduleMatrixEq hW, hx]
      refine ⟨z2Impl - z1Impl, mul_left_cancel (h2.trans ?_)⟩
      rw [← hd1Impl, ← mulIdentity_437 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (fIdentity.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2))) = matrixNeNatAbs s * gen p * matrixNeNatAbs t := by
      unfold cardLeAdd
      rw [hst]
      simp [matrixNeNatAbs, List.prod_append, mul_assoc]
    have hparImpl : ∀ y, orderDualNumber_3 p (endInProof_2 ε' y (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if subalgebraMatrixInl ε' y (matrixNeNatAbs s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, mulIdentity_437 hW, mulIdentity_437 hW, map_mul, map_mul, oneIdentity_316 hW ε' hnd.1.1,
        oneIdentity_316 hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : subalgebraMatrixInl ε' y (matrixNeNatAbs s) = u
      · simp [h, Sym2.diag, genEqMultiplicative]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, subalgebraMatrixInl ε' w₀ (matrixNeNatAbs s) = u :=
      ⟨subalgebraMatrixInl ε' u (matrixNeNatAbs s)⁻¹, by rw [← mulIdentity_471 hW, inv_mul_cancel, wIdentity_17 hW]⟩
    obtain ⟨K, hK, hCol_7⟩ := hallImpl w₀
    have hIntermediateFieldNonneg : subalgebraMatrixInl ε w₀ (cardLeAdd {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← arithmeticSubmoduleMatrixEq hW, hCol_7, wIdentity_17 hW]
    classical
    have hretImpl : ∃ n, 0 < n ∧ subalgebraMatrixInl ε' w₀ (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [hVIdentity, map_pow, hColIdentity_10, hIntermediateFieldNonneg]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find hretImpl →
        orderDualNumber_3 p (endInProof_2 ε' w₀ (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, hparImpl]
          simp [hw₀]
        · have hNeInProof : subalgebraMatrixInl ε' (subalgebraMatrixInl ε' w₀ (cardLeAdd ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (matrixNeNatAbs s) ≠ u :=
            fun heq => Nat.find_min hretImpl (show n < Nat.find hretImpl by omega)
              ⟨hpos, (permInProof_3 hW ε' (matrixNeNatAbs s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, mulIdentity_437 hW, map_mul, ih hpos (by omega), hparImpl]
          simp [hNeInProof]
    obtain ⟨hℓ, hHasDerivAtIdentity⟩ := Nat.find_spec hretImpl
    obtain ⟨M, hM⟩ := powIdentity_920 hW ε' _ _ hSumEqZero w₀ (Nat.find hretImpl)
    have hE : endInProof_2 ε w₀ (cardLeAdd {i | col (j i) = col p} ^ Nat.find hretImpl) =
        endInProof_2 ε w₀ (cardLeAdd Finset.univ ^ M) := by
      rw [← hColIdentity_10, ← map_pow, ← hdel, hM, hdel, map_zpow, hUnivIdentity_23]
    have hSubmoduleIdentity_3 : subalgebraMatrixInl ε w₀ (cardLeAdd {i | col (j i) = col p} ^ Nat.find hretImpl) = w₀ := by
      rw [← hColIdentity_10, ← map_pow, ← hVIdentity, hHasDerivAtIdentity]
    have hdU : subalgebraMatrixInl ε w₀ (cardLeAdd Finset.univ ^ M) = w₀ := by
      rw [← arithmeticSubmoduleMatrixEq hW, ← hE, arithmeticSubmoduleMatrixEq hW, hSubmoduleIdentity_3]
    have lieInProof_141 : endInProof_2 ε w₀ (cardLeAdd Finset.univ ^ (M * K)) = 1 := by
      calc endInProof_2 ε w₀ (cardLeAdd Finset.univ ^ (M * K)) = endInProof_2 ε w₀ ((cardLeAdd Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = endInProof_2 ε w₀ (cardLeAdd {i | col (j i) = col p} ^ Nat.find hretImpl) ^ K := by
            rw [powIdentity_175 hW ε _ w₀ hdU, hE]
        _ = endInProof_2 ε w₀ ((cardLeAdd {i | col (j i) = col p} ^ K) ^ Nat.find hretImpl) := by
            rw [← powIdentity_175 hW ε _ w₀ hSubmoduleIdentity_3, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [powIdentity_175 hW ε _ w₀ hIntermediateFieldNonneg, hCol_7, one_pow]
    have hM0Impl : M = 0 := by
      by_contra hM0Impl
      exact notClosedUniv hW ⟨fun i => (fIdentity.1 i).2, hcyc⟩ hnc w₀
        (closedUniv_4 hW ε w₀ (mul_ne_zero hM0Impl (by exact_mod_cast hK.ne')) lieInProof_141)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, hM0Impl, zpow_zero, oneIdentity_94 hW, map_one] at h1
    exact absurd h1 (by decide)

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
