module
public import P.ThetaIntegralModels.SiegelModularForms.BoundedDegree
public import P.ThetaIntegralModels.SiegelModularForms.SumProductHasSumFintype
public import P.ThetaIntegralModels.SiegelModularForms.FinsuppEquivFunOnFinite
public import P.ThetaIntegralModels.SiegelModularForms.CardDistinct
public import P.ThetaIntegralModels.SiegelModularForms.SiegelAct
public import P.ThetaIntegralModels.SiegelModularForms.EquivPerm

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem cardIdentity_20 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = evalSubmoduleSubfield g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, evalSubmoduleSubfield]

private theorem succPowSucc_10 {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (e : ℕ) :
    MatrixOpensCondition (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using algebraMapSubalgebraOpens_2 (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem sumMemProd_7 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → subalgebraOpens g)
    (hF : ∀ i ∈ s, MatrixOpensCondition (d i) (F i)) : MatrixOpensCondition (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraMapSubalgebraOpens_2 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem cardInProof_107 (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → subalgebraOpens g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (matInProof_7 : ∀ i, LeRflToNatCondition M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    LeRflToNatCondition M W (2 ^ (evalSubmoduleSubfield g * Fintype.card ι) * (2 ^ evalSubmoduleSubfield g * H) ^ W)
      ((E + evalSubmoduleSubfield g) * W + evalSubmoduleSubfield g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := sumMemCard_2 hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (arithmeticAbelianHeights g) * H) ^ e i) (fun i => (E + Fintype.card (arithmeticAbelianHeights g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (matInProof_7 i).pow hM (e i)
  rw [hwe, cardIdentity_20] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem haveINeZero_8 (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (EquivPermCarrier_2 g M) = factorialInProof_90 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [EquivPermCarrier_2, CharZeroDerivationRankGermData, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, factorialInProof_90]
  ring_nf

theorem pNeTotalDegree_2 (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → subalgebraOpens g)
    (Y : EquivPermCarrier_2 g M → ι → subalgebraOpens g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : evalSubmoduleSubfield g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition (w i) (X i))
    (hY : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (i : ι), Γ.preimageImpl (Y Γ.equivPerm_13 i) = X i)
    (matInProof_7 : ∀ κ i, LeRflToNatCondition M (w i) H E (Y κ i)) (hvan : SubalgebraOpensPreimageCondition g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ factorialInProof_65 g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ackGt_3 g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = factorialInProof_80 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = factorialInProof_65 g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = factorialInProof_89 g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (factorialInProof_90 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ evalSubmoduleSubfield g := by
    rw [hS, factorialInProof_80]
    ring
  have hkeyImpl : 0 < factorialInProof_90 g M := by
    unfold factorialInProof_90
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have hSPos : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (evalSubmoduleSubfield g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul hkeyImpl this]
  have hBallMembership_2 : W = r * k * (S - 1) := by rw [hW, hS, factorialInProof_65]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [hBallMembership_2, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := finsuppEquivFunOnFinite_7 w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => sumEqW hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => sumLeW (fun i => (hw i).1) hi₀ hsum a
  have hmonImpl : ∀ κ a, LeRflToNatCondition M W (2 ^ (evalSubmoduleSubfield g * r) * (2 ^ evalSubmoduleSubfield g * H) ^ W)
      ((E + evalSubmoduleSubfield g) * W + evalSubmoduleSubfield g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact cardInProof_107 hM (Y κ) w (fun i => e a i) hH (matInProof_7 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (hmonImpl κ a).2.2 m
  let dec : (arithmeticAbelianHeights g → Fin (2 * T + 1)) → arithmeticAbelianHeights g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (EquivPermCarrier_2 g M × (arithmeticAbelianHeights g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if leRfl_4 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have hMatEqBy : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with htrImpl
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have subIff_4 : (leRfl_4 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, factorialInProof_89, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left subIff_4 _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel hSPos]
  have hrows : 2 * Fintype.card (EquivPermCarrier_2 g M × (arithmeticAbelianHeights g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (EquivPermCarrier_2 g M), haveINeZero_8 hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, cardIdentity_20, hT, hBallMembership_2, hS']
    have h := powBoundInProof_772 (evalSubmoduleSubfield g) r k C (factorialInProof_90 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (factorialInProof_90 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (factorialInProof_90 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ evalSubmoduleSubfield g - 1) + 1)) + 1) ^ evalSubmoduleSubfield g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.cardDistinct_4 Mat A hMatEqBy hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have hInjectiveEqEquivFin_2 : Function.Injective e := injectiveInProof_117 w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, hInjectiveEqEquivFin_2.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have hComapAlgebraMap : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hInjectiveEqEquivFin_2 h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = ackGt_3 g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, ackGt_3, ← hS, ← hA, mul_assoc]
  ·
    have hByIdentity_34 : ∀ a, ∏ i, X i ^ e a i ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := sumMemProd_7 Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => succPowSucc_10 (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [hComapAlgebraMap]
    refine hvan W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (hByIdentity_34 a)))
      fun Γ G _ hG m hm => ?_
    have hpullImpl : Γ.preimageImpl (∑ a, (c a : ℂ) • ∏ i, Y Γ.equivPerm_13 i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.injectivePreimage (hG.trans hpullImpl.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : LeRflCondition m
    · have hMulLeT : leRfl_4 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have prodMulDistribHprod : ∀ p, |m p| ≤ (T : ℤ) := tBound_7 hadm hMulLeT
      let i : arithmeticAbelianHeights g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (prodMulDistribHprod p); omega⟩
      have hdec : dec i = m := funext fun p => by
        have := abs_le.1 (prodMulDistribHprod p)
        simp only [dec, i]
        omega
      have mulLeAdd : ∀ j, ∑ a, wt Γ.equivPerm_13 a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.equivPerm_13, i, j)
        simp only [mulVec, dotProduct, Mat, hdec, hMulLeT, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.equivPerm_13 a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * expInProof_7 M ^ (j : ℕ)) (mulLeAdd j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(hmonImpl Γ.equivPerm_13 a).1.valueEqZero_202 hM W hadm, mul_zero]

end Arithmetic.AbelianHeights.SpecialLinearGroupData
