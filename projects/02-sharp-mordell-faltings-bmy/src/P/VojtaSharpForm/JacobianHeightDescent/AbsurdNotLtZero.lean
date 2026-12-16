module
public import P.VojtaSharpForm.JacobianHeightDescent.GermDerivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives

namespace DerivationConditionSubmodule

lemma germInProof_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : ComputableFactorialCondition x V U G) : ComputableFactorialCondition x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma dimBound_8 {a b : ℕ} (k : ℕ) (h : a ≤ b) : dimInProof a k ≤ dimInProof b k :=
  Nat.pow_le_pow_left (by omega) k

lemma lamNonneg_5 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.DisjointSubgroupEquivCondition a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma hLInProof (updateInProof_19 : CharZeroGermCondition) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.DisjointSubgroupEquivCondition a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.DisjointSubgroupEquivCondition a₁ X L₁ L₁' J :=
  (((updateInProof_19 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma hcardMono (updateInProof_19 : CharZeroGermCondition) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (hJImpl : 0 ≤ J) (h : 𝒢.LinearIndependentRowCondition a X L J f v u) :
    𝒢.LinearIndependentRowCondition a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨hviImpl, hVrEqExp⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.CoeffEvalCondition X L g → 𝒢.CoeffEvalCondition X L₂ g := fun g hg => (updateInProof_19 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨hviImpl, fun b i => mono _ (hVrEqExp b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJImpl

lemma elimInProof_152 (matrixCondition_92 : MatrixCondition_19) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.GermCondition_3 f v u G) : 𝒢.GermCondition_3 (Sum.elim f f') v u G :=
  matrixCondition_92.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f)
    (𝒢.mvPolynomialIffEval v (Sum.elim f f')) (𝒢.mvPolynomialIffEval u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma linearIndependentElim_3 {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f).row) : LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma powLeMin_3 {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (hJImpl : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hJImpl (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hminImpl : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma mulLePow_102 (n k : ℕ) {J : ℝ} (hJImpl : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hJImpl (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end DerivationConditionSubmodule

open DerivationConditionSubmodule in
theorem absurdNotLtZero : DerivationConditionSubmodule := by
  intro matrixCondition_92 updateInProof_19 skelInProof_3 germInProof_21 coreInProof_101 germInProof_22 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka hTypeInProof_9 hDerivationEqBy hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have hJImpl : 0 ≤ J := lamNonneg_5 hTypeInProof_9
  have hs : 𝒢.s ≤ a := hTypeInProof_9.1
  have hL0Impl : 0 < L := hTypeInProof_9.2.2.1
  have hX : 1 ≤ X := by have := hTypeInProof_9.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := logInProof_15 n b ^ 4
  have hLeRflIdentity_4 : a ≤ a' := (skelInProof_3.1 n n a a le_rfl le_rfl).1
  have algebraMapInProof_182 : a' ≤ b := (skelInProof_3.1 n n a' a' le_rfl le_rfl).1
  have hLeRflIdentity_11 : up r a ≤ a' := (skelInProof_3.1 r n a a hrn le_rfl).2.1
  have hLeRflIdentity_48 : up r a' ≤ b := (skelInProof_3.1 r n a' a' hrn le_rfl).2.1
  have hbSImpl : b ≤ S := (skelInProof_3.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : logInProof_15 r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (skelInProof_3.1 r n a' b hrn algebraMapInProof_182).2.2.2.1 4
  have hmpos : 0 < finInf n b := (skelInProof_3.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have hGerm_2 : a' ≤ S := algebraMapInProof_182.trans hbSImpl
  set L₁ := S * L with hL₁
  set L₂ := L₁ + dimInProof a' 7 with hL₂
  have hLeMulOfPosRightIdentity_3 : S ≤ L₁ := Nat.le_mul_of_pos_right S hL0Impl
  have hLeAddRightIdentity_3 : S ≤ L₂ := hLeMulOfPosRightIdentity_3.trans (Nat.le_add_right _ _)
  have hValueNonneg_118 : 0 < L₁ := by omega
  have hLogEqLogNonneg_86 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := dimInProof S 13 * finInf n b with hY
  set A := dimInProof b 10 * finInf n b with hA
  have hmult : finInf (n + 1) a = Y ^ (2 * n + 6) := rfl
  have hLogNonneg_2 : ∀ j, dimInProof S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hDimEqDimBound_5 : dimInProof b 10 ≤ c ^ 10 := (dimBound_8 10 hbSImpl).trans (hLogNonneg_2 10).le
  have hDimEqDimBound_4 : dimInProof a' 7 ≤ c ^ 7 := (dimBound_8 7 hGerm_2).trans (hLogNonneg_2 7).le
  have hmAImpl : finInf n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * finInf n b := by rw [hY, hLogNonneg_2]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have hHahnSeriesIdentity : 1 ≤ c ^ 13 * finInf n b := Nat.mul_pos (Nat.pow_pos hc1) hmpos
  have hFinInfIdentity_2 : c ^ 8 ≤ c ^ 13 * finInf n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hmpos)
  have hMatrixEqRhs : dimInProof b 10 * finInf n b ≤ c ^ 13 * finInf n b :=
    Nat.mul_le_mul_right _ (hDimEqDimBound_5.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have hPowEqBy_762 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : dimInProof a' 7 ≤ c ^ 7 * L := hDimEqDimBound_4.trans (Nat.le_mul_of_pos_right _ hL0Impl)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have hAevalIdentity_19 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * finInf n b) ^ j * L ≤ finInf (n + 1) a * L := fun j hj => by
    rw [hmult]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hHahnSeriesIdentity hj)
  have hDimEqBy_12 : 𝒢.DisjointSubgroupEquivCondition a' X L₁ (L₁ + dimInProof a' 7) J := by
    refine hLInProof updateInProof_19 hTypeInProof_9 (hs.trans hLeRflIdentity_4) (hGerm_2.trans hLeMulOfPosRightIdentity_3) hValueNonneg_118 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := hPowEqBy_762
      _ ≤ (c ^ 13 * finInf n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact hFinInfIdentity_2)
      _ ≤ _ := hAevalIdentity_19 1 (by omega)
  have hGerm_4 : 𝒢.LinearIndependentRowCondition a X L₁ J f v u :=
    hcardMono updateInProof_19 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX hJImpl hDerivationEqBy
  rcases germInProof_21 𝒢 a a' k X L₁ r J ι β f v u hk hka hLeRflIdentity_11 hDimEqBy_12 hGerm_4 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', primeCharP, modMonomialInProof⟩ := hSA
    have hElimEqBy_7 : 𝒢.LinearIndependentRowCondition a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := hcardMono (L₂ := L₂) updateInProof_19 hLeRflIdentity_4 (by omega) hX hJImpl hGerm_4
      exact ⟨primeCharP, linearIndependentElim_3 f f' hli, hbasis, hinv⟩
    have hDimEqBy_8 : 𝒢.DisjointSubgroupEquivCondition b X L₂ ((dimInProof b 10 * finInf n b) ^ (2 * r + 3) * L₂) J := by
      refine hLInProof updateInProof_19 hTypeInProof_9 (hs.trans (hLeRflIdentity_4.trans algebraMapInProof_182)) (hbSImpl.trans hLeAddRightIdentity_3) hLogEqLogNonneg_86 ?_
      calc (dimInProof b 10 * finInf n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * finInf n b) ^ (2 * r + 3) * ((c ^ 13 * finInf n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hMatrixEqRhs _) (hPowEqBy_762.trans (Nat.mul_le_mul_right _ hFinInfIdentity_2))
        _ = (c ^ 13 * finInf n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := hAevalIdentity_19 _ (by omega)
    have hG0Impl : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) hJImpl) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self hJImpl (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', hFHr, hInlEqBy_4, hQ'⟩ :=
      germInProof_22 𝒢 a' b k (dimInProof b 10 * finInf n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans hLeRflIdentity_4) hLeRflIdentity_48 (Nat.le_mul_of_pos_right _ hmpos) hDimEqBy_8 hElimEqBy_7 hG0Impl
        (elimInProof_152 matrixCondition_92 f f' v u hQ) hΛ (by rwa [neg_neg])
    have hFinInfIdentity : 𝒢'.DisjointSubgroupEquivCondition b X' L' (finInf n b * L') J :=
      hLInProof updateInProof_19 hFHr hFHr.1 hFHr.2.1 hFHr.2.2.1 (Nat.mul_le_mul_right _ hmAImpl)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (hLeRflIdentity_4.trans algebraMapInProof_182))
      hFinInfIdentity hInlEqBy_4 (germInProof_3 (powLeMin_3 hrn hJImpl) hQ')
  ·
    rw [← hL₂] at hAlg
    have hDimEqBy_11 : 𝒢.DisjointSubgroupEquivCondition S X L₂ (dimInProof S 11 * L₂) J := by
      refine hLInProof updateInProof_19 hTypeInProof_9 (hs.trans (hLeRflIdentity_4.trans hGerm_2)) hLeAddRightIdentity_3 hLogEqLogNonneg_86 ?_
      calc dimInProof S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (hLogNonneg_2 11)) hPowEqBy_762
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * finInf n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ hmpos) 2)
        _ ≤ _ := hAevalIdentity_19 2 (by omega)
    exact coreInProof_101 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans hLeRflIdentity_4) hsym hDimEqBy_11
      (hcardMono (L₂ := L₂) updateInProof_19 hLeRflIdentity_4 (by omega) hX hJImpl hGerm_4) hAlg
      (germInProof_3 (mulLePow_102 (n + 1) k hJImpl) hQ)

end Arithmetic.V.SharpForm
