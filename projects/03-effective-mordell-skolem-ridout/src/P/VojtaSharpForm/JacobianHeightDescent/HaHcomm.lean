module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private lemma bNonneg {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : MatrixLinearIndependentCondition_6 W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold logHeightSubmatrix; exact logHeight_nonneg _) hB

private lemma arithmeticInProof_361 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : MatrixLinearIndependentCondition_6 W b) (hb : b ≤ b') : MatrixLinearIndependentCondition_6 W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma submoduleInProof_670 {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    MatrixLinearIndependentCondition_6 (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold logHeightSubmatrix
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma botIdentity_54 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.submoduleInProof_206 v Ψ 0 = ⊥ := by
  unfold Germ.submoduleInProof_206
  simp

private lemma unfoldGermLe (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.submoduleInProof_206 v Ψ i ≤ 𝒢.submoduleInProof_206 v Ψ j := by
  unfold Germ.submoduleInProof_206
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma submoduleSubsetSpanMem_13 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.submoduleInProof_206 v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma arithmeticInProof_359 (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.MatrixCardCondition_3 g v Ψ j) : 𝒢.MatrixCardCondition_3 F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma powNonneg_2 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma addLePow_116 (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma powLtJ (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (hCoeffMemL : A ≤ L') (hX : 2 ≤ X)
    (hJImpl : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := addLePow_116 A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hCoeffMemL)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have hLogIdentity_3 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h6Impl : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have hToRealEqENNReal : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right h6Impl (by linarith)) hJImpl
  have h8Impl : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos hToRealEqENNReal 4]
  linarith

private lemma logNonneg_22 (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (hk0Impl : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (hJImpl : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have supportCoeff_37 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have hReady_3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hHMemR : (h : ℝ) ≤ A := by exact_mod_cast hh
  have hValueEqZero_15 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk0Impl
  have hA0Impl : (0 : ℝ) ≤ A := by linarith
  have hLogLeAdd_2 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have hLogEqLogNonneg_41 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hLogEqLogLeSelf : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have hLogEqLogNonneg_118 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg hLogEqLogNonneg_41 (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_118)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR hLogEqLogLeSelf hLogEqLogNonneg_118 hA0Impl
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have frameInProof_4 : (0 : ℝ) ≤ A ^ 4 := by positivity
  have hkeyImpl : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul hHMemR hValueEqZero_15 (Nat.cast_nonneg _) hA0Impl
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have e3Impl : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul hValueEqZero_15 (by linarith only [e2, hnR]) (by positivity) hA0Impl
    have e4 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [e3Impl, e4, hA2, frameInProof_4, hJImpl]
  refine ⟨hS0, hkeyImpl, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, frameInProof_4, hJImpl]
  · rw [lt_div_iff₀ hkInProof]
    have e5 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ hkInProof.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, hReady_3]
    linarith only [e5, hkeyImpl]

theorem haHcomm : SubmoduleConditionCondition_39 := by
  intro hD injectiveAlgebraMap_25 hIB extInProof_5 haInProof_3 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' hMulLeAdd hhk hTypeInProof_9 primeCharP
    htargetInProof_2 hli hcomm hcommInProof_4 hcommInProof
  classical
  obtain ⟨hsA, hCoeffMemL, hL0Impl, hX2, -⟩ := id hTypeInProof_9
  obtain ⟨hLogEqTendsto, hDL⟩ := (injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hTypeInProof_9
  have hReady_5 : 1 ≤ j₀ := by omega
  have hpowImpl : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ hReady_5
  have hn2 : 2 ≤ card ν := by omega
  have hPowEqLeSelfPow_6 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := hcommInProof_4.1
  have expInProof_148 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have submoduleSubfield_5 : h ≤ a' := by omega
  have hkA : k ≤ a' := by omega
  have hReady : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6Impl : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have degreeOfInProof_2 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hABound_2 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := primeCharP.1.1
    omega
  have hLogNonneg_2 : ∀ i ≤ 6, dimInProof a' i ≤ dimInProof a' 6 := fun i hi => by
    unfold dimInProof
    exact Nat.pow_le_pow_right (by omega) hi
  have hDimEqBy_10 : dimInProof a' 5 + dimInProof a' 2 ≤ dimInProof a' 6 := by
    unfold dimInProof
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have memComplSingletonIff_5 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + dimInProof a' k₁ ≤ dimInProof a' 6 → 𝒢.IntermediateFieldValMaskMaskData a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have hbig : 100 * (a' : ℝ) ^ 4 < J :=
    powLtJ a' (L + dimInProof a' 6) X J (by omega) (by omega) hX2 hLogEqTendsto
  clear hLogEqTendsto
  have ofComplexInProof_7 : 𝒢.IntermediateFieldValMaskMaskData a' X L 5 := by simpa using ready 0 5 (by simpa using hLogNonneg_2 5 (by norm_num))
  have matroidInProof_2 : 𝒢.IntermediateFieldValMaskMaskData a' X L 4 := by simpa using ready 0 4 (by simpa using hLogNonneg_2 4 (by norm_num))
  have hDimEqReady_2 : 𝒢.IntermediateFieldValMaskMaskData a' X (L + dimInProof a' 5) 2 := ready _ 2 hDimEqBy_10
  have hDimIdentity_12 : dimInProof a' 5 ≤ dimInProof a' 6 := hLogNonneg_2 5 (by norm_num)
  clear hDL hLogNonneg_2 hDimEqBy_10 ready
  have hReady_4 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.CoeffEvalCondition X L₀ g → 𝒢.CoeffEvalCondition X L₁ g := fun L₀ L₁ g hL hg =>
    (injectiveAlgebraMap_25 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have hReady_2 : ∀ l, 𝒢.CoeffEvalCondition X L (Ψ l) := fun l => (hcommInProof_4.2 l).1
  have hCardBound_14 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ matroidInProof_2 hnA (by omega) htargetInProof_2 hReady_2).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have hXIdentity_4 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (hcommInProof_4.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, hkeyImpl, hLogNonnegCard, disjointInProof_22⟩ := logNonneg_22 a' (card ν) h k r J hReady hn2 hnA submoduleSubfield_5 hk hkA hABound_2 hbig
  have hH0 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [hLogNonnegCard, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, MatrixLinearIndependentCondition_6 (𝒢.submoduleInProof_206 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.ElimExpCondition_2 a' X (L + dimInProof a' 6) J f v (J / k) →
      MatrixLinearIndependentCondition_6 (𝒢.submoduleInProof_206 v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.submoduleInProof_206 v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => extInProof_5 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ ofComplexInProof_7 degreeOfInProof_2 (by have := i.isLt; omega) htargetInProof_2 hReady_2 (hS i (by have := i.isLt; omega))
    choose N g hgU hMulEqMulNonneg hMaxEqAdd using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have hcardImpl : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have e4 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have e5 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have hDimEqBy : ∀ x, 𝒢.CoeffEvalCondition X (L + dimInProof a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact hReady_4 _ _ _ (by omega) (primeCharP.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have hElimDistinct : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (primeCharP.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have hJ0Impl : 0 ≤ J := by linarith only [hLogNonnegCard, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have hDimEqBy_2 : 𝒢.GenElimCondition a' X (L + dimInProof a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨hReady_4 _ _ _ (by omega) (hDimEqBy x), hElimDistinct x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := primeCharP.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := primeCharP.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => hMulEqMulNonneg (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast hcardImpl
        have hT0Impl : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc hT0Impl
        have p3Impl : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left hLogNonnegCard (by positivity)
        have primrecGtPair : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have primrecGt : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have hCardEqHa : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have hMulLeMulOfNonnegRightIdentity_28 := mul_le_mul_of_nonneg_right hCardEqHa hJ0Impl
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, p3Impl, primrecGtPair, primrecGt, hMulLeMulOfNonnegRightIdentity_28]
    have hElimEqBy_3 : ∀ i ≤ j, 𝒢.MatrixCardCondition_3 (Sum.elim f f') v Ψ i := by
      intro i hi
      refine arithmeticInProof_359 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (hMaxEqAdd ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have hLinearIndependentEqBy_10 : LinearIndependent ℚ (𝒢.mvPolynomialIffEval v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.mvPolynomialIffEval v (Sum.elim f f')) (Real.exp (J / k)) (fun x => hElimDistinct x) hLinearIndependentEqBy_10 (Real.exp_pos _)
      with modMonomialInProof | hSB
    · exact (hno ⟨_, f', hDimEqBy_2, modMonomialInProof⟩).elim
    have analyticAtInProof_74 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(hDimEqBy x).1, hElimDistinct x, fun i => ((injectiveAlgebraMap_25 ℚ 𝒢 a' X (L + dimInProof a' 5)).2.2.2.2.2.1 _ (v i) hDimEqReady_2
        (hDimEqBy x) fun t => hReady_4 _ _ _ (by omega) (htargetInProof_2.2 i t)).1⟩
    have hFoldrIdentity : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, foldrInProof_4 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (hCardBound_14 ℓ (by omega) l).1
    obtain ⟨p, hp, hCoeffInProof_8⟩ := haInProof_3 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) analyticAtInProof_74 hFoldrIdentity hElimEqBy_3 (by positivity) hcomm hXIdentity_4 hSB
    have hn0Impl : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have differentiableOnEqExp : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul hn0Impl (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [differentiableOnEqExp] at hCoeffInProof_8
    have hm : Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left hcommInProof (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [disjointInProof_22])
    refine ⟨arithmeticInProof_361 hCoeffInProof_8 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have e6 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at hMulLeAdd ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ e6
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := bNonneg hCoeffInProof_8
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have hCardIdentity_151 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize hSdef : Real.log (card ν) + r * Real.log 12 = S at hnn disjointInProof_22 hkeyImpl
    have hc : 0 < J / k - S := by linarith only [disjointInProof_22]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcommInProof (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right hCardIdentity_151 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have e7Impl : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left e7Impl hnpos
    have h6Impl := mul_le_mul_of_nonneg_left h4 hkInProof.le
    have hKLeJ : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [hKLeJ] at h5
    linarith only [h6Impl, h5, hkeyImpl]
  by_cases hSA : 𝒢.ElimExpCondition_2 a' X (L + dimInProof a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have binaryPolynomialLam : ∀ j ≤ card ν, ∀ i ≤ j,
      MatrixLinearIndependentCondition_6 (𝒢.submoduleInProof_206 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.submoduleInProof_206 v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [botIdentity_54]
      exact ⟨submoduleInProof_670 hH0, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.submoduleInProof_206 v Ψ 1 ≠ ⊥ := fun h0 => by
    have := submoduleSubsetSpanMem_13 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact hXIdentity_4 this
  obtain ⟨j, hj1, hjn, hjeqImpl⟩ := powNonneg_2 (fun j => 𝒢.submoduleInProof_206 v Ψ j)
    (fun i j hij => unfoldGermLe 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨hLeRfl_11, hTop⟩ := binaryPolynomialLam j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ ofComplexInProof_7 hnA (by omega) (by omega) htargetInProof_2
    hReady_2 hLeRfl_11 hjeqImpl hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨hReady_4 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [hLogNonnegCard, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end Arithmetic.V.SharpForm
