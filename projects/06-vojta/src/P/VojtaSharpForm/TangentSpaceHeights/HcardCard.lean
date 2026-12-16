import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.modularFormCard
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open AbcStatement (ht)
open Fintype (card)

namespace ArithmeticCondition_71

theorem totalDegreeEqDerivation {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Bounded g P) :
    MatrixDerivationCondition X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g q)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb he, hz⟩

theorem polynomialMvPolynomial_44 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.CardNatAbsCondition ρ g) (hg : g ≤ g') : 𝒮.CardNatAbsCondition ρ g' :=
  ⟨h.1.trans hg, boundedDegree_7 h.2.1 hg, boundedDegree_7 h.2.2.1 hg,
    fun l => boundedDegree_7 (h.2.2.2.1 l) hg, fun i => boundedDegree (h.2.2.2.2 i) hg⟩

theorem arithmeticCondition_162 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.CardNatAbsCondition 0 g) (hρ : ∀ i, Bounded g (ρ i)) : 𝒮.CardNatAbsCondition ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem supportCoeffIdentity_6 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename E P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem renameInProof_6 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b P) :
    MatrixDerivationCondition X b (rename E P) := by
  refine ⟨?_, (supportCoeffIdentity_6 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem mulLeMulOfNonnegRightAbsNonneg {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : MatrixIsSymmHermiteHermiteData x A ν q) (hq : ∀ t, q t → q' t) : MatrixIsSymmHermiteHermiteData x A ν q' := by
  obtain ⟨B, hB, hvImpl⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (hvImpl b y hy l)⟩

theorem expLeExp_3 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : MatrixSubmatrixCondition_2 x V A Λ) (hΛ : Λ ≤ Λ') :
    MatrixSubmatrixCondition_2 x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => mulLeMulOfNonnegRightAbsNonneg (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem powBoundInProof_1795 (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem powBoundInProof_1253 (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem powBoundInProof_992 {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (hAddLeS : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (powBoundInProof_1795 n) 5))
          (Nat.mul_le_mul le_rfl (powBoundInProof_1253 g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sumLeLog_20 {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (hAddLeS : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have differentiableOnEqExp : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have hnatImpl : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast powBoundInProof_992 hn hg hAddLeS
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem sizeBound_13 (hF : MonotoneConditionCondition) (a L : ℕ) :
    (arithmeticInProof ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + dimInProof a 1 + 2 * dimInProof a 2)) ≤
      size (L + dimInProof a 1 + 3 * dimInProof a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + dimInProof a 1 + 2 * dimInProof a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + dimInProof a 1 + 2 * dimInProof a 2 = M
  have hc2Impl : dimInProof a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [dimInProof]; ring
  have hL2 : L + dimInProof a 1 + 3 * dimInProof a 2 = M + dimInProof a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at hc2Impl ⊢
  generalize hB : b * b = B at hc2Impl
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have hbbImpl : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have hMBound_8 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right hbbImpl 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) hMBound_8))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := sizeBound_4 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have h6Impl : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left h6Impl _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + dimInProof a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [hc2Impl]
        omega

theorem uniformBoundsLeCard (a : ℕ) : dimInProof a 1 + 3 * dimInProof a 2 + dimInProof a 3 + 2 ≤ dimInProof a 4 ∧ 1 ≤ dimInProof a 1 := by
  have h1 : 1000 ≤ dimInProof a 1 := by simp only [dimInProof, pow_one]; omega
  have hk : ∀ k, 1000 * dimInProof a k ≤ dimInProof a (k + 1) := fun k => by
    rw [dimIdentity_5]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * dimInProof a 1 ≤ dimInProof a 2 := hk 1
  have h3 : 1000 * dimInProof a 2 ≤ dimInProof a 3 := hk 2
  have h4 : 1000 * dimInProof a 3 ≤ dimInProof a 4 := hk 3
  omega

theorem sizeBoundDim {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (hXIdentity_8 : 𝒢.z.val ∘ ξ = x) (hInlIdentity_6 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatrixDerivationCondition X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + dimInProof a k ≤ B) :
    𝒢.IntermediateFieldValMaskMaskData a Y L' k := by
  refine ⟨hs, hALeL, hY, fun H hH hsmImpl logHeightLeFinrank => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact renameInProof_6 j.symm (sizeInProof_2 (by omega) hYX (sizeBound_2 hk) hsmImpl)
  · have hfunImpl : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun hInlIdentity_6 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← hXIdentity_8, h1]
    rw [aeval_rename, hfunImpl]
    exact logHeightLeFinrank

end ArithmeticCondition_71

open ArithmeticCondition_71 in
theorem hcardCard_2 : ArithmeticCondition_71 := by
  intro optionEquivLeftInProof_8 _ readyInProof_2 dvdTrans_5 hRootInProof_7 leMaxRight sizeDim_6 spacesInProof readyInProof_3
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard hALeL hX hx hρ hT hA hMatrixNonneg hP S
  obtain ⟨hc4Impl, hc1⟩ := uniformBoundsLeCard a
  have hAdjoinRootIdentity : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, hXIdentity_8, hInlIdentity_6, aevalInProof_92, hrows⟩ :=
    readyInProof_2 F σ a X L r s e ρ P x V A hAdjoinRootIdentity hALeL hX hx (fun i => totalDegreeEqDerivation hX (hρ i)) hT hA hMatrixNonneg hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatrixDerivationCondition (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have constantZeroNumberField : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have ecInProof_2 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans ecInProof_2
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + dimInProof a k ≤ L + dimInProof a 4 →
      𝒢.IntermediateFieldValMaskMaskData a Y L' k :=
    fun hFinInfEqLeMulOfPosLeft hY hYX hk => sizeBoundDim 𝒢 j e x ξ hXIdentity_8 hInlIdentity_6 hrel hsa hFinInfEqLeMulOfPosLeft hY hYX hk
  obtain ⟨L1, hL1Impl⟩ : ∃ L1, L1 = L + dimInProof a 1 := ⟨_, rfl⟩
  have hReadyIdentity_2 : 𝒢.IntermediateFieldValMaskMaskData a X L 3 := ready hALeL hX ecInProof_2 (by omega)
  have hReadyIdentity : 𝒢.IntermediateFieldValMaskMaskData a X L1 2 := ready (by omega) hX ecInProof_2 (by omega)
  have hDimEqReady : 𝒢.IntermediateFieldValMaskMaskData a (X ^ 2 ^ S) (L1 + 3 * dimInProof a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have extInProof : 𝒢.FieldIdentitySubmatrixCondition a X L1 ξ := by rw [hL1Impl]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, hLogLeZ, hc, hValuePos_4, hgen, hvalid⟩ := dvdTrans_5 F σ 𝒢 a X L1 s r e j ξ hReadyIdentity extInProof hInlIdentity_6
  have hg2 : size (L1 + 2 * dimInProof a 2) ≤ size (L1 + 3 * dimInProof a 2) := sizeBound_2 (by omega)
  have hClosedBallMembership : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLogNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hLogEqBy_165 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hLogEqLogLeLog : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log hClosedBallMembership (by exact_mod_cast ecInProof_2)
  obtain ⟨hreg, hcoord, equationInProof, hspanImpl⟩ := hRootInProof_7 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * dimInProof a 2) s r j ξ 𝒮 c ϑ hDimEqReady
    (𝒢.lenInProof_2 le_rfl (by omega) ecInProof_2 (by omega) extInProof) (polynomialMvPolynomial_44 hLogLeZ hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) hLogEqLogLeLog hLogNonneg (Nat.cast_nonneg _)))
    (𝒢.sizedInProof_2 (by omega) ecInProof_2 le_rfl hValuePos_4) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← hXIdentity_8]
    exact congrArg 𝒢.z.val (congrFun hInlIdentity_6 i)
  have hcx : 𝒮.coordImpl (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := hcoord.trans hXIdentity_8
  have hGLeSize : L ≤ L1 + 2 * dimInProof a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * dimInProof a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((sizeBound_3 L).trans (sizeBound_2 hGLeSize))
  have hpowImpl : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hSizeIdentity_22 : 𝒮.CardNatAbsCondition ρ (size (L1 + 2 * dimInProof a 2)) :=
    arithmeticCondition_162 hLogLeZ fun i => boundedDegree (hρ i) (sizeBound_2 hGLeSize)
  have hIdealEqBy_3 : 𝒮.RegularImpl (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have hCoordEqInl : 𝒮.coordImpl (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have hNLeQ : (arithmeticInProof ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * dimInProof a 2)) ≤ size (L1 + 3 * dimInProof a 2) := by
    rw [hL1Impl]; exact sizeBound_13 optionEquivLeftInProof_8 a L
  have hAddLeS : size (L1 + 3 * dimInProof a 2) ≤ S := sizeBound_2 (by omega)
  rcases sizeDim_6 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * dimInProof a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin hpowImpl
    hSizeIdentity_22 (hvalid ρ aevalInProof_92) hIdealEqBy_3 hCoordEqInl with hex | hw
  · exact Or.inl (exceptionalInProof hex (Nat.pow_le_pow_right (by norm_num) (hNLeQ.trans hAddLeS)))
  refine Or.inr (Or.inr ?_)
  generalize (arithmeticInProof ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * dimInProof a 2)) = n at hw hNLeQ
  have hRangeEqSumNonneg : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valueNonneg_2 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, houseInProof_9, hsome, hfieldImpl⟩ := spacesInProof γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * dimInProof a 2) := by
    have := sizeBound_2 (show 1 ≤ L1 + 3 * dimInProof a 2 by omega)
    simpa [size] using this
  have hMapSubLeIdentity : size (L1 + 3 * dimInProof a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * dimInProof a 2) ^ 4 = size (L1 + 3 * dimInProof a 2 + 2) := by
      generalize L1 + 3 * dimInProof a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact sizeBound_2 (by omega)
  have hMDivisibility : 64 * size (L1 + 3 * dimInProof a 2) ≤ size (L1 + 3 * dimInProof a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * dimInProof a 2) = 4 ^ 3 * size (L1 + 3 * dimInProof a 2) := by norm_num
      _ ≤ size (L1 + 3 * dimInProof a 2) ^ 3 * size (L1 + 3 * dimInProof a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * dimInProof a 2) ^ 4 := by ring
  have hWithTopIdentity_2 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have hSizeIdentity_9 : 8 * size (L1 + 3 * dimInProof a 2) + 14 ≤ S := by omega
    have hb := sumLeLog_20 hX hNLeQ hg2 hSizeIdentity_9 hLogLeZ.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have hValueNonneg_23 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have hValueNonneg_27 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * dimInProof a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [hLogEqBy_165]
    have hQ1Impl : (1 : ℝ) ≤ size (L1 + 3 * dimInProof a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * dimInProof a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) hLogNonneg
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := hWithTopIdentity_2
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ1Impl hS0
  have hColEqBy := leMaxRight 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have hValueEqBy := hspanImpl z (fun b k => (houseInProof_9 b k).trans hValueNonneg_27) hColEqBy
  have hC := readyInProof_3 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ hValueNonneg_23 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) hMatrixNonneg
    (fun i l => by rw [equationInProof i l, hrows hReadyIdentity_2 i, hcx, ← hXIdentity_8]; rfl) hValueEqBy (fun b => hfieldImpl F _ _ hreg b)
  rw [hcx] at hC
  exact expLeExp_3 hC hWithTopIdentity_2

end Arithmetic.V.SharpForm
