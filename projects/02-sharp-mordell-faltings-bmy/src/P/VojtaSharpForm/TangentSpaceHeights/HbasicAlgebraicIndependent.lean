import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.VojtaSharpForm.TangentSpaceHeights.Matrix
import P.VojtaSharpForm.TangentSpaceHeights.ExpBound
import P.ArithmeticVariants.GrowthSteps.DomainGtForm

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff)
open Fintype (card)

namespace VariantsHeightTransferCondition

theorem pderivEqZero_3 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem supportCoeffIdentity_5 {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem boundedDegree_7 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : NatDegreeBoundedDegreeCondition g P)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' P :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

theorem derivativeNeZero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmonImpl : W.Monic) (hPolynomialGtAlgebraMap : evalDerivation c T ϑ W = 0)
    (hminImpl : Arithmetic.V.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c T ϑ W) : evalDerivation c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1Impl : W = 1 := hmonImpl.natDegree_eq_zero.1 (by omega)
    subst hW1Impl
    simp [evalDerivation] at hPolynomialGtAlgebraMap
  have := hminImpl _ (Polynomial.degree_derivative_lt hmonImpl.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmonImpl.coeff_natDegree, one_mul] at this
  simp only [derivationInProof_2, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem cardLePow_36 {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (hPowBound_85 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (DualConditionCondition_4.supportInProof_2 φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (DualConditionCondition_4.supportLeTotalDegree _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem coeffLeNatDegree {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : supportCoeff P ≤ X ^ D) (m : τ →₀ ℕ) :
    AbcStatement.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := NumIntCastDenIntCastTheory.abcStatementLeLog _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem powLeSize_5 (hcastInProof : MonotoneConditionCondition) (a L D g : ℕ) (hD : D = size (L + dimInProof a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (arithmeticInProof a)^[729] g * (g * D + 2) ≤ size (L + 2 * dimInProof a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + dimInProof a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + dimInProof a 2 + 1) := DualConditionCondition_4.towerIdentity hD0 Nat.one_le_two_pow
  have hDa : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + dimInProof a 2 + 1 + (a + 1)) :=
    DualConditionCondition_4.powBoundInProof_198 hD1 Nat.lt_two_pow_self.le
  have h2aImpl : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (DualConditionCondition_4.monotoneTower (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1) := by
    rw [hg]; exact DualConditionCondition_4.mulLePow_14 (hDa.trans (DualConditionCondition_4.monotoneTower (by omega))) h2aImpl
  have hCastSuccIdentity : D ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1) := hD0.trans (DualConditionCondition_4.monotoneTower (by omega))
  have hDiscrEqOne : g * D ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1) := DualConditionCondition_4.mulLePow_14 hg1 hCastSuccIdentity
  have h2 : 2 ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1) :=
    (DualConditionCondition_4.yLeTower 2).trans (DualConditionCondition_4.monotoneTower (by omega))
  have hDimIdentity_25 : g * D + 2 ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1 + 1) := DualConditionCondition_4.towerIdentity hDiscrEqOne h2
  have ha : a ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1) :=
    (DualConditionCondition_4.yLeTower a).trans (DualConditionCondition_4.monotoneTower (by omega))
  have hagImpl : a + g ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1) := DualConditionCondition_4.towerIdentity ha hg1
  have hag2 : a + g + 2 ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1 + 1) := DualConditionCondition_4.towerIdentity hagImpl h2
  have hexpImpl : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have hitImpl : (arithmeticInProof a)^[729] g ≤ 2 ^ 2 ^ (L + dimInProof a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((hcastInProof a).2.1 729 g).trans (DualConditionCondition_4.powBoundInProof_198 hag2 hexpImpl)
  have hfin := DualConditionCondition_4.mulLePow_14 hitImpl (hDimIdentity_25.trans (DualConditionCondition_4.monotoneTower (by omega)))
  refine hfin.trans (DualConditionCondition_4.monotoneTower ?_)
  have hc : dimInProof a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ dimInProof a 2 := by rw [hc]; nlinarith
  omega

end VariantsHeightTransferCondition

open VariantsHeightTransferCondition in
theorem hbasicAlgebraicIndependent : VariantsHeightTransferCondition := by
  classical
  intro hcastInProof hgen hreg hDepPos_3 hparImpl F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have hALeL : a ≤ L := hR.2.1
  obtain ⟨-, hbasic, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have hHbasicIdentity : ∀ b, 𝒢.CoeffEvalCondition X L (y b) := fun b => (hbasic hX).2 _
  have hderImpl : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 hNatDegreeLeN using fun l : σ ⊕ Fin r =>
    (hDepPos_3 F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind hHbasicIdentity (hU.2 l).1 (hderImpl (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have hToPairIdentity : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have hInjectiveIdentity_5 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hDetDistinct : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, hToPairIdentity l]; exact hP0 l
  have hAevalDistinct_43 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (hInjectiveIdentity_5 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, hToPairIdentity l] at h0
    apply hNatDegreeLeN l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (mvPolynomialIdentity_3 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, valueEqZero_2] at this
    exact this.symm
  have hAevalIdentity_16 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine pderivEqZero_3 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have hEt : AevalPderivCondition T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact hDetDistinct i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (hAevalDistinct_43 l hl)
        · intro l' _ hl'
          by_cases hTMembership_4 : l' ∈ T
          · rw [hw l' hTMembership_4, zero_mul]
          · rw [pderiv_map, hcast, hAevalIdentity_16 l hl l' hl' hTMembership_4, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + dimInProof a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have hPowBound_85 : a ≤ D := hALeL.trans ((sizeBound_3 L).trans (by rw [hD]; exact sizeBound_2 (by omega)))
  have hdegImpl : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, supportCoeff (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, supportCoeff]
    · rw [hφ o ho, supportCoeffIdentity_5 (hInjectiveIdentity_5 o ho), hD]; exact (hPs o).2
  have hcard : card (DualConditionCondition_4.supportInProof_2 φ) ≤ g :=
    (cardLePow_36 φ hι hPowBound_85 hdegImpl).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hAlgebraMapIdentity_32 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hbdImpl : ∀ o, Bounded g (DualConditionCondition_4.specIdentity φ o) := fun o =>
    boundedDegree (DualConditionCondition_4.specIdentityBound φ a D hAlgebraMapIdentity_32 o (hdegImpl o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have hUniv : AevalPderivCondition (Finset.univ.map e')
      (fun i => subst (fun k => (DualConditionCondition_4.matrixInProof_74 φ k : ℚ)) (DualConditionCondition_4.specIdentity φ i)) ξ := by
    simp only [DualConditionCondition_4.matrixEqCastRingHom]; exact hEt
  have hAlgebraicIndependentIdentity_19 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', jjImpl, θ, W, B, A, hHspec_3, hθ, hsizeInProof_2, hBBound_6, hAb, hmonImpl, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (DualConditionCondition_4.supportInProof_2 φ) (σ ⊕ Fin r) (fun k => (DualConditionCondition_4.matrixInProof_74 φ k : ℚ)) e'
      (fun l => DualConditionCondition_4.specIdentity φ l) ξ hι hcard hbdImpl hUniv hAlgebraicIndependentIdentity_19
  obtain ⟨hPolynomialGtAlgebraMap, hminImpl, hB0, hAx⟩ := hlast
  generalize hG : (arithmeticInProof a)^[729] g = G at hHspec_3 hθ hsizeInProof_2 hBBound_6 hAb
  have hValueNonneg_35 := powLeSize_5 hcastInProof a L D g hD hg
  rw [hG] at hValueNonneg_35
  have hN : G ≤ size (L + 2 * dimInProof a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hValueNonneg_35
  have hAlgebraMapIdentity_40 : evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact hPolynomialGtAlgebraMap
  have hminImpl_2 : Arithmetic.V.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact hminImpl
  have hB0' : evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have hAlgebraMapIdentity_74 : ∀ l, evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have hLogEqLogLeLog : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log X := by linarith
  have hIteratedPreimageMembership : ∑ k, AbcStatement.ht ((DualConditionCondition_4.matrixInProof_74 φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, AbcStatement.ht ((DualConditionCondition_4.matrixInProof_74 φ k : ℤ) : ℚ) ≤ ∑ _k : DualConditionCondition_4.supportInProof_2 φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => coeffLeNatDegree (by omega) (hnorm k.1) k.2
      _ = card (DualConditionCondition_4.supportInProof_2 φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) hLogNonneg)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, AbcStatement.ht ((DualConditionCondition_4.matrixInProof_74 φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * dimInProof a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hValueNonneg_35) hLogNonneg
  have hFinrankIdentity : ∀ k, AbcStatement.ht (c' k) ≤ (size (L + 2 * dimInProof a 2) : ℝ) * Real.log X := fun k =>
    (hHspec_3.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have hDimEqBy_9 : 𝒢.CoeffEvalCondition X (L + 3 * dimInProof a 2) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := hparImpl F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * dimInProof a 2) c' ξ θ hsa (by omega) hX (by omega)
      (hHspec_3.2.1.trans hN) hFinrankIdentity (fun l => 𝒢.sizedInProof_2 (by omega) le_rfl (by omega) (hU.2 l).1) (boundedDegree hθ hN)
    rwa [show L + 2 * dimInProof a 2 + dimInProof a 2 = L + 3 * dimInProof a 2 by ring] at h
  have hValueNeZero_17 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact valueEqZero_2 𝒢.z)
  have hcoord : ∀ l, FieldCharZeroCharZeroData.coordImpl (⟨W, B, A, hmonImpl⟩ : FieldCharZeroCharZeroData γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show evalDerivation _ _ _ (A l) / evalDerivation _ _ _ B = ξ l
    rw [← hAlgebraMapIdentity_74 l, mul_div_cancel_left₀ _ hB0']
  refine ⟨γ', hγ', ⟨W, B, A, hmonImpl⟩, c', derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨hHspec_3.2.1.trans hN, boundedDegree_7 hsizeInProof_2 hN, boundedDegree_7 hBBound_6 hN, fun l => boundedDegree_7 (hAb l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, hFinrankIdentity, hDimEqBy_9,
    ⟨hind, hminImpl_2, ⟨hAlgebraMapIdentity_40, derivativeNeZero _ _ _ hmonImpl hAlgebraMapIdentity_40 hminImpl_2, fun l => by rw [hcoord l]; exact hValueNeZero_17 l⟩,
      funext hcoord⟩, fun ρ hρ => FinsetProdPowSubTheory.isAdmissibleInProof_9 _ ρ c' e ξ _ hAlgebraicIndependentIdentity_19 hminImpl hPolynomialGtAlgebraMap hB0 hAx hρ⟩

end Arithmetic.V.SharpForm
