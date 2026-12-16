import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.LogIdentity
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open scoped Classical

namespace ExistsEqCiInfOfFiniteIInfOfIsEmptyTheory
variable {P : Type} [CardNatAbsCondition P] {V : P → Type}

theorem pullGt_2 (hm : PullLamAtomProjData) {P' : Type} [CardNatAbsCondition P'] {ρ : P' → P} {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : EvenEvenData V f)
    (hρ : lamInProof ρ) : EvenEvenData (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := lamEqLog h
  exact valuePosDivPosIffOfPosRight (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem logGt_7 (hm : PullLamAtomProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : ProjectiveVarietiesCondition V f) :
    EvenEvenData V fun π τ => Real.log (f π τ) := by
  refine valuePosDivPosIffOfPosRight (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => maxPos_9 _) fun π τ => ?_
  rw [logIdentity_106 _ (valueNonneg_137 hf π τ)]
  simp

theorem zeroGt_6 (hm : PullLamAtomProjData) : EvenEvenData V fun _ _ => 0 :=
  valuePosDivPosIffOfPosRight (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem addGt_155 (hm : PullLamAtomProjData) {f₁ f₂ : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h₁ : EvenEvenData V f₁) (h₂ : EvenEvenData V f₂) :
    EvenEvenData V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := lamEqLog h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := lamEqLog h₂
  refine valuePosDivPosIffOfPosRight (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem invPosLogInvGt (hm : PullLamAtomProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : EvenEvenData V f) : EvenEvenData V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := lamEqLog h
  refine valuePosDivPosIffOfPosRight t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem mulGt_103 (hm : PullLamAtomProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : EvenEvenData V f)
    (hc : lamInProof c) (hn : lamInProof n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    EvenEvenData V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := lamEqLog h
  have tA : lamInProof fun π => (n π : ℝ) * c π := hn.ofRealIdentity_3.lamGtMul hc
  refine valuePosDivPosIffOfPosRight (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).intermediateFieldGt
    (hm.mul (hm.pow hg tA.primeLogbPrime) (hm.pow (hm.inv hg) tA.existsCharZeroIsAlgClosed.primeLogbPrime))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨hn0Impl, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hn0Impl (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem maxGt_10 (hm : PullLamAtomProjData) {f₁ f₂ : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h₁ : EvenEvenData V f₁) (h₂ : EvenEvenData V f₂) :
    EvenEvenData V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := lamEqLog h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := lamEqLog h₂
  refine valuePosDivPosIffOfPosRight (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [logEqMax_2 _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem lamGtLamGt (ha : PullAlgLamProjData) (hm : PullLamAtomProjData) {I : P → Type} {f : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (hf : EvenEvenData (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : EvenEvenData V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := lamEqLog hf
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := t.iocLeB
  have lamGt_4 : lamInProof fun π => (c π + 1).factorial := (algebraMapIdentity_3.add (.const 1)).instFactorialMax
  have hq : lamInProof fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (lamGt_4.comp (lamInProof.matrixGt_2 .id')).evalLePow
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.lamGt_5 i))).2.1
  have hE : ProjectiveVarietiesCondition V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((lamInProof.const 1).lamInProof_2 fun π => by split_ifs <;> simp))
  refine valuePosDivPosIffOfPosRight (n := fun π => (c π + 1).factorial - 1) lamGt_4.intermediateFieldGt (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have inlInProof_58 : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have condInr : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← condInr, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, logIdentity_96 _ inlInProof_58, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (inlInProof_58 i).le)]

end ExistsEqCiInfOfFiniteIInfOfIsEmptyTheory

open ExistsEqCiInfOfFiniteIInfOfIsEmptyTheory in
theorem negFilterUpwards : ArithmeticEffectiveFormCondition_7 := by
  intro ha hm
  refine
    { pull := fun h t => pullGt_2 hm h t
      log := fun hf => logGt_7 hm hf
      zero := zeroGt_6 hm
      add := fun h₁ h₂ => addGt_155 hm h₁ h₂
      sub := fun h₁ h₂ => filterUpwardsInProof (addGt_155 hm h₁ (invPosLogInvGt hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => invPosLogInvGt hm h
      smul := fun n h hc hn hi => mulGt_103 hm n h hc hn hi
      max := fun h₁ h₂ => maxGt_10 hm h₁ h₂
      min := fun h₁ h₂ => filterUpwardsInProof (invPosLogInvGt hm (maxGt_10 hm (invPosLogInvGt hm h₁) (invPosLogInvGt hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact lamGtLamGt ha hm hI (hf (Σ π, I π) Sigma.fst (lamInProof.matrixGt_2 .id') Sigma.snd)

end Arithmetic.EffectiveFormImpl
