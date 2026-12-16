import P.EffectiveAbelianVarieties.LevelThetaRelations.MvPolynomialIsHomogeneousCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SumNeLogHeight
import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K MvPolynomial Height Module ModelTranscendentalCondition

def denseInProof (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def denseInProof_4 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ denseInProof g N * ((g + 2) ^ denseInProof g N + denseInProof g N)) +
    denseInProof g N

theorem computableInProof_3 : Computable₂ denseInProof_4 := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := ComputableAlgebraicNumbers.affineHeightIdeal.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => denseInProof x.1 x.2 :=
    ComputableAlgebraicNumbers.affineHeightIdeal.mul hg (ComputableAlgebraicNumbers.affineHeightIdeal.pow (ComputableAlgebraicNumbers.affineHeightIdeal.mul hg (ComputableAlgebraicNumbers.affineHeightIdeal.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ denseInProof x.1 x.2 := ComputableAlgebraicNumbers.affineHeightIdeal.pow (ComputableAlgebraicNumbers.affineHeightIdeal.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := ComputableAlgebraicNumbers.affineHeightIdeal.pow .snd .fst
  exact ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul hN hN) (ComputableAlgebraicNumbers.affineHeightIdeal.mul hn (ComputableAlgebraicNumbers.affineHeightIdeal.add hn hd))) hd

namespace ModelTranscendentalCondition

theorem evalLeCard {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, IdealSpanCondition i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (hvImpl : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := finsuppMemSupport d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at hvImpl ha ⊢
  obtain ⟨v, v1, v2, v3, gLePow⟩ := sumNeLogHeight i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (logHeightGt fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (hvImpl _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using gLePow⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem ofFiniteSecGt (h : subringMvPolynomial Ω) (hN : Even N) (f : κ → toLexInProof (Fin g) N) : MvPolynomialIsHomogeneousCondition_12 fun a => valuationIdentity_4 N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (WittVectorMvPolynomialCondition.prodNeZero h Finset.univ
    (fun t _ => formInProof_4 h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem isHomogeneousIffClosure (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → toLexInProof (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (denseInProof g N) ∧ ∀ a, eval (valuationIdentity_4 N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := existsMvPolynomialIsHomogeneous (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine qNeIsHomogeneous _ hP hi fun hi => ?_
  have e := WittVectorMvPolynomialCondition.finrankLeNcard h hN N₀ (by positivity) (fun u => formInProof_4 h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem valuationIdentityEqZero_4 [Fintype κ] (dense : MatrixMvPolynomialCondition_6) (h : subringMvPolynomial Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → toLexInProof (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, valuationIdentity_4 N Ω (nNeValuation M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, valuationIdentity_4 N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem evalIdentity_59 {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := aevalIdentity_53 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem evalIdentity_32 (mvPolynomialDistinct : NumberFieldValuationIdentity) (dense : MatrixMvPolynomialCondition_6) {L : Type} [Field L] [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (denseInProof g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → toLexInProof (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((valuationIdentity_4 N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (denseInProof g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (valuationIdentity_4 N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (valuationIdentity_4 N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ denseInProof g N * ((g + 2) ^ denseInProof g N +
        denseInProof g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using mvPolynomialDistinct g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, LatticeSubmoduleCondition, hQ, hvImpl⟩ := isHomogeneousIffClosure z.pNeEval hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := evalNeZero_9 (ofFiniteSecGt z.pNeEval hN e) none free _ Q LatticeSubmoduleCondition hQ hvImpl
  obtain ⟨v, v1, v2, v3, gLePow⟩ := evalLeCard z.i (q := fun a => valuationIdentity_4 N z.Ω a ∘ e) (t := nNeValuation M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (valuationIdentityEqZero_4 dense z.pNeEval hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, gLePow.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ denseInProof g N = n
  generalize denseInProof g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end ModelTranscendentalCondition

theorem leAddLeftFree (kernel : MvPolynomialMatrixCondition_2) (mvPolynomialDistinct : NumberFieldValuationIdentity) (dense : MatrixMvPolynomialCondition_6) :
    EvalMvPolynomialCondition denseInProof_4 := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : denseInProof g N ≤ denseInProof_4 g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := qEqZero (p := valuationIdentity_4 N z.Ω) (fieldIdentity N z.Ω) (ofFiniteSecGt z.pNeEval hN id)
    (fun n Q => kernel g N n z.Ω Q z.pNeEval) fun a => Function.ne_iff.1 (hI _ z.pNeEval a)
  choose ρ realInProof_37 impCastHomEq hPowEqOne_3 hLeTransIdentity_14 using fun b : toLexInProof (Fin g) N => evalIdentity_32 mvPolynomialDistinct dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((logHeightBound_9 ρ hPowEqOne_3).trans (Finset.sum_le_sum fun b _ => hLeTransIdentity_14 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, evalIdentity_59 hb]
    exact ⟨realInProof_37 b, impCastHomEq b⟩

end ExplicitAbelianVarieties
