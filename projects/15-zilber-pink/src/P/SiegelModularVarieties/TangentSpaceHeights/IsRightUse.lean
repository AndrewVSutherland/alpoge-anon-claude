import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries
import P.SiegelModularVarieties.TangentSpaceHeights.MatrixLogEqSum
import P.SiegelModularVarieties.TangentSpaceHeights.SMemEval
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex SiegelModularVarieties OptimalSubvarieties
open MvPolynomial (aeval)
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (MatrixPosDefCondition_4)
variable {g r M N : ℕ} {k : snocLast} {X α : Type} [Fintype X] [Fintype α] {D : EncArrTopEncData g r M k X α}

theorem aevalIdentity_531 {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (mvPowerSeriesDegree ζ u p q) P : k) : ℂ) = aeval (mvPowerSeriesDegree (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (mvPolynomialIdentity_26 (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (finCasesExactsGt (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem decreasingByLeOne [NumberField k] : decreasingByInProof (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [decreasingByInProof, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace EncArrTopEncData.SubringLamCondition
variable (h : D.SubringLamCondition N)
include h
theorem valueNonposNeZero (c : expSym M D.T) (o : Ox r) : tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) ≠ 0 :=
  left_ne_zero_of_mul (addIdentity_11 h.mem.1 o (c.1 o) ▸ c.2 o)
theorem inlEqValueNonpos (c : expSym M D.T) (o : Ox r) (b : toLexInProof g M) :
    (D.x (c, .inl (o, b)) : ℂ) = tendstoGtAtTop_2 M (rankLeMinpoly D.T) b (valueNonpos D.T o) / tendstoGtAtTop_2 M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) :=
  (h.x c _).trans (by rw [genIdentity, Sum.elim_inl, addIdentity_11 h.mem.1, addIdentity_11 h.mem.1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)])
theorem inrNeZero_2 (c : expSym M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem submoduleEqValueNonpos {v : D.expSymElim → k} {Δ} (t : D.Tn v Δ) (o : Ox r) (b : toLexInProof g M) :
    (D.submoduleInProof v (o, b) : ℂ) = derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 (valueNonpos Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem natDegreeNeEval {c : expSym M D.T} {o : Ox r} {A : toLexInProof g M → k} {b : toLexInProof g M} (e : ∀ w, derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * derivLogDeriv M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) w a) {v : D.expSymElim → k} (t : ∃ Δ, D.Tn v Δ) :
    D.submoduleInProof v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.submoduleEqValueNonpos t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem j1Impl (c : expSym M D.T) (o : Ox r) (a : toLexInProof g M) : ∃ J : toLexInProof g M → k, ∀ v : D.expSymElim → k, (∃ Δ, D.Tn v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.submoduleInProof v (o, b) :=
  ⟨fun b => aeval (mvPowerSeriesDegree D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.jt _ _ (valueNonpos Δ o) (h.valueNonposNeZero c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((aevalIdentity_531 ..).trans (by
        simp only [h.ζ, h.u, h.inlEqValueNonpos]; rfl)) (h.submoduleEqValueNonpos t o b)))).symm))⟩
theorem rangeIdentityEqSubmodule_2 (c : expSym M D.T) (χ : X) : ∃ J : elimAddCases g r M → k, ∀ v : D.expSymElim → k, (∃ Δ, D.Tn v Δ) →
    D.rangeIdentity_3 v (c, χ) - D.rangeIdentity_3 v (D.c₀, χ) = ∑ p, J p * D.submoduleInProof v p := by
  choose J hJImpl using fun o => h.j1Impl D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← hJImpl _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := addEqSub_2 h.mem.2 (valueNonpos D.T o) (valueNonpos Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.valueNonposNeZero D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.valueNonposNeZero c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, pImpl, pImpl, add_sub_add_right_eq_sub, h.inlEqValueNonpos, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem valueEqZero_1119 {δ : D.expSymElim → k} (z : D.submoduleInProof δ = 0) : D.adjugateEqDet δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((aevalIdentity_531 ..).trans ?_))).symm
  have := (h.jt _ _ 0 (h.valueNonposNeZero D.c₀ o)).2
  rw [show derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [derivLogDeriv]] at this
  simp only [h.ζ, h.u, h.inlEqValueNonpos, z]
  exact this.symm.trans (by simp [hasDerivAtGtEval])
theorem powMemO (v : AbsoluteValue k ℝ) : ∃ c, D.SubmoduleUnivCondition v c := by
  have : Nonempty (toLexInProof g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, OptimalSubvarieties.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem cardBound_263 : Fintype.card (D.expSymElim ⊕ D.Φ) ≤ N ∧ Fintype.card (elimAddCases g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (Ox r × Option (Fin 4 × toLexInProof g M)) ≤ N ∧ Fintype.card (Ox r) ≤ N ∧ Fintype.card (toLexInProof g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.expSymElim := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.expSymElim)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.expSymElim := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.expSymElim) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : Ox r × Option (Fin 4 × toLexInProof g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ CanonicalHeightsSubMembership g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (elimAddCases g r M) := Fintype.card_le_of_injective (fun o : Ox r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (elimAddCases g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end EncArrTopEncData.SubringLamCondition

def AdImpl {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.expSymElim → ν) (x : ν → k) (logLeNatAbs : ν → Bool) (d : Fin ρ → ν → k)
    (c : expSym M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.submoduleInProof (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.rangeIdentity_3 (d i ∘ ι) (c, χ)) ∨ ∃ j, logLeNatAbs j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.SubringLamCondition N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.AlgebraicClosureMvPolynomialCarrier ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : FinrankAbsoluteValueCondition W x D.supportLeLog Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.expSymElim → ν) (hx : ∀ j, x (ι j) = D.x j) (logLeNatAbs : ν → Bool)
    (l1 : ∀ j, logLeNatAbs (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ iteratedTower 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.Tn (d i ∘ ι) Δ) {y y' : k} (y0Impl : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.SubmoduleUnivCondition v c → submoduleInProof_103 v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, AdImpl v ι x logLeNatAbs d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : decreasingByInProof (y / y') ≤ iteratedTower 8 N * Y := by
  classical
  have : Nonempty (toLexInProof g M) := ⟨D.c₀.1 none⟩
  have hTransLeIdentity_10 : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → toLexInProof g M) + N * ρ) * a) d logLeNatAbs (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) y0Impl fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.powMemO v
    refine ⟨{j | logLeNatAbs j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.inrNeZero_2 c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have subalgebraInProof_4 : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have nlImpl : ∀ j, logLeNatAbs j = false → (logLeNatAbs j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (castHomEqIffEq logLeNatAbs x d j = fun i => d i j) ∧
        maxAbsoluteValue v logLeNatAbs x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [castHomEqIffEq, e], by simp [maxAbsoluteValue, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → toLexInProof g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have b1Impl : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) subalgebraInProof_4
      have b0Impl : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (b1Impl j)
      refine (matrixDet_18 (C := toLexInProof g M) hE hR (fun j => (valuePos_27 _ _ _ _).le) hM b0Impl fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, a4Impl⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.natDegreeNeEval (a4Impl · e) (hd i).2).trans ?_),
            fun c' => ⟨(nlImpl _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (valuePos_27 _ _ _ _).le (zero_le_one.trans subalgebraInProof_4)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (nlImpl _ (l1 _)).2.1 i).symm
          · exact ((nlImpl _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact submoduleAddSubmonoid.one' (b0Impl j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [castHomEqIffEq, l1, hx, EncArrTopEncData.rangeIdentity_3]),
            le_trans (by simp [maxAbsoluteValue, l1]) (a1.trans (b1Impl j))⟩
        · exact submoduleAddSubmonoid.one' (b0Impl j) ⟨f, (nlImpl f a0).1, a2.trans (nlImpl f a0).2.1.symm, (nlImpl f a0).2.2.trans_le (a3.trans (b1Impl j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have mvPolynomialInProof : 0 ≤ ht κ := (ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2 κ).symm ▸ Finset.sum_nonneg fun _ _ => decreasingByNonneg _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → toLexInProof g M) + N * ρ) * a) ≤ iteratedTower 8 N :=
    ((Le.mvPolynomialOfNat (by omega)).add (Le.mul Le.ackBound (Le.add (fun _ => hn) ((((Le.subInProof_2 hTransLeIdentity_10).cardInProof_13.cardInProof_12 (Le.subInProof_2 h.cardBound_263.2.2.2.2.2)).add
      ((Le.subInProof_2 le_rfl).mul (Le.subInProof_2 hTransLeIdentity_10))).mul (Le.mvPolynomialOfNat (by omega))))) : Le 8 N _) h.factorialBound
  generalize n + (Fintype.card (Fin ρ → toLexInProof g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := decreasingByLeOne (k := k)
  change decreasingByInProof (2⁻¹ : k) + ∑ i, decreasingByInProof (κ i) + 1 ≤ _
  rw [← ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2, Nat.cast_ofNat]
  linarith
theorem heightLogHeight [NumberField k] (hN : ContainsSpecialLinearImpl N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (ContainsSpecialLinearPtsCondition : 0 ≤ Y) {y : β → k}
    (h : ∀ i, decreasingByInProof (y i) ≤ iteratedTower 8 N * Y) : ht y ≤ iteratedTower 9 N * Y := by
  rw [ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.subInProof_2 c).mul (fun _ => le_rfl) : Le 9 N _) hN)) ContainsSpecialLinearPtsCondition

theorem subgroupInProof_5 : AddSubgroupRowCondition := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, hJImpl⟩ mvPowerSeriesPderiv hc fr hY
  obtain ⟨c1, -, c3Impl, ofNatCond, ofNatCond_2, -⟩ := h.cardBound_263
  have mvPolynomialInProof : 0 ≤ ht κ := (ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2 κ).symm ▸ Finset.sum_nonneg fun _ _ => decreasingByNonneg _
  refine heightLogHeight h.factorialBound c3Impl (by linarith) fun χ => ?_
  rw [← div_one (D.adjugateEqDet _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := iteratedTower 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.ackBound : Le 5 N _) h.factorialBound)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, AdImpl v .inl (Sum.elim D.x (D.rangeIdentity_3 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun hJImpl j) i).symm⟩⟩
  have a1 := powDistinct_5 v H h1 0 (h1 0)
  have a2 := powDistinct_5 v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := powDistinct_5 v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : MatrixPosDefCondition_4 (iteratedTower 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (MixedSiegelBounds.H.MatrixPosDefCondition_4.mprInProof fun o _ => (MixedSiegelBounds.H.MatrixPosDefCondition_4.int ((h.e χ).2 o)).mul ((h.sq _).1.supportEqAlgebraMap _)).existsCharZeroIsAlgClosed.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.ackBound (Le.subInProof_2 le_rfl) : Le 1 N _) h.factorialBound))
  have a4Impl := MixedSiegelBounds.H.algebraMapLePow_2 _ k v E _ (fun p : Ox r × _ => mvPowerSeriesDegree D.ζ D.u (fun b => D.submoduleInProof (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.factorialBound.mapDomainEqDegree 1) (ofNatCond.trans (SiegelOptimalBounds.xBound 1 N)) s hE h2 fun p =>
      finCasesExacts_2 (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (mvPowerSeriesPderiv ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := normStrictBound_2 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 a4Impl
    (SiegelOptimalBounds.addIdentity_19 3 1 N).le
  refine ⟨?_, (map_one v).le.trans b3Impl⟩
  rw [← hc c, pow_succ', mul_assoc, EncArrTopEncData.adjugateEqDet, sub_eq_add_neg]
  refine hE.add b1Impl (le_trans (le_of_eq (congrArg v ?_)) b2Impl)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem uniformBoundsArtinLSeries : ArtinLSeriesImpl := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y submoduleInProof_24 matrixInProof_26 fr hY
  obtain ⟨c1, c2, -⟩ := h.cardBound_263
  rw [Fintype.card_sum] at c1
  have mvPolynomialInProof : 0 ≤ ht κ := (ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2 κ).symm ▸ Finset.sum_nonneg fun _ _ => decreasingByNonneg _
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 submoduleInProof_24)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ : ∃ Ω : elimAddCases g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.submoduleInProof (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : expSym M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.rangeIdentity_3 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cbImpl, m, inj, hcb⟩ : ∃ cbImpl : (Fin (ρ + 1) → k) → D.expSymElim → k, (∀ x, cbImpl x ∈ W) ∧ (∀ x, cbImpl x = 0 → x = 0) ∧
      ∀ x j, cbImpl x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have oneMemPow : ∀ x p, D.submoduleInProof (cbImpl x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [EncArrTopEncData.submoduleInProof, hcb, dotProduct, mvPowerSeriesPderiv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have powBoundInProof : ∀ x c χ, D.rangeIdentity_3 (cbImpl x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [EncArrTopEncData.rangeIdentity_3, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have oneBound : ∀ δ ∈ W, D.submoduleInProof δ = 0 → ∀ c χ, D.rangeIdentity_3 δ (c, χ) = D.rangeIdentity_3 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.rangeIdentityEqSubmodule_2 c χ).elim fun J e => sub_eq_zero.1 ((e δ (matrixInProof_26 δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.submoduleInProof (cbImpl x) = 0 := funext fun p => (oneMemPow x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.j1Impl c o a).elim fun J e => (e _ (matrixInProof_26 _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((oneBound _ (m x) z c χ).trans ((powBoundInProof x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.inrNeZero_2 c χ))
  have key : ∀ I : Fin (ρ + 1) → elimAddCases g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI hNeInProof c => by
    refine matrixIdentity_431 ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) hNeInProof
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.rangeIdentityEqSubmodule_2 c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, mvPowerSeriesPderiv, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (matrixInProof_26 _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : decreasingByInProof (0 : k) ≤ iteratedTower 8 N * Y := le_trans (by simp [decreasingByInProof]) (mul_nonneg (Nat.cast_nonneg _) ContainsSpecialLinearPtsCondition)
  obtain ⟨x, x0, x1, x2Impl⟩ | ⟨Z, J, y1Impl, y2⟩ := hNonsingInvMulIdentity.valuationBound_15 k {z | decreasingByInProof z ≤ iteratedTower 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases n2Impl : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [n2Impl, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, matrixInProof_26 _ (B i).2⟩) n2Impl fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → elimAddCases g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, mvPowerSeriesPderiv p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) n2Impl c]
      exact ⟨fin I, fin I'⟩
  · have z : D.submoduleInProof (cbImpl x) = 0 := funext fun p => (oneMemPow x p).trans (x1 p)
    exact .inl ⟨cbImpl x, m x, fun e => x0 (inj x e), z, h.valueEqZero_1119 z, heightLogHeight h.factorialBound ((Nat.le_add_left _ _).trans c1) ContainsSpecialLinearPtsCondition
      fun ⟨c, χ⟩ => by rw [oneBound _ (m x) z, powBoundInProof]; exact x2Impl χ⟩
  · exact .inr ⟨ρ, fun i => cbImpl fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (oneMemPow _ _).trans (congrFun (congrFun y1Impl j) i)⟩, heightLogHeight h.factorialBound c2 ContainsSpecialLinearPtsCondition fun p => by rw [oneMemPow]; exact y2 p 0⟩
end MixedSiegelBounds.ThetaHeightBounds
