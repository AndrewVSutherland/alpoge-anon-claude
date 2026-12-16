import P.SiegelModularVarieties.TangentSpaceHeights.SepWithReducibleAndInstances
import P.SiegelModularVarieties.TangentSpaceHeights.SupportLeUniv

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Height
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : snocLast} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {supportLeLog : ValuationSubring ℂ → Prop} {t : ℝ}

theorem singleEqAeval {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    natDegreeBound z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [natDegreeBound, Pi.single_apply]

theorem finrankIdentity (matrixInProof_17 : H.MvPolynomialContainsSpecialLinear_2 (iteratedTower 20)) (h : mvPolynomialInProof_2 X Y (Sum.elim κ x)) (hW : submoduleInProof_3 k supportLeLog t) : FinrankAbsoluteValueCondition (submoduleInProof_86 (iteratedTower 4 X) κ x) x supportLeLog
    (2 * ht (Sum.elim κ x) / Y + iteratedTower 20 Y * (logDiscr_2 k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d logLeNatAbs s y y' ha hρ hd y0Impl hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.valuationConditionIff .inl
  have toNNRealInProof_4 := (h.factorialBound.mapDomainEqDegree 4).mono h.le
  have one : 1 ≤ iteratedTower 40 Y := le_trans (by norm_num) (toNNRealInProof_4.mapDomainEqDegree 40)
  have inj := injectiveInProof_55 c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : submoduleInProof_86 (iteratedTower 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.toPIdentity v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.toPIdentity (submoduleMembership_36 (submoduleBound_17 h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, submoduleMembership_22.2 (e.symm ▸ submoduleBound_17 h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (fderivEqZero z I' P s)
  have zMod_11 : ∀ j, Sum.elim (z ∘ I') z ∘ elimIdentity_3 .inl (.inr j) = z ∘ elimIdentity_3 I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, B1Impl, g⟩ := OptimalSubvarieties.ThetaGaloisOrbits.K.addGtCard (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ submoduleInProof_186 (iteratedTower 4 X) z := hz ▸ submoduleMembership_22.1 (hd i)
      refine (sumIdentity_426 c1.sep (fun j => m1 _ (submoduleRename (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * fderivEqZero z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact y0Impl (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs hvImpl => by
      subst hz
      obtain ⟨Q, q1Impl, q2Impl⟩ := hl v
      obtain ⟨I, i1Impl, i2Impl, i3Impl⟩ := matrixNeLog_3 ha v logLeNatAbs x d s y0Impl hs hvImpl (fun j hj e => (q1Impl j hj e).1) q2Impl
      refine ⟨fun j => .inr (I j), fun j => logLeNatAbs (I j), i2Impl, fun j => q1Impl _ (i1Impl j), le_trans (le_of_eq ?_) i3Impl⟩
      refine (elimEqSum_2 n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (maxIdentity_7 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (maxIdentity_7 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := matrixInProof_17 _ _ (fun j => rename (elimIdentity_3 .inl (.inr j)) (P j)) Y toNNRealInProof_4 (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.subInProof_2 cd) (.subInProof_2 hc)) h.factorialBound) h.le)
    (fun j => submoduleRename ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, zMod_11, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (elimIdentity_3 .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ elimIdentity_3 I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← singleEqAeval, renameEqAeval_2, zMod_11]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (renameEqAeval_2 (V s) _ _ _).trans (by
        simp only [zMod_11, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, fderivEqZero]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (indepInProof_5 (indepInProof_19 c1.ind (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by norm_num) Y)) fun _ => rfl) A B A1 B1Impl
  have d0 := finrankStrictBound_2 (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [elimEqSum_2] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, elimEqAdd_6, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (logIdentitySumMapLe z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact logIdentitySumMapLe κ (injectiveInProof_55 c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (logDiscr_2 k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [decreasingByInProof, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem subMembershipLeAck {K X : ℕ} (h : ContainsSpecialLinearImpl X) : 4 * iteratedTower K X * iteratedTower 16 X ≤ iteratedTower (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .ackBound (.subInProof_2 (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (Nat.le_add_right K 16) X)))
    (.subInProof_2 (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (Nat.le_add_left 16 K) X)) (h.mapDomainEqDegree _)).trans_eq ?_
  rw [SiegelOptimalBounds.addIdentity_19]; congr 1; omega
theorem logBound_20 {K X P c n : ℕ} (h : ContainsSpecialLinearImpl X) (h2 : X ≤ iteratedTower ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * iteratedTower K X * (iteratedTower 20 (iteratedTower (4 + (K + 26)) X) + 2 + X) ≤ iteratedTower ((K + 99) * (2 ^ n + 1)) P := by
  have b1Impl := (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (show K ≤ 4 + (K + 26) by omega) X).trans (SiegelOptimalBounds.xBound 20 _)
  have b2Impl := (SiegelOptimalBounds.xBound K X).trans b1Impl
  refine (Le.add (j := 3) .ackBound (Le.mul (j := 2) (Le.mul (j := 1) .ackBound (.subInProof_2 b1Impl)) (Le.add (j := 1)
    (Le.add (j := 0) (.subInProof_2 le_rfl) .ackBound) (.subInProof_2 b2Impl))) ((h.mapDomainEqDegree _).mapDomainEqDegree 20)).trans ?_
  rw [SiegelOptimalBounds.addIdentity_19, SiegelOptimalBounds.addIdentity_19]
  refine (SiegelOptimalBounds.succPowLePowRightLe _ h2).trans ?_
  rw [SiegelOptimalBounds.addIdentity_19, mul_add (K + 99), mul_one, add_comm]
  exact SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem normStrictBound_2 {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (p3Impl : 1 ≤ d) (primrecGtPair : 0 ≤ c) (primrecGt : 0 ≤ h) (mulVecAddMulVecSmul : 0 ≤ z)
    (mvPolynomialInProof : 0 ≤ k) (x0 : 0 ≤ X) (ContainsSpecialLinearPtsCondition : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ ContainsSpecialLinearPtsCondition two_pos]
    linarith [mul_le_mul_of_nonneg_left a mvPolynomialInProof, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg primrecGtPair p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 mvPolynomialInProof]

theorem existsNumberFieldMvPolynomial (matrixInProof_17 : H.MvPolynomialContainsSpecialLinear_2 (iteratedTower 20)) (hW : submoduleInProof_3 k supportLeLog t) {measureInProof_22 : Type} [Fintype measureInProof_22] (e : measureInProof_22 → ν) {P n K : ℕ} (hP : ContainsSpecialLinearImpl P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (instProperSpaceMatrix : n ≤ P) (inj : ∀ v ∈ submoduleInProof_186 P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → mvPolynomialInProof_2 X Y (Sum.elim κ x) → FinrankAbsoluteValueCondition (submoduleInProof_86 (iteratedTower 4 X) κ x) x supportLeLog B →
      ht κ + (logDiscr_2 k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ iteratedTower K X * B) :
    ht (x ∘ e) ≤ iteratedTower ((K + 99) * (2 ^ n + 1)) P * (ht κ + (logDiscr_2 k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := mulEqDiagonal (Sum.elim κ x) (K + 26) hP (m.trans instProperSpaceMatrix)
  obtain ⟨p1, p2, -⟩ := logDiscrNonneg k hW
  have p3Impl : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v hvImpl => inj v (submoduleBound_17 (h1.trans (SiegelOptimalBounds.xBound _ _)) hvImpl)
  rw [Sum.elim_comp_map, elimEqAdd_6 (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (subMembershipLeAck (K := K) s.factorialBound)
  have n2Impl := (Nat.cast_le (α := ℝ)).2 (logBound_20 s.factorialBound h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 n2Impl
  exact (normStrictBound_2 p1 p2 p3Impl (ht0Impl κ) (ht0Impl _) (ht0Impl _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.factorialBound.mapDomainEqDegree _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.factorialBound.mapDomainEqDegree _).mapDomainEqDegree 20))) n1 a (h X _ _ h1 s (finrankIdentity matrixInProof_17 s hW))).trans (mul_le_mul_of_nonneg_right n2Impl (by linarith [ht0Impl κ]))

end MixedSiegelBounds.ThetaHeightBounds
