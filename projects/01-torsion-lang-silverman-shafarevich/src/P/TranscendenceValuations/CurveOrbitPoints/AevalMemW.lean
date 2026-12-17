import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.CurveOrbitPoints.PermVecMulVecMul
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial hiding funext
open IntermediateField FunctionFieldHeights
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero cardinalLeTrdeg cardinalBound)
open ProjectiveDynamics.FramePlaceDimDimData (Lift MvPolynomialAevalCondition DifferentiableOnIccCondition opt integralElemMemRangeOfAlgClosed)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem evalIdentity_295 (hx : AlgebraicIndependent κ x) (a b : τ → addSubmonoidInProof κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : addSubmonoidInProof κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, a4Impl, ackBound_2⟩ := p
    obtain ⟨N', D', n', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul b2Impl).add (a2.mul b1Impl), a2.mul b2Impl, mul_ne_zero a3 b3Impl, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← a4Impl, ← b4Impl]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← ackBound_2 y (left_ne_zero_of_mul z), ← pointSubmoduleLePow y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, a4Impl, ackBound_2⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, a4Impl, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, ackBound_2 y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem valueNonpos_19 (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → addSubmonoidInProof κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have b0Impl : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (b0Impl j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := b0Impl j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (b0Impl j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem iEqJ_12 {p : addSubmonoidInProof κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → addSubmonoidInProof κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! casesZero hn using h
  let G : ℕ → addSubmonoidInProof κ 2 := fun n => (fun g => g * casesZero g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * casesZero (G n) := fun n => Function.iterate_succ_apply' _ n _
  have g0Impl : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ casesZero (G j) ∣ casesZero (G i) := fun i j ijImpl z => (hn _ (g0Impl j)).2.2 (z.trans (by
    clear z
    induction j, ijImpl using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => casesZero (G n), fun i => ⟨(hn _ (g0Impl i)).1, (hn _ (g0Impl i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (g0Impl i)).1.associated_of_dvd (hn _ (g0Impl j)).1 z).symm.dvd)⟩
theorem existsIsAlgClosedAlgebraic (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (addSubmonoidInProof κ 2) (frameInProof κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := frameInProof κ)).algebraMap_comp
    (A := AlgebraicClosure (frameInProof κ))
  exact ⟨AlgebraicClosure (frameInProof κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem pullInProof_9 [IsAlgClosed κ] (isRelPrimeBind : IsAlgClosedPrimeCondition_6) {f : EncPrimrecCondition κ 2} {A : addSubmonoidInProof κ 2} (p : SubElimCondition f A) : SubElimCondition f (f.pull A) :=
  ⟨(f.pullEqTotalDegree p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (isRelPrimeBind.1 κ 2 f).1 E e1
    obtain ⟨q, m, q1Impl, q2Impl⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, q1Impl, ?_⟩
    rw [EncPrimrecCondition.addEqPullDPos, EncPrimrecCondition.pullDPosEqPull, EncPrimrecCondition.addEqPullDPos_2, EncPrimrecCondition.pullDPosEqPull, EncPrimrecCondition.ackMembershipIdentity_2, EncPrimrecCondition.ackMembershipEqA]
    exact (c2 _).2 q2Impl⟩
theorem notAlgebraicIndependent_6 {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (cardinalLeTrdeg W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem aevalMemW (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (totalDegreeEqAeval x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : addSubmonoidInProof κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have w1Impl : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have w2Impl : ∀ a : addSubmonoidInProof κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    ValuationHeightToolkit.aevalMemA W.toSubfield.toSubring w1Impl fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (cardinalBound _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← FunctionFieldHeights.mvPolynomialIdentity_14 p, ← FunctionFieldHeights.mvPolynomialIdentity_14 q]
    exact div_mem (w2Impl a) (w2Impl b)

end
end ProjectiveDynamics.CurveOrbitUltraproduct
