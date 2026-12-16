import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ProdUnivOneIsNonarchimedean
set_option autoImplicit false

namespace CanonicalHeights.P.SymMulLtMulIffLeftTheory
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : matrixInProof_18 ι}
theorem isUnitComap (c : MatrixAckData x L) (φ : G →+ T) : MatrixAckData (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem integralBound (c : MatrixAckData x L) (s : Q →+* Q) : MatrixAckData (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, tendstoGtAtTop, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 tendstoGtAtTop, funext fun p => ?_⟩
  have u : evalEqSum (optionEquivLeftEqZero 2 (s ∘ x a)) (optionEquivLeftEqZero 2 (s ∘ x b)) = s ∘ evalEqSum (optionEquivLeftEqZero 2 (x a)) (optionEquivLeftEqZero 2 (x b)) := funext fun w => by simp only [evalEqSum, optionEquivLeftEqZero, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [evalEqSum, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem idealEqLog {k : intermediateFieldAlgebraicNumbers_2} {z : ι → Q} (n : z ≠ 0) (h : subringMvPolynomial_3 k z) : ∃ y o, subalgebraInProof k y ∧ IdealIndRenameBindData z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : YPairCondition) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (ackMembership (evalEqSum y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (evalEqSum y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem logHeightLeFinrank_2 (idealInProof_2 : FactorialAckCondition) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ mapDomainEqDegree 1 R ≤ B ∧ mapDomainEqDegree 1 (R * R) ≤ B ∧ mapDomainEqDegree 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ mapDomainEqDegree 5 R := by
  obtain ⟨t1, t2, t3Impl, univPiFinset, -⟩ := idealInProof_2
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ mapDomainEqDegree 1 R := (sq R).ge.trans ((finrankEqSubmodule (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (t3Impl 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (univPiFinset 1 1 R)
  have e := (t3Impl 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : mapDomainEqDegree 1 (R * R) ≤ mapDomainEqDegree 3 R := d
  generalize mapDomainEqDegree 3 R = A at a b d e
  generalize mapDomainEqDegree 5 R = E at e
  generalize mapDomainEqDegree 1 (R * R) = a₂ at d
  generalize mapDomainEqDegree 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, powBoundInProof_842 (by omega), (pow_mul A A 4).ge.trans ((finrankEqSubmodule (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end CanonicalHeights.P.SymMulLtMulIffLeftTheory

open CanonicalHeights.P.SymMulLtMulIffLeftTheory Module Matrix in
theorem CanonicalHeights.P.canonicalHeights_13 (idealInProof_2 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (aevalEqSpan : CanonicalHeights.SubmonoidCondition) (canonicalHeights_14 : CanonicalHeights.SubmoduleCardCondition_9) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) (sep : CanonicalHeights.PolynomialNatDegreeCondition) (minpolyIdentity : CanonicalHeights.CharZeroCardCondition) (canonicalHeights_12 : CanonicalHeights.SubringMonomialFinrankCondition) (matrixMembership : CanonicalHeights.FinrankValuationConditionCondition) : CanonicalHeights.InjectiveSubringMonomialCondition := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, starIdentitySubEqAddNeg, b⟩ := minpolyIdentity ι T D k R β x ξ τ m
  obtain ⟨⟨-, q1Impl⟩, q2Impl⟩ := canonicalHeights_12 ι T D k R β x ξ τ m L E e
  have g := matrixMembership ι T D k R β x ξ τ m L E e
  have c := e.expIdentity
  have ofNatCond_2 : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := logHeightLeFinrank_2 idealInProof_2 (c := Fintype.card ι) (R := R) ofNatCond_2
  have ch := fun (s : Q ≃ₐ[K] Q) p => canonicalHeights_14 ι ι G _ _ _ _ 1 1 p S (isUnitComap c (ψ.comp (ρ s).toAddMonoidHom)) (integralBound (isUnitComap c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at cardGt ch
  generalize ht (co L E) = η at q2Impl g h0 b
  generalize mapDomainEqDegree 3 R = a₃ at q2Impl g s4Impl
  generalize mapDomainEqDegree 1 R = a₁ at b s2
  generalize mapDomainEqDegree 5 R = a₅ at synthInstanceCheckSynthOrder ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ subringMvPolynomial_3 k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact starIdentitySubEqAddNeg⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((proveClosedDistanceConstraints ι T x L c).2 k e.subalgebraInProof_26 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((proveClosedDistanceConstraints ι T x L c).2 k e.subalgebraInProof_26 _ _ starIdentitySubEqAddNeg p.2).2⟩
  have ws : ∀ a : submoduleInProof_6 S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o y1Impl y2 hRLeY using fun a : submoduleInProof_6 S n => idealEqLog (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((q2Impl _).trans (add_le_add
    ((ql G (fun a => subringMonomial (ht ∘ x) (ψ a)) ⟨fun _ => q1Impl.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact q1Impl.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, pairIdentity, f1, f4⟩ := detIdentity_2 k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => aevalEqSpan _ (ι × ι) (F σ) (R * R) _ (fun a => evalEqSum (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans ofNatCond_2))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (y1Impl a p.1)).1 ((f1 σ).2.2 _ (y1Impl a p.2)).2,
      (hb hk (hRLeY a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize mapDomainEqDegree 1 (R * R) = a₂ at sp s3Impl
  obtain ⟨N, inlInr_2, submoduleMatrix, N2⟩ := existsLogAbsoluteValue g (existsMvPolynomialAeval sp)
  refine ⟨N, inlInr_2, submoduleMatrix.trans ((le_trans (add_le_add le_rfl ?_) (ackBound (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 s3Impl) (Nat.cast_le.2 s4Impl) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast cardGt) (by exact_mod_cast synthInstanceCheckSynthOrder)))), fun v u e' s r a p r1 tendstoGtAtTop z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 pairIdentity) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, f5⟩ := f4 s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have subIsSymm := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => f5 _ (y1Impl a l)
  simp only [fs] at subIsSymm
  have isUnitEqMul : evalEqSum (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => evalEqSum (y a) (s ∘ y a)) := evalIdentity_3 fun φ d => (matrixEqOne_4 φ _).symm.trans (z 1 _ fun a' l =>
    (matrixEqOne_4 φ _).trans ((prodEqMul φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (prodEqMul φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : evalEqSum (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • evalEqSum (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : evalEqSum (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, tendstoGtAtTop, map_zero, sub_zero, map_zero])
    fun l l' => mulStrictBound_2 (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (subIsSymm (l, l') (l', l) (fun a d => ?_) _ isUnitEqMul nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [evalEqSum, Function.comp_apply, hRLeY, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
