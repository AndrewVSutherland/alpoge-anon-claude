import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.TendstoPowAtTopAtTopOfOneLtToLinearMap
import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.UltraproductPlaces.SubmoduleMatrixEqFinrank
set_option autoImplicit false

open MvPolynomial Matrix CanonicalHeights.P.IsLeAddDivTheory in
open ValuationHeightToolkit (colLeSpan affineHeightImpl modularFormCard) in
open UniformBoundedness (eNNRealIdentity) in
theorem CanonicalHeights.P.canonicalHeights_8 (mulMemOfReal : SmallPointsDescentNumberField.MatrixAckCondition) (he : CanonicalHeights.supportMonomial_2) (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (mod : CanonicalHeights.CharZeroCardCondition) (canonicalHeights_12 : CanonicalHeights.SubringMonomialFinrankCondition) : CanonicalHeights.NumberFieldMatrixCondition_24 := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω hGt_39 AlgebraicIndependentCardCondition hF dg totalDegreeIffEval lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨fderivGt, up⟩ := canonicalHeights_12 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, l2Impl⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have n2Impl : M + 4 ≤ κ := by omega
  have toNNRealSubmodule : β ≤ κ := by omega
  have powBoundInProof_3 : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, affineHeightImpl z = ht z := fun z =>
    (ValuationHeightToolkit.affineHeightEqLogHeight_2 (modularFormCard.gen z) fun i => ⟨z i, modularFormCard.genMembership z i⟩).trans (he _ _ (algebraMap (modularFormCard.gen z).F Q) fun i => ⟨z i, modularFormCard.genMembership z i⟩).symm
  obtain ⟨F', f1, f2, f3Impl⟩ := existsMvPolynomialIdeal ε (y := fun a => g (x a)) AlgebraicIndependentCardCondition hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, eNNRealIdentity F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have y0Impl : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.expIdentity.ne a)
  obtain ⟨p1, p2, p3Impl⟩ := mNePolynomial A m.mNePolynomial
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (UniformBoundedness.subringInProof_4 M Q), ValuationHeightToolkit.Hom I ∧ ∀ P, P ∈ I ↔ AevalNormCondition (A ∘ x) P :=
    ⟨UniformBoundedness.KillingFormToSubmoduleCondition.valuationBound_4 (Set.range (A ∘ x)), UniformBoundedness.KillingFormToSubmoduleCondition.homogeneousComponentMemValuation _, fun P => UniformBoundedness.KillingFormToSubmoduleCondition.valuationBoundIffEval.trans Set.forall_mem_range⟩
  have oneMemPow : ∀ a (c : Q), I ≤ colLeSpan Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have powBoundInProof : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    aevalEqRange A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans toNNRealSubmodule)
  have oneBound : ∀ z, I ≤ colLeSpan Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => powBoundInProof z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, zilberPinkConjectureEqToL⟩ := submoduleMatrixEqFinrank hI n1 li fun P a => (v P).2 fun z c => a _ (oneMemPow z c)
  have nd : ∀ z : SmallPointsDescent.SubmoduleSubringCarrier M, I ≤ colLeSpan Q z → eNNRealIdentity F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := oneBound z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (y0Impl _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : SmallPointsDescentNumberField.IsSymmSubCondition M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, zilberPinkConjectureEqToL, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (oneMemPow _ _ a)), nd⟩, rfl, rfl⟩
  have valuationBound : S.PrimrecConstCondition := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := CanonicalHeights.P.IsLeAddDivTheory.mvPolynomialEqZero_21 (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases LatticeSubmoduleCondition : aeval x Q = 0
    · rw [LatticeSubmoduleCondition, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := p3Impl P Q n c (fun u => LatticeSubmoduleCondition (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [colLeSpan, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ LatticeSubmoduleCondition]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ LatticeSubmoduleCondition, ← mul_assoc])))
    rw [(div_eq_iff LatticeSubmoduleCondition).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact UniformBoundedness.ModelEmbZetaZetaData.aevalMemSubmodule_4 t1 x⟩
  let π : SmallPointsDescentNumberField.matrixInProof_40 := ⟨⟨k₁, inferInstance⟩, ω, IsLeAddDivTheory.ackMembership k₁ dg⟩
  have H := @mulMemOfReal π M d 4 κ S powBoundInProof_3
  generalize ack 7 κ = B at H totalDegreeIffEval lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, SmallPointsDescentNumberField.submoduleInProof_25 (eNNRealIdentity S.F) 4 l (c • A (x a)) ↔ l * subringMonomial (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← idealInProof A hk ql fderivGt up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), subringMvPolynomial_3 k₁ (g (x a)) → l * subringMonomial (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (y0Impl a), oneMemPow _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨n2Impl, fun z h => by obtain ⟨a, c, rfl⟩ := powBoundInProof z h; exact oneMemPow a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, UniformBoundedness.MatrixMvPolynomialCondition_3.pushIdentity_2 S.maps a.2.1, fun j => ⟨⟨_, f3Impl z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, SmallPointsDescentNumberField.submoduleInProof_25.aevalIff⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => UniformBoundedness.KillingFormToSubmoduleCondition.mvPolynomialIdentity_11 c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.expIdentity.ne totalDegreeIffEval b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ valuationBound fun z a => by
    obtain ⟨b, c, rfl⟩ := oneBound z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, ValuationHeightToolkit.affineHeightIdentity _ c0, hh, hA, IsLeAddDivTheory.existsEncArr hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := pNeNatDegree_2 A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
