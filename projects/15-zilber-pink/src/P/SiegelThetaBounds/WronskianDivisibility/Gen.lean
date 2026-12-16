import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelThetaBounds.WronskianDivisibility.EqZeroOfVecMulEqZeroPderiv
import P.SiegelThetaBounds.WronskianDivisibility.IsSymmSubCondition
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.RangeIsAlgClosedCondition
open Matrix MvPolynomial PureShimura ValInvImpTheory PureShimuraBounds.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) (n : Fintype.card ι ≤ R) (h : ElimCardValuationSubringCondition R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, matrixInProof_9 (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : mulIdentity (cardGt factorialBoundIdentity) (Fintype.card ι) 0 := ⟨n⟩
  have := (logDet.subringLinearMap (s := cardGt factorialBoundIdentity) h).comp
  have := ((ForAllDataInProof.colLeSpan Unit ι (A 1 R) (fun p => Z p.2) () (factorialBound factorialBoundIdentity) (containsSpecialLinearIntermediate factorialBoundIdentity _) (powIdentity_2 n) (addSubmonoidImp factorialBoundIdentity)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [addIdentity_4] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : MvPolynomialCardCondition := fun κ τ _ _ Z u R factorialBoundIdentity n h c ⟨P, p0, p1⟩ => by
  have : mulIdentity (cardGt factorialBoundIdentity) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : mulIdentity (cardGt factorialBoundIdentity) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (logDet.subringLinearMap (s := cardGt factorialBoundIdentity) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (factorialBound factorialBoundIdentity) (powIdentity_2 (by omega)) (addSubmonoidImp factorialBoundIdentity) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq addIdentity_4)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact aevalIdentity_5 (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem hasSumGtSum : MatrixConditionSubmoduleCondition := fun Ω _ _ N submoduleInProof_30 _ ι _ G b Z R j P Q factorialBoundIdentity n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, AevalIsDomainCondition submoduleInProof_30 G b P Q ↔ eval (fun t => submoduleInProof_30.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * jt submoduleInProof_30 a (G t) = ∑ r, aeval G (Q t r) * jt submoduleInProof_30 a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G submoduleInProof_30.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := factorialBound (j := 10) factorialBoundIdentity
  obtain ⟨P', Q', u, x0, x1⟩ := subIsSymm (𝓕 := {f : MvPolynomial ι ℂ // matrixInProof_9 (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (factorialBound (j := 1) B) (powIdentity_2 (powIdentity_2 (by omega))) (powIdentity_2 (powIdentity_2 (by omega))) (powIdentity_2 (powIdentity_2 (by omega))) (PureShimuraBounds.K.P.eqvAddSubmonoid h (powIdentity_2 (powIdentity_2 le_rfl)))
    (fun t => coeffGtLePow (a0 t) (powIdentity_2 (powIdentity_2 le_rfl))) (fun f t => AckLeAckLtAckRightTheory.matrixInProof_46 (primePadicAlgCl_2.matrixDerivative f.2.1 (PureShimuraBounds.K.P.starIdentity B) t) (((cardGt B).mulEqDiagonal 0 4).trans (cardGtMvPolynomial B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (evalIdentity_35 submoduleInProof_30 c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [addIdentity_4, addIdentity_4] at u
  exact ⟨P', Q', ⟨AckLeAckLtAckRightTheory.matrixInProof_46 u.1 (monotoneIterateOfIdLeLtAckRightLe (by decide)), fun t r => AckLeAckLtAckRightTheory.matrixInProof_46 (u.2 t r) (monotoneIterateOfIdLeLtAckRightLe (by decide))⟩, pj.2 ⟨x0, fun t a =>
    evalEqZero_21 submoduleInProof_30 c hG d (fun J k f => gen factorialBoundIdentity (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end PureShimuraBounds.submoduleInProof_11.RangeIsAlgClosedCondition
