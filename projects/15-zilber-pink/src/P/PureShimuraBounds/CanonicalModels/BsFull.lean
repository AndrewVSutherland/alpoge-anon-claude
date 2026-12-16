import P.PureShimuraBounds.CanonicalModels.CenterInvariant
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.OfRealHomAddConj
import P.PureShimuraBounds.CanonicalModels.EvalNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LieRelIndexTheory
open PureShimura Matrix MvPolynomial PureShimuraBounds.K
open SiegelModularVarieties (IdealIndRenameBindData)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff maxIdentity)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem relIntermediateField (g : submoduleCompletion F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (ValInvImpTheory.up h l).trans (g.le R)
theorem relIntermediateFieldGt {α : Type} [LstSubgroupCondition ℂ α] (l : 1 ≤ R) (i) : ElimCardValuationSubringCondition R fun x : α => LstSubgroupCondition.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := intermediateFieldInProof_2) (P.co (P.addSubmonoidGtA l) i) (P.coeffEqSupport (b := (0 : ℂ)) fun _ => AckLeAckLtAckRightTheory.subringCard l) w' x' w x (P.singleSubalgebra e) z)
theorem mulGt_60 (B : ContainsSpecialLinearImpl R) {x : σ → ℂ} {y : τ → ℂ} (h : expAevalIdentity R x) (h' : expAevalIdentity R y) : expAevalIdentity (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨y0Impl, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 y0Impl
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact impOfNatLe (AckLeAckLtAckRightTheory.subringCard_2 (h _) (h' _) (P.starIdentity B)) (AckLeAckLtAckRightTheory.powBoundUnfold B)⟩
theorem matrixInProof_887 {n m : ℕ} (B : ContainsSpecialLinearImpl R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : subalgebraInProof_3 R α) (h : MvPolynomialMatrixCondition ℝ R y) (h' : MvPolynomialMatrixCondition ℝ R z) :
    MvPolynomialMatrixCondition ℝ (A 1 (A 1 (A 1 R))) (matrixInProof_4 α *ᵥ y + z) := fun i => by
  have u : IsAlgebraicSubringCondition (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := impOfNatLe (AckLeAckLtAckRightTheory.sumMembership_3 ((Finset.card_fin n).le.trans (ValInvImpTheory.powIdentity_2 l)) fun k _ =>
    impOfNatLe (AckLeAckLtAckRightTheory.subringCard_2 (P.algebraMapIff_2 (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.starIdentity B)) (AckLeAckLtAckRightTheory.powBoundUnfold B)) (AckLeAckLtAckRightTheory.powBoundUnfold (ValInvImpTheory.factorialBound B))
  have v : IsAlgebraicSubringCondition (A 1 (A 1 R)) (z i.1) := impOfNatLe (h' i) (ValInvImpTheory.powIdentity_2 (ValInvImpTheory.powIdentity_2 le_rfl))
  exact impOfNatLe (AckLeAckLtAckRightTheory.subringCard_3 u v (P.starIdentity (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)))) (AckLeAckLtAckRightTheory.powBoundUnfold (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)))
section
variable [Fintype σ] [Fintype τ]
theorem cardIdentity_14 : contDiffAtEqFderiv ℂ (σ → ℂ) = Fintype.card σ := by
  unfold contDiffAtEqFderiv
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem cardIdentity_32 : contDiffAtEqFderiv ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold contDiffAtEqFderiv
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem mulGt_76 (B : ContainsSpecialLinearImpl R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : ElimCardValuationSubringCondition R C) (z : ElimCardValuationSubringCondition R Z) :
    ElimCardValuationSubringCondition (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := cardIdentity_32.le.trans l
  have q1Impl : addSubmonoidInProof ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.addSubmonoidGtA (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.starIdentity B) (Sum.inl i)
  have q2Impl : addSubmonoidInProof ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), AckLeAckLtAckRightTheory.matrixInProof_46 (AckLeAckLtAckRightTheory.matrixInProof_99 n (AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (P.starIdentity B) _) (AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (P.starIdentity B) _)
      (P.starIdentity B)) (AckLeAckLtAckRightTheory.powBoundUnfold B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := matrixCommuteEq (P.powGt_16 n (cardIdentity_14.le.trans ((Nat.le_add_right _ _).trans l)) (P.starIdentity B) q1Impl c) (ValInvImpTheory.powIdentity_2 (j := 1) (AckLeAckLtAckRightTheory.powBoundUnfold B))
  have d2 := matrixCommuteEq (P.powGt_16 (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.powIdentity_2 (cardIdentity_14.le.trans l')) (P.starIdentity (ValInvImpTheory.factorialBound B)) q2Impl (matrixCommuteEq z (ValInvImpTheory.powIdentity_2 le_rfl))) (AckLeAckLtAckRightTheory.powBoundUnfold (ValInvImpTheory.factorialBound B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => relIntermediateFieldGt (α := (σ → ℂ) × (τ → ℂ)) (P.starIdentity (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem coneImpl (polynomialInProof : MatrixIsCompactCondition) (cardIdentity_2 : ContainsSpecialLinearCardCondition_13) (F : ℕ → ℕ) (g : submoduleCompletion F) : BasisAevalIdentityCondition F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, finsuppStrictBound, pairIdentity, -, full⟩ := bs
  have constantZeroImpl : ContainsSpecialLinearImpl B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := memPtsCastLe (maxIdentity (D := D) l.1 l.2.1) (relIntermediateField g (ValInvImpTheory.finrankEqSubmodule (j := 1) constantZeroImpl (ValInvImpTheory.powIdentity_2 l.2.2) (ValInvImpTheory.finrankEqSubmodule (j := 0) constantZeroImpl (ValInvImpTheory.powIdentity_2 n1) (ValInvImpTheory.coeffEqSupport constantZeroImpl (by decide)))))
  have u := succHG g
  have primrecGtUnpair : B ≤ F (F B) := (u _).trans (u _)
  have hNLeT_2 : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have B2Impl : ContainsSpecialLinearImpl (F (F B)) := le_trans constantZeroImpl primrecGtUnpair
  have e1 : W.existsFderivContDiff D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans primrecGtUnpair))
  have e2 : w ≤ F (F B) := le_trans (by omega) primrecGtUnpair
  have mulLePow : F (F B) * (w + 1) ^ W.existsFderivContDiff D * (W.existsFderivContDiff D + 1) ^ W.existsFderivContDiff D ≤ A (3 + 1) (F (F B)) :=
    ValInvImpTheory.evalGtIdentity B2Impl (ValInvImpTheory.evalGtIdentity (j := 2) B2Impl (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.finrankEqSubmodule (j := 1) B2Impl (ValInvImpTheory.ad (j := 0) B2Impl (ValInvImpTheory.powIdentity_2 e2) (ValInvImpTheory.coeffEqSupport B2Impl (by decide))) (ValInvImpTheory.powIdentity_2 e1)))
      (ValInvImpTheory.finrankEqSubmodule (j := 2) B2Impl (ValInvImpTheory.ad (j := 1) B2Impl (ValInvImpTheory.powIdentity_2 e1) (ValInvImpTheory.coeffEqSupport B2Impl (by decide))) (ValInvImpTheory.powIdentity_2 e1))
  have Z := matrixCommuteEq (cardIdentity_2 D (D.subMembership M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | subgroupEquiv_3 D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans B2Impl ((u _).trans hNLeT_2)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (primrecGtUnpair.trans ((u _).trans hNLeT_2))))
    ((relIntermediateField g mulLePow).trans hNLeT_2) le_rfl (fun i => arithmeticActionIff.2 (pairIdentity i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (polynomialInProof D M w (Fin r) θ l.1 l.2.1 finsuppStrictBound ⟨pairIdentity, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (primrecGtUnpair.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.subringEqOne (F (F (F B))) (hB.le.trans (primrecGtUnpair.trans (u _))) _ _
      (relIntermediateField g (ValInvImpTheory.evalGtIdentity B2Impl (ValInvImpTheory.powIdentity_2 e2) (hj.trans mulLePow))) f (memPtsCastLe L ((u _).trans (u _))) sf h) ((relIntermediateField g le_rfl).trans (matrixEqTrace g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.aevalIdentity_3 y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := relIntermediateFieldGt (α := Fin r → ℂ) ((P.starIdentity constantZeroImpl).trans (matrixEqTrace g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (OptimalSubvarieties.mvPolynomialIdentity_2 q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem bsIdealSpan (lv : PureShimura.F.CanonicalHeightsImpl) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (cl : SubringNumberFieldCondition) (F : ℕ → ℕ) (g : submoduleCompletion F) : SubringValCondition_2 F :=
  fun ld cn D D' α z M' R sd flagInProof_2 l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, hLiftIdentity_2, q0, idealSpan_3, G⟩ := ld D D' α z M' R sd flagInProof_2 l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, finsuppStrictBound, pairIdentity, -, full⟩ := bs
  obtain ⟨⟨finiteSet, b', -⟩, -, hValueEqZero_32, -, -⟩ := bs'
  have valueEqZero_22 := maxIdentity (D := D) l.1 l.2.1
  have singleMembership : Γ.relIndex (D.subMembership M) ≠ 0 := fun e => hLiftIdentity_2.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right valueEqZero_22.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right valueEqZero_22.1 hLiftIdentity_2.2.1.ne').trans hLiftIdentity_2.2.2
  have u := succHG g
  have mvPolynomialInProof_95 := u R
  have wittVector : R ≤ F (F (F R)) := mvPolynomialInProof_95.trans ((u _).trans (u _))
  have hSupportEqSumLeCardNsmul : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have hEquivIdentity_8 : R ≤ F^[9] R := matrixEqTrace g (j := 0) (by decide) R
  have B : ContainsSpecialLinearImpl (F R) := le_trans sd.1 mvPolynomialInProof_95
  have bbImpl : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := ValInvImpTheory.powIdentity_2
  have L : InvariantKernel.MatrixZModCondition D (Γ ⊓ D.subMembership M) (F (F R)) := ⟨inf_le_left.trans hLiftIdentity_2.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero hLiftIdentity_2.2.1.ne' valueEqZero_22.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (relIntermediateField g (ValInvImpTheory.evalGtIdentity (j := 2) B (bbImpl hLiftIdentity_2.2.2) (valueEqZero_22.2.2.trans (ValInvImpTheory.finrankEqSubmodule (j := 1) B (bbImpl (l.2.2.trans mvPolynomialInProof_95))
      (ValInvImpTheory.finrankEqSubmodule (j := 0) B (bbImpl (sd.2.1.1.trans mvPolynomialInProof_95)) (ValInvImpTheory.coeffEqSupport B (by decide)))))))⟩
  obtain ⟨d, hd, mulLePow⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.subMembership M) + w * (Γ.relIndex (D.subMembership M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.ad (j := 2) B (ValInvImpTheory.evalGtIdentity (j := 1) B (ValInvImpTheory.evalGtIdentity (j := 0) B (bbImpl (by omega)) (bbImpl (by omega))) (bbImpl m1))
      (ValInvImpTheory.evalGtIdentity (j := 1) B (bbImpl (by omega)) (ValInvImpTheory.evalGtIdentity (j := 0) B (bbImpl m1) (bbImpl (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact relIntermediateField g (ValInvImpTheory.evalGtIdentity (j := 0) sd.1 (ValInvImpTheory.powIdentity_2 (by omega)) (ValInvImpTheory.powIdentity_2 (by omega)))
  have Z := matrixCommuteEq (cl _ (Fin r × Fin r') {y | subgroupEquiv_3 D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (matrixInProof_4 α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (wittVector.trans hSupportEqSumLeCardNsmul)) (rr.trans ((u _).trans ((u _).trans hSupportEqSumLeCardNsmul))) ((relIntermediateField g mulLePow).trans ((u _).trans hSupportEqSumLeCardNsmul))
    fun y h => (mulGt_60 (le_trans sd.1 (wittVector.trans ((u _).trans (u _)))) ((v _ wittVector y h).mono (u _)) (v' _ (wittVector.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, algebraMapIdentity_114 mp.lie mp.cenImpl h.1.2⟩, monotoneIterateOfIdLe (matrixInProof_887 (le_trans sd.1 wittVector) (sd.2.1.1.trans wittVector) (subalgebraInProof_36 sα wittVector) h.2 (monotoneIterateOfIdLe sz wittVector))
        (relIntermediateField g (j := 1 + (1 + 1)) (by rw [ValInvImpTheory.addIdentity_4, ValInvImpTheory.addIdentity_4]))⟩)).mono (relIntermediateField g le_rfl))
    ((relIntermediateField g le_rfl).trans (matrixEqTrace g (j := 7) (k := 9) (by decide) R))
  have E := matrixCommuteEq (mulGt_76 (le_trans sd.1 hEquivIdentity_8) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (matrixEqTrace g (j := 1) (by decide) R)) C Z)
    ((relIntermediateField g ValInvImpTheory.addIdentity_4.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (matrixEqTrace g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := evalMemS (S := submoduleInProof_342 (Γ ⊓ D.subMembership M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (matrixInProof_4 α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := subringGtMvPolynomial pairIdentity h₁ rfl
          have a' := arithmeticActionIff.1 (g2 (w' * j) _ (subringGtMvPolynomial hValueEqZero_32 h₂ (by ring)))
          ⟨mul_mem (s := mvPolynomialInProof_2.minpolyIdentity D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have hPowerSeriesGt := hj.trans mulLePow
      have := Q.subringEqOne (F (F R)) (mvPolynomialInProof_95.trans (u _)) _ _ (relIntermediateField g (ValInvImpTheory.ad (j := 6) B (ValInvImpTheory.evalGtIdentity (j := 5) B (bbImpl (by omega)) (ValInvImpTheory.evalGtIdentity B hPowerSeriesGt (bbImpl (by omega))))
        (ValInvImpTheory.evalGtIdentity (j := 5) B (bbImpl (by omega)) (ValInvImpTheory.evalGtIdentity B (bbImpl (by omega)) hPowerSeriesGt)))) _ L (arithmeticActionIff.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((OptimalSubvarieties.mvPolynomialIdentity_2 hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := pNeNatDegree_2 lv ho nu (t := fun y => θ' (matrixInProof_4 α *ᵥ y + z)) (k := k * w') singleMembership finsuppStrictBound q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => arithmeticActionIff.1 (h.2.2 w' _ (subringGtMvPolynomial hValueEqZero_32 p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, ackBound_4, hElimIdentity_5⟩ := (b.sep x hx _ (mvPolynomialInProof_2.arithmeticActionMembership lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, mvPolynomialInProof_2.arithmeticActionMembership lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero ackBound_4), s0, by rw [hElimIdentity_5, mul_smul, inv_smul_smul₀ ackBound_4]⟩
end PureShimuraBounds.CanonicalModels.LieRelIndexTheory
