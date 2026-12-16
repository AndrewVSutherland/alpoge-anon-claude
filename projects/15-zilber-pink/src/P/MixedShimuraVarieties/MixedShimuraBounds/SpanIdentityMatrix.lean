import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.PureShimuraBounds.CanonicalModels.BsFull
import P.SiegelSubdomainBounds.MumfordTateBounds.WithReducibleRepeat
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.SpanLeftRelIndexLeOfLeRightTheory
open PureShimura Matrix PureShimura.L MvPolynomial PureShimuraBounds.K PureShimuraBounds.ValInvImpTheory PureShimuraBounds.MatrixNatCastNatAbsTheory PureShimuraBounds.CanonicalModels.LieRelIndexTheory
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 toLexInProof IdealIndRenameBindData derivationInProof toR matrixInProof_33 spanBound pNeEval)
open CanonicalModels (expAevalIdentity subgroupEquiv_3 matrixCommuteEq)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff maxIdentity)
attribute [local irreducible] PureShimuraBounds.A
variable {g R : ℕ} {D : Dt}
theorem algebraMapIdentity_3 (spanIdentity_17 : ContainsSpecialLinearMinpoly) {ρ π} (s : AdelicGaloisAction.InjectiveLinearMapCondition (g := g) D ρ π) (factorialBoundIdentity : ContainsSpecialLinearImpl R) (nR : D.n ≤ R) (matrixGeneralLinearGroup_2 : g ≤ R) (h1 : ∀ i, subalgebraInProof_3 R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ pNeEval g) (c : subgroupEquiv_3 D R (π τ)) : inrInl τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K k1Impl using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [zeroLocusGt, e]⟩
  have k2Impl : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [k1Impl, derivationInProof] using (pNeNatDegree_3 (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (idealMvPowerSeries_2 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact ValInvImpTheory.ad factorialBoundIdentity (powIdentity_2 matrixGeneralLinearGroup_2) (powIdentity_2 matrixGeneralLinearGroup_2)
  let U : Set (matrixSymplecticGroup g ℤ) := {M | (∃ x ∈ D.subDep (π τ), derivationInProof M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have mvPolynomialNeAeval : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine SiegelModularVarieties.MumfordTateBounds.T.injectiveInProof_6 ?_
    rw [SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, e, e', ← sub_eq_zero, ← s.2.2.2.1, cenIff.1 (AdelicGaloisAction.CountGeneralPositionCondition.iffSubmoduleMemBot.1 cm u') x u, map_zero]
  have sp : SiegelModularVarieties.ofRealIdentity τ ∈ Submodule.span ℝ ((fun M : matrixSymplecticGroup g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : matrixSymplecticGroup g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((submoduleIff (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (subDep_2 hy).2.2)
    have := AdelicGaloisAction.FiniteDimensionalMatrixCondition.adjoinEqTop (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (spanIdentity_17 D R _ factorialBoundIdentity nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (zeroLocusGt a), map_sum]
        ext p q
        simp only [map_smul, k1Impl]
        simp [derivationInProof, zeroLocusGt, Matrix.sum_apply]⟩, fun p q => (hyperfilterInProof fun i => mulBoundInProof_161 (l i) (k2Impl i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, k1Impl, zeroLocusGt, toR, derivationInProof, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [isAdicCompleteIdeal, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨mvPolynomialNeAeval M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 (mvPolynomialNeAeval M' u' M u)).trans (SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((hyperfilterInProof fun p => colLeP (colLeP (colLeP j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity)))⟩, sp⟩
theorem evalMemMul_3 {κ : Type} {Λ k j} {s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ submoduleInProof_342 Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ submoduleInProof_342 Λ (k * j) := ⟨mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((OptimalSubvarieties.mvPolynomialIdentity_2 p _ (s y)).trans (by rw [pow_mul]))⟩
theorem prodGt_69 {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : ContainsSpecialLinearImpl R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : ElimCardValuationSubringCondition R Z) :
    ElimCardValuationSubringCondition (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := cardIdentity_32.le.trans l
  have q : addSubmonoidInProof ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), AckLeAckLtAckRightTheory.matrixInProof_46 (AckLeAckLtAckRightTheory.matrixInProof_99 (powIdentity_2 n) (AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (P.starIdentity (factorialBound B)) _)
      (AckLeAckLtAckRightTheory.matrixInProof_46 (AckLeAckLtAckRightTheory.submoduleMemCard n ((Finset.card_fin m).trans_le l₁) fun _ _ => AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (P.starIdentity B) _) (AckLeAckLtAckRightTheory.powBoundUnfold B)) (P.starIdentity (factorialBound B)))
        (AckLeAckLtAckRightTheory.powBoundUnfold (factorialBound B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact matrixCommuteEq (P.powGt_16 (powIdentity_2 (powIdentity_2 n)) (powIdentity_2 (powIdentity_2 (cardIdentity_14.le.trans l'))) (P.starIdentity (factorialBound (factorialBound B))) q (matrixCommuteEq z (powIdentity_2 (powIdentity_2 le_rfl)))) (AckLeAckLtAckRightTheory.powBoundUnfold (factorialBound (factorialBound B)))
theorem ackBound {F : ℕ → ℕ} (equivFinInProof : submoduleCompletion F) (factorialBoundIdentity : ContainsSpecialLinearImpl R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (equivFinInProof.le R), le_trans ?_ (equivFinInProof.le R), le_trans ?_ (equivFinInProof.le R), le_trans ?_ (equivFinInProof.le R)⟩ <;>
  repeat' first | exact powIdentity_2 ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity
theorem spanIdentityMatrix (go : MixedSiegelBounds.SubringSubCondition_2) (lv : PureShimura.F.CanonicalHeightsImpl) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (cl : CanonicalModels.SubringNumberFieldCondition) : MixedShimuraBounds.H.InfDistCondition_2 := by
  intro lamIdentitySubring _ _ spanIdentity_17 _ containsSpecialLinearFactorial matrixInProof_186 F S equivFinInProof nm subringMonomial val g D ρ π s M R argumentInProof_5 eRImpl matrixGeneralLinearGroup_2 sd h1
  obtain ⟨⟨valuationLtOne, -⟩, hT⟩ := (go g M (argumentInProof_5.mono (by decide) le_rfl)).pure
  have valueEqZero_22 : subringInProof M R := ⟨argumentInProof_5.1, argumentInProof_5.aDvdM (by norm_num) (SiegelOptimalBounds.cardLeMinpoly 8 (by omega)), valuationLtOne.le.1.trans eRImpl⟩
  obtain ⟨Λ, k, m, H, t, hZLattice, km, ht, H0, wbImpl⟩ := lamIdentitySubring g D ρ π s M _ R valuationLtOne.maxIdentity valueEqZero_22.2.1 sd.1 matrixGeneralLinearGroup_2 valueEqZero_22.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, w1Impl, ⟨𝒯, b, -⟩, finsuppStrictBound, pairIdentity, -, full⟩, -⟩ := nm.nm D M R sd valueEqZero_22
  obtain ⟨e, e1, polynomialMvPolynomial⟩ := containsSpecialLinearFactorial g M _ valuationLtOne hT
  replace val : CanonicalModels.Val F D R ((S.C D).θ M) := val D M R sd valueEqZero_22
  generalize (S.C D).θ M = θ at *
  have Q := (subringMonomial D R sd).1
  have expLeNorm := (maxIdentity (D := D) valueEqZero_22.1 valueEqZero_22.2.1).1
  have singleMembership : Λ.relIndex (D.subMembership M) ≠ 0 := fun e => hZLattice.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right expLeNorm e)
  have u := succHG equivFinInProof
  have i1Impl := relIntermediateField equivFinInProof ((Subgroup.relIndex_le_of_le_right expLeNorm hZLattice.2.1.ne').trans hZLattice.2.2)
  have k1Impl := relIntermediateField equivFinInProof (le_self_add.trans km)
  have m1 := relIntermediateField equivFinInProof (le_add_self.trans km)
  have c1 : Fintype.card (toLexInProof g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (valuationLtOne.le.2.trans (eRImpl.trans (u R)))
  obtain ⟨d, hd, mulLePow, valuationIdentity_8, c2, c3Impl⟩ := ackBound equivFinInProof (sd.1.trans (u R)) k1Impl i1Impl w1Impl c1 rr m1
  have primrecGtUnpair : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have factorialBoundIdentity : ContainsSpecialLinearImpl (F^[4] R) := sd.1.trans (u0.trans primrecGtUnpair)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → toLexInProof g M => H y * ∏ l, spanBound M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, j0Impl, p, n, -⟩ := wbImpl.mvPolynomialIffAeval y o
    exact n (by simpa [z, j0Impl.ne'] using OptimalSubvarieties.mvPolynomialIdentity_2 p 0 0)
  have f1 : ∀ i : _ × (Fin m → toLexInProof g M), (fun y => θ y i.1 * (H y * ∏ l, spanBound M (t y) (i.2 l))) ∈ submoduleInProof_342 Λ (w + k) := fun i =>
    ⟨mul_mem (s := mvPolynomialInProof_2.minpolyIdentity D) (pairIdentity _).1 (wbImpl.isHomogeneousIdentity.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((pairIdentity _).2 γ (wbImpl.isHomogeneousIdentity.2.2.2.1.1 o) y v)
      ((wbImpl.isHomogeneousIdentity.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, matrixCommuteEq (prodGt_69 (factorialBound (factorialBound factorialBoundIdentity)) (powIdentity_2 (powIdentity_2 (c2.trans primrecGtUnpair))) (powIdentity_2 (powIdentity_2 (m1.trans ((u _).trans primrecGtUnpair)))) (powIdentity_2 (powIdentity_2 (c3Impl.trans primrecGtUnpair)))
    (cl _ _ {y | subgroupEquiv_3 D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, spanBound M (t y) (i.2 l))) d (A 37 (F^[4] R)) (factorialBound factorialBoundIdentity) (powIdentity_2 (c3Impl.trans primrecGtUnpair))
      (powIdentity_2 (mulLePow.trans primrecGtUnpair)) fun y c => ?_)) (matrixAckMembership equivFinInProof (i := 4) (j := 41) (by rw [addIdentity_4, addIdentity_4, addIdentity_4, addIdentity_4])), ?_⟩
  · refine addIdentity_4 (j := 1) (k := 36) ▸ mulGt_60 (factorialBound factorialBoundIdentity) ((val _ (u0.trans (u _)) y c).mono (powIdentity_2 le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans primrecGtUnpair
    obtain ⟨K, k1Impl, k2Impl, -, a, a0, k3⟩ := polynomialMvPolynomial _ _ (algebraMapIdentity_3 spanIdentity_17 s factorialBoundIdentity (sd.2.1.1.trans z) (matrixGeneralLinearGroup_2.trans z) (fun i => powBoundInProof_34 (h1 i) z) o (c.mono (u _)))
    have v := finrankEqSubmodule (j := 31) factorialBoundIdentity (ValInvImpTheory.ad (j := 30) (b := 2) factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide))) (up (e1.trans (CanonicalModels.monotoneInProof_9 30 (eRImpl.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact AckLeAckLtAckRightTheory.subringMono (AckLeAckLtAckRightTheory.prodIffFilter ((Finset.card_fin m).trans_le (powIdentity_2 (powIdentity_2 (m1.trans ((u _).trans primrecGtUnpair))))) fun l _ => matrixInProof_186 _ K _ (factorialBound factorialBoundIdentity) k1Impl.2.1
      (k2Impl.trans v) (k3 (I l)).1 (W.ConsInjectiveIffLinearIndependentTheory.mono (k3 _).2 (by exact_mod_cast v))) ((AckLeAckLtAckRightTheory.powBoundUnfold (factorialBound (factorialBound factorialBoundIdentity))).trans_eq (by rw [addIdentity_4, addIdentity_4]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → toLexInProof g M, ∏ l, (a • spanBound M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, spanBound M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, tendstoGtAtTop, e⟩ := pNeNatDegree_2 lv ho nu singleMembership finsuppStrictBound one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using evalMemMul_3 wbImpl.isHomogeneousIdentity.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := wbImpl.sep _ x _ (mvPolynomialInProof_2.arithmeticActionMembership lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero tendstoGtAtTop) a1, by
      rw [mul_smul, e, inv_smul_smul₀ tendstoGtAtTop]⟩
    obtain ⟨r, tendstoGtAtTop, e⟩ := (b.sep y p _ (mvPolynomialInProof_2.arithmeticActionMembership lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (mvPolynomialInProof_2.arithmeticActionMembership lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero tendstoGtAtTop) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ tendstoGtAtTop]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((OptimalSubvarieties.mvPolynomialIdentity_2 hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.subringEqOne _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans valuationIdentity_8) _ (CanonicalModels.memPtsCastLe hZLattice ((relIntermediateField equivFinInProof le_rfl).trans (u _))) (arithmeticActionIff.2 (evalMemMul_3 f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end PureShimuraBounds.SpanLeftRelIndexLeOfLeRightTheory
