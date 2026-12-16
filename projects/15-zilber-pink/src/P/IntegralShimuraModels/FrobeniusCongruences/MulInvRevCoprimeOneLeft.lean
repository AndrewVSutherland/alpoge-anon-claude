import P.IntegralShimuraModels.FrobeniusCongruences.ThreePosCoprimeOneLeft
import P.IntegralShimuraModels.FrobeniusCongruences.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L PureShimuraBounds.M.hMap_23
open PureShimuraBounds (IsAlgebraicSubringCondition submoduleCompletion casesZero)
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {p d d' R j : ℕ} {v : valuationSubringInProof p} {g a : FlipCondition D.n ℚ} {F : ℕ → ℕ}

theorem diagonalIdentity_9 (pderivGt : PureShimuraBounds.M.matrixInProof_72 F) (h : PureShimuraBounds.M.KerIsOfFinAddOrderRangeKerData D c 𝔱 R) : ∃ (E E' : FlipCondition D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, IsAlgebraicSubringCondition (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ homogeneousComponentEqBind D.L (comapIdentity c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : valuationSubringInProof p) δ, PrimrecPrimrecRelCondition v c 𝔱 δ → ∃ l : _ → ℂ, idealEqFinrank δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := pderivGt D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : FlipCondition D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : FlipCondition D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ homogeneousComponentEqBind D.L (comapIdentity c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • comapIdentity c) (Submodule.smul_mem _ _ (toCMemIntegralBound.2 fun φ =>
      toRMemSubmodule.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [matrixMapSmulEq, ← homogeneousComponentEqBind] at h
    have u := congrArg (· *ᵥ e i) (cbImpl b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w w1Impl w2Impl using wt
  refine ⟨E, _, w, i, fun i j => al j i, w1Impl, dg _ _ w2Impl, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (matrixSingle_2 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIdentityIdentity_7 δ _).symm.trans (congrArg comapIdentity ((matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [matrixMapSmulEq]; exact w2Impl i) (h' i)⟩
theorem subringInProof_477 (ch : N.EqvSymCondition) (m : c ∈ D.X) (hp : p.Prime) (hj : DenEqvCondition D D d' a) (h : DenEqvCondition D D d g) (r : ColDetAbsoluteValueColData (subringInProof_27 v) (D.pm c))
    (i : vanishingIdealMvPolynomial (subringInProof_27 v) (Complex.I • comapIdentity c)) (aevalMemSubmodule : ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank a)) (coeffIffRange : ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank g⁻¹))
    (o : v.V.valuation (D.pm c * idealEqFinrank g⁻¹ * idealEqFinrank a * D.pm c + (1 - D.pm c) * idealEqFinrank g⁻¹ * idealEqFinrank a * (1 - D.pm c)).det = 1) :
    vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := aMemIntermediateField ch m (mulApplyOfRealAdd (addIff hj) h)
  rw [Matrix.mul_inv_rev, invEqRightInvAddIffEq hj, castEqMatrix, ← mul_assoc] at e
  exact solve hp ((r.mul coeffIffRange).mul aevalMemSubmodule) (((ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r).mul coeffIffRange).mul aevalMemSubmodule) r i b e o.not_lt
open MvPolynomial in
theorem submoduleLeMul_3 {k : ℕ} (t : ℂ) (q a : FlipCondition D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (submoduleInProof_6 D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : submoduleInProof_31 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := submoduleInProof_431 fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (idealMembership_3 l))
  have z := fun q : FlipCondition D.n ℂ => submoduleInProof_31.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((submoduleInProof_31.ackMembership.add u.up).add ((u.mul u).smImpl t))).mul (z a)).mul (z q)).add
    (((submoduleInProof_31.ackMembership.intermediateFieldGt (z q)).mul (z a)).mul (submoduleInProof_31.ackMembership.intermediateFieldGt (z q))).up
  rw [← pow_two] at this
  simpa only [submoduleInProof_6, zero_add, add_zero, Fintype.card_fin] using finrankPos this.det
def TotalDegreeCondition (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, IsAlgebraicSubringCondition (F^[j] R) (M a b)
section
variable (grImpl : submoduleCompletion F) (B : PureShimuraBounds.ContainsSpecialLinearImpl R) {l m n : Type} {M M' : Matrix l m ℂ}
include grImpl
theorem ackBound_7 {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le grImpl.auxTerm h R
theorem TotalDegreeCondition.up (h : TotalDegreeCondition F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : TotalDegreeCondition F R j' M := fun a b => (h a b).up (ackBound_7 grImpl e)
include B
theorem factorialBoundIdentity (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (ackBound_7 (j := 0) grImpl)
theorem TotalDegreeCondition.add (h : TotalDegreeCondition F R j M) (k : TotalDegreeCondition F R j M') : TotalDegreeCondition F R (j + 1) (M + M') := fun a b =>
  (PureShimuraBounds.M.addBound_37 (factorialBoundIdentity grImpl B j) (h a b) (k a b)).up (grImpl.iterateAttributeLe.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem TotalDegreeCondition.intermediateFieldGt (h : TotalDegreeCondition F R j M) (k : TotalDegreeCondition F R j M') : TotalDegreeCondition F R (j + 1) (M - M') := fun a b =>
  (grImpl.leSuccSubring (h a b) (k a b) (factorialBoundIdentity grImpl B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem TotalDegreeCondition.ackMembership : TotalDegreeCondition F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using PureShimuraBounds.M.subringStarIdentity (K := ℂ) (factorialBoundIdentity grImpl B j) (c := 1) le_rfl, by simpa using PureShimuraBounds.M.subringStarIdentity (K := ℂ) (factorialBoundIdentity grImpl B j) (c := 0) zero_le_one]
include cd
theorem TotalDegreeCondition.mul {N : Matrix m n ℂ} (h : TotalDegreeCondition F R j M) (k : TotalDegreeCondition F R j N) : TotalDegreeCondition F R (j + 1) (M * N) := fun a b =>
  (grImpl.valuationSubringGtMul h k (cd.trans (ackBound_7 (j := 0) grImpl)) (factorialBoundIdentity grImpl B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem TotalDegreeCondition.fderivIdentity {E E' : Matrix m m ℂ} (h : TotalDegreeCondition F R j E) (e : E' * E = 1) : TotalDegreeCondition F R (j + 1) E' := fun a b =>
  (grImpl.instInvMatrix h e (cd.trans (ackBound_7 (j := 0) grImpl)) (factorialBoundIdentity grImpl B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem TotalDegreeCondition.det {E : Matrix m m ℂ} (h : TotalDegreeCondition F R j E) : IsAlgebraicSubringCondition (F^[j + 1] R) E.det :=
  (grImpl.analyticAtGtDet h (cd.trans (ackBound_7 (j := 0) grImpl)) (factorialBoundIdentity grImpl B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem submoduleInProof_597 (grImpl : submoduleCompletion F) (B : PureShimuraBounds.ContainsSpecialLinearImpl R) (n : D.n ≤ R) {q a : FlipCondition D.n ℂ} (h : TotalDegreeCondition F R 3 q) (k : TotalDegreeCondition F R 2 a) (t : ℂ) :
    IsAlgebraicSubringCondition (F^[8] R) (submoduleInProof_6 D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (TotalDegreeCondition.ackMembership grImpl B).intermediateFieldGt grImpl B h
  simpa [submoduleInProof_6, valueEqZero] using (((((h.up grImpl).mul grImpl B cd (k.up grImpl)).mul grImpl B cd (h.up grImpl)).add grImpl B
    ((r.mul grImpl B cd (k.up grImpl)).mul grImpl B cd (r.up grImpl))).det grImpl B cd :)
open MvPolynomial IsLocalRing in
theorem constantZeroCard (ch : N.EqvSymCondition) (t1 : ContainsSpecialLinearComapIdentity) (grImpl : submoduleCompletion F) (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder F) (pderivGt : PureShimuraBounds.M.matrixInProof_72 F) (ce : PureShimuraBounds.M.ContainsSpecialLinearUnivCondition F) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle F) :
    PureShimuraBounds.M.SubringSubmoduleCondition_3 (casesZero F) := fun D c 𝔱 M R z ⟨M0, M3Impl, CoreConditionGeneralPosition⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have constantZeroImpl := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, rangeNatDegree_23, w1Impl, e, hδ⟩ := diagonalIdentity_9 pderivGt z
  replace rangeNatDegree_23 : TotalDegreeCondition F R 1 E := rangeNatDegree_23
  have hTor := rangeNatDegree_23.fderivIdentity grImpl constantZeroImpl cn i
  obtain ⟨k, ε, detBound, f⟩ := cardEqAlgebraMap i w1Impl e m
  have qq : TotalDegreeCondition F R 3 (D.pm c) := f ▸ TotalDegreeCondition.mul grImpl constantZeroImpl (by simpa using (detBound.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => rangeNatDegree_23.up grImpl (j' := 2) (by decide) _ _) fun _ _ => hTor _ _
  obtain ⟨s₀, s1, s2, s3Impl⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, DenEqvCondition D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have matrixInProof_10 : ∀ j, TotalDegreeCondition F R 1 (idealEqFinrank (a j).1) := fun j x y => PureShimuraBounds.M.pNeNatDegree_3 ((s2 _ j.2).1 x y)
  have hMatrixIdentity_156 := fun j => (matrixInProof_10 j).fderivIdentity grImpl constantZeroImpl cn (mulEqOne_15 (a j).2.choose_spec)
  have constantCoeffEqAdd : ∀ {S : Subring ℂ}, ColDetAbsoluteValueColData S E → ColDetAbsoluteValueColData S E' → ColDetAbsoluteValueColData S (E.submatrix id ε) ∧ ColDetAbsoluteValueColData S (E'.submatrix ε id) ∧ ColDetAbsoluteValueColData S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ ColDetAbsoluteValueColData.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => submoduleInProof_6 D.L (C 2⁻¹) ((D.pm c).map C) ((idealEqFinrank (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [nilConsEq_3]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine PureShimuraBounds.M.impValuationSubring (P := fun p v => ∀ j P, PureShimuraBounds.M.BsImpl (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => PureShimuraBounds.M.withReducibleLeRfl_4 h (grImpl.valuationBound j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 CoreConditionGeneralPosition) (by decide)
  have U' := U 1 _ (PureShimuraBounds.M.primeImp s3Impl) (by decide)
  have factorialBound : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have B1Impl : PureShimuraBounds.ContainsSpecialLinearImpl (F R) := factorialBoundIdentity grImpl constantZeroImpl 1
    exact U 2 _ (PureShimuraBounds.M.withReducibleLeRfl_4 (PureShimuraBounds.M.impPrimeFactorialPosLt _) ((PureShimuraBounds.ValInvImpTheory.ad B1Impl (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (CoreConditionGeneralPosition.trans (grImpl.auxTerm R))) (PureShimuraBounds.ValInvImpTheory.evalGtIdentity B1Impl (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => submoduleLeMul_3 _ _ _ _).trans (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) B1Impl (PureShimuraBounds.K.P.starIdentity B1Impl) (nR.trans (grImpl.auxTerm R)))))).trans grImpl.iterateAttributeLe)) (by decide)
  have algebraMapEqSingle : ∀ {x : ℂ}, IsAlgebraicSubringCondition (F^[2] R) x → x ∈ subringInProof_27 v := fun h => U 3 _ (PureShimuraBounds.M.withReducibleLeRfl_4 (fkImpl.subringGt_5 h (factorialBoundIdentity grImpl constantZeroImpl 2))
    (max_le (ackBound_7 grImpl) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have matrixZModEqEval : ColDetAbsoluteValueColData (subringInProof_27 v) E := fun x y => algebraMapEqSingle (rangeNatDegree_23.up grImpl (by decide) x y)
  have hSubringIdentity_19 : ColDetAbsoluteValueColData (subringInProof_27 v) E' := fun x y => algebraMapEqSingle (hTor x y)
  have comapInProof_2 : vanishingIdealMvPolynomial (subringInProof_27 v) (Complex.I • comapIdentity c) := fun x => algebraMapEqSingle ((grImpl.addMemIsUnitNonsingInvIff (PureShimuraBounds.K.P.polynomialMonomial constantZeroImpl 1 (by decide) (by simp)) (comapIdentity_13 z.2.2.1 x) constantZeroImpl).up
    (ackBound_7 (j := 1) grImpl))
  have r2 : (2 : ℂ)⁻¹ ∈ subringInProof_27 v := algebraMapEqSingle (PureShimuraBounds.K.P.polynomialMonomial (factorialBoundIdentity grImpl constantZeroImpl 2) 16 le_rfl (by norm_num))
  have aevalMemSubmodule : ∀ j, (ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a j).1) ∧ ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a j).1⁻¹)) ∧ v.V.valuation (submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => algebraMapEqSingle ((matrixInProof_10 j).up grImpl (by decide) x y), fun x y => algebraMapEqSingle (hMatrixIdentity_156 j x y)⟩,
      U 8 _ (PureShimuraBounds.M.valuationEqOne_43 (submoduleInProof_597 grImpl constantZeroImpl nR qq (hMatrixIdentity_156 j) _) (aMemIntermediateField ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨hAevalIff_4, hSubmoduleIff, aevalIff_2⟩ := constantCoeffEqAdd matrixZModEqEval hSubringIdentity_19
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, mvPolynomialIff⟩ := conj i w1Impl e hp (matrixZModEqEval.le subringLeToSubring_2) (hSubringIdentity_19.le subringLeToSubring_2) hk fl ul
  have := Nat.le_of_dvd M0 M3Impl
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, mulOneMatrix one_pos, mulOneMatrix one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 hk
    exact addIff_2.2 ⟨hp.pos, h1, h2, h3, addIffPosOfMulPosLeft hp hk c1, addIffPosOfMulPosLeft hp (addIff hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, eqvInProof_21 M3Impl t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := charPIsLocalRing (v := v) hp
  have cm : ∀ {x}, x ∈ subringInProof_27 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, subringLeToSubring_2 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    submoduleMemS (cm r2) (fun _ _ => cm (aevalIff_2 _ _)) (fun _ _ => cm ((aevalMemSubmodule j).1.2 _ _)) (ColDetAbsoluteValueColData.inlIdentity (fun _ _ => cm (hAevalIff_4 _ _)) fun x => ⟨X x, map_X ..⟩)
  have grpOverEqSpan : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, isLocalRingIffValuation, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, z1Impl, z2Impl⟩ := countImpl (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (grpOverEqSpan j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (aevalMemSubmodule j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → FlipCondition D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, DenEqvCondition D D d (a' o)) ∧ ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a' o)) ∧ ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, mulOneMatrix one_pos⟩, subringInProof_76 hp p.coprime_one_left (mulOneMatrix one_pos), subringInProof_76 hp p.coprime_one_left (addIff (mulOneMatrix one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, addIff h⟩, (aevalMemSubmodule j).1.2, (invEqRightInvAddIffEq h).symm ▸ (aevalMemSubmodule j).1.1⟩
  let u := fun {ξ} (x : vanishingIdealMvPolynomial (subringInProof_27 v) ξ) y => (⟨_, subringLeToSubring_2 (hSubmoduleIff.inlIdentity x y)⟩ : v.V)
  let subalgebraInProof_5 := fun β (z : Option J × _) => β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ DenEqvCondition D D d η ∧ DenEqvCondition D D d η' ∧ β * η = η' * δ ∧
    ∃ x : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p M δ, ∃ z ∈ Z, subalgebraInProof_5 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have powMemAddSubmonoid := fun {ξ} (x : vanishingIdealMvPolynomial (subringInProof_27 v) ξ) => z2Impl (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := hSubmoduleIff.inlIdentity x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, isLocalRingIffValuation]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (smImpl t' v.lt)
    by_cases x : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (1 * η'))
    · exact ⟨_, (powMemAddSubmonoid x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, subringInProof_477 ch m hp (s2 b u).2.choose_spec h' aevalIff_2 comapInProof_2 (aevalMemSubmodule ⟨b, u⟩).1.1 (subringInProof_76 hp o (addIff h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (powMemAddSubmonoid y).2 j ((grpOverEqSpan j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ xiImpl c ((a j).1⁻¹ * η') = _ from (aMemIntermediateField ch m (mulApplyOfRealAdd r h')).1] at n
    exact (one_mul η').symm ▸ existsMvPolynomialAeval ch m hp h' r aevalIff_2 comapInProof_2 r2 (aevalMemSubmodule j).1.2 y n
  have B : ∀ β β' z, subalgebraInProof_5 β z → subalgebraInProof_5 β' z → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, hOfRealEqDet⟩ := ha z.1
    choose t t1 t2 using fun n => xEqMul_2 hp (sub_mem (hSubmoduleIff.inlIdentity x' n) (hSubmoduleIff.inlIdentity x n)) ((isLocalRingIffValuation (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := statement_eq_proof_type ch m (mulApplyOfRealAdd r g) (mulApplyOfRealAdd r g') hk (subringLeToSubring_2 r2) mvPolynomialIff (by
      rw [Matrix.mul_inv_rev, castEqMatrix]; exact ((subringInProof_76 hp o (addIff g)).mul hOfRealEqDet).le subringLeToSubring_2) (castEqMatrix .. ▸ (r1.mul (subringInProof_76 hp o' g')).le subringLeToSubring_2)
      (fun n => subringLeToSubring_2 (x n)) (fun n => subringLeToSubring_2 (x' n)) (by
        rw [neg_add_eq_sub, ← (aMemIntermediateField ch m (mulApplyOfRealAdd r g)).1, ← (aMemIntermediateField ch m (mulApplyOfRealAdd r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.inlIdentity ((hAevalIff_4.le subringLeToSubring_2).inlIdentity t1))
    have := (((subringInProof_76 hp o h).le subringLeToSubring_2).mul this).mul ((subringInProof_76 hp o' (addIff h')).le subringLeToSubring_2)
    rwa [← castEqMatrix, ← castEqMatrix, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), mulEqOne_2 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, mulEqOne_3 h, one_mul, mul_assoc, mul_assoc,
      mulEqOne_3 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, subalgebraInProof_5 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (z1Impl.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos detBound)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, ratLog hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqvE r.1.2.1 (eqvInProof hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura.FrobeniusCongruences.addSubgroupLam
