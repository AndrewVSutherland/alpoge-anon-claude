import P.PureShimuraBounds.CongruenceSpans.MatrixAdjoinCondition
import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.SpreadingOutSubrings.MvPolynomialIdentity
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.SpreadingOutSubrings.PriorityUp
import P.PureShimuraBounds.ZariskiClosureBounds.Small
import P.PureShimuraBounds.ZariskiClosureBounds.NatEmbeddingCardinal
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ProveClosedDistanceConstraints

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.OptMemAlgebraicClosureIffTheory
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof Matrix MvPolynomial Set PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory
open Algebra (adjoin subset_adjoin adjoin_le)
open PureShimura.SubmoduleEqvCondition (isIntegralInProof_42 finrankLeNcard)
open PureShimura.GradedRingModels.constantZeroImpl (depEqConstantCoeff spanBound_3)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem nBound_7 (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem submoduleSubfield : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem bAImpl (b : ContainsSpecialLinearImpl R) : ContainsSpecialLinearImpl (A j R) := b.trans (nBound_7 j R)
theorem small {β : Type} [LstSubgroupCondition ℂ β] (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ A 1 R) {x : β} (h : SubmoduleMatrixCondition ℂ (A 2 (A 1 R)) () x) : MvPolynomialMatrixCondition ℂ (A 4 R) x :=
  ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit β _ (bAImpl (bAImpl b)) (Nat.zero_le _) (c.trans (nBound_7 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : matrixInProof_9 R P) : ∃ G : MvPolynomial σ AlgebraicNumbersImpl, map (algebraMap AlgebraicNumbersImpl ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem submoduleSupport {G : MvPolynomial σ AlgebraicNumbersImpl} (h : matrixInProof_9 R (map (algebraMap AlgebraicNumbersImpl ℂ) G)) : matrixInProof_9 R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap AlgebraicNumbersImpl ℂ).injective] using h.1,
    fun μ => K.OptMemAlgebraicClosureIffTheory.memLiftsLiftsIffCoeffLifts (algebraMap AlgebraicNumbersImpl ℂ) (coeff_map (algebraMap AlgebraicNumbersImpl ℂ) G μ ▸ h.2 μ)⟩
theorem evalLePow (b : ContainsSpecialLinearImpl R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : matrixInProof_9 R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    matrixInProof_9 (A 4 R) Q := by
  classical
  have : mulIdentity (cardGt b) (Fintype.card σ) 0 := ⟨n⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt b) p
  have q := subringEqP ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (finsuppAntidiagIffDegree : subringInProof_17 σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ coeffEqZero_5 _ z))
  obtain ⟨Q', rfl⟩ := d
  have singleMembership : {c : subringInProof_17 σ R → ℂ | (valuationLtOne_3 c).coeff (finsuppAntidiagIffDegree μ) = 1 ∧ valuationLtOne_3 c ∣ Q * Q'}.Finite :=
    (mvPolynomialIdentity_273 P0 (finsuppAntidiagIffDegree μ)).preimage (f := valuationLtOne_3) fun c _ c' _ z => funext fun m => by rw [← coeffIdentity_27 c, z, coeffIdentity_27]
  have w := (ForAllDataInProof.intermediateFieldInProof_10 Unit (subringInProof_17 σ R → ℂ) _ (bAImpl b) (Nat.zero_le _) (containsSpecialLinearIntermediate b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : subringInProof_17 σ R → ℂ, ∀ w : σ → ℂ,
    eval w (valuationLtOne_3 u.2) * eval w (valuationLtOne_3 c) = eval w (Q * Q')) (addSubmonoidImp b) () () (fun m => Q.coeff (finsuppAntidiagIffDegree m)) ⟨e, fun m => Q'.coeff (finsuppAntidiagIffDegree m), fun w => by
      rw [q, subringEqP ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine singleMembership.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(coeffIdentity_27 c μ).trans u, valuationLtOne_3 c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ matrixInProof_211 (fun m => small b (containsSpecialLinearIntermediate b _) w.1 (m, ())) ((containsSpecialLinearIntermediate b _).trans (nBound_7 3 _))
section
variable (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : ElimCardValuationSubringCondition R V)
include b n hV
theorem finrankStrictBound : (ElimCardValuationSubringCondition (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ contDiffAtEqFderiv ℂ (κ → ℂ) ≤ A 1 R := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have := (logDet.subringLinearMap (s := cardGt b) hV).comp
  exact ⟨addSubmonoidImp b, containsSpecialLinearIntermediate b _⟩
variable (l : r ≤ R)
include l
theorem inrLeCard : (ElimCardValuationSubringCondition (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ contDiffAtEqFderiv ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) r 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := cardGt b) hV).comp
  exact ⟨addSubmonoidImp b, containsSpecialLinearIntermediate b _⟩
theorem hasDerivAtGtEval {g : (κ → ℂ) × ℂ → ℂ} (h : addSubmonoidInProof ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (ElimCardValuationSubringCondition (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ contDiffAtEqFderiv ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) r 0 := ⟨l⟩
  have : ∀ x y, mulIdentity (cardGt b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (logDet.subringLinearMap (s := cardGt b) hV).comp
  have := (valuationSubringInProof.subringLinearMap (s := cardGt b) h).comp
  exact ⟨addSubmonoidImp b, containsSpecialLinearIntermediate b _⟩
omit hV in
theorem mulIdentityCardGtLe {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : ElimCardValuationSubringCondition R V) : (ElimCardValuationSubringCondition (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ contDiffAtEqFderiv ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) r 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := cardGt b) hV).comp
  exact ⟨addSubmonoidImp b, containsSpecialLinearIntermediate b _⟩
end

variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem colLeSpan : ContainsSpecialLinearCardCondition := PureShimuraBounds.K.IsComplToBilinCondition.colLeSpan ForAllDataInProof.wIdentity_2 ForAllDataInProof.detIdentity_2 ForAllDataInProof.algebraicIndependentAlgebraic_2 ForAllDataInProof.intermediateFieldInProof_11 ForAllDataInProof.intermediateFieldInProof_10
omit [Fintype σ] in
theorem aevalIdentity_11 (y : T.X) (u : σ → T.R) (G : MvPolynomial σ AlgebraicNumbersImpl) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap AlgebraicNumbersImpl ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem castInProof_7 (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ inlEqPow m y := funext fun b => by
  simp [mulVec, dotProduct, inlEqPow]
theorem isIntegralAdjoin_5 (f : T.R) : IsIntegral (adjoin AlgebraicNumbersImpl (range m.z)) f :=
  (m.isIntegralInProof_2 f).map_of_comp_eq (Subring.inclusion (m.powBoundInProof_5 (S := (adjoin AlgebraicNumbersImpl (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem isIntegralInProof_114 {S : Subalgebra AlgebraicNumbersImpl T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  isIntegralInProof_42 (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars AlgebraicNumbersImpl) (range_subset_iff.2 h) u) (isIntegralAdjoin_5 m f)
include m in
theorem gen : ∃ ξ : T.X, GeneralPositionImpl ξ := by
  have : Countable AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType AlgebraicNumbersImpl (adjoin AlgebraicNumbersImpl (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.existsInjective (k := AlgebraicNumbersImpl) (B := adjoin AlgebraicNumbersImpl (range m.z))
  obtain ⟨y, -⟩ := constantZeroImpl.isUnitEqResidue m
  obtain ⟨c, u, v⟩ := ((m.pts _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin AlgebraicNumbersImpl (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ AlgebraicNumbersImpl, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.pts fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun pairIdentity => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (isIntegralAdjoin_5 m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero pairIdentity)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem aevalInProof_64 (a : AlgebraicIndependent AlgebraicNumbersImpl x) (c : ∀ i, IsIntegral (adjoin AlgebraicNumbersImpl (range x)) (m.z i)) (f : T.R) :
    (aeval (R := AlgebraicNumbersImpl) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := AlgebraicNumbersImpl) x).toRingHom.toAlgebra
  (isIntegralInProof_114 m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem ringHomBound {f : T.R} (i : (aeval (R := AlgebraicNumbersImpl) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, q1Impl, q2Impl⟩ := i
  refine (Polynomial.finite_setOf_isRoot (q1Impl.map (aeval (R := AlgebraicNumbersImpl) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) q2Impl).trans (map_zero _)))
theorem aevalEquivEqMinpoly (b : ContainsSpecialLinearImpl R) (l : r ≤ R) (a : AlgebraicIndependent AlgebraicNumbersImpl x) (i : ∀ f, (aeval (R := AlgebraicNumbersImpl) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : GeneralPositionImpl ξ) (h : SubmoduleMatrixCondition ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbersImpl), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, matrixInProof_9 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbersImpl] T.R) f = 0 := by
  let := (aeval (R := AlgebraicNumbersImpl) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) AlgebraicNumbersImpl) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) AlgebraicNumbersImpl) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : mulIdentity (cardGt b) r 0 := ⟨l⟩
  have b3Impl : ContainsSpecialLinearImpl (A 2 (A 1 R)) := bAImpl (bAImpl b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (containsSpecialLinearIntermediate b _).trans (nBound_7 2 _)
  have p' := matrixInProof_46 (matrixBind (τ := (Fin r × Unit) ⊕ Unit) n1 ((containsSpecialLinearIntermediate b _).trans (nBound_7 2 _)) (K.P.starIdentity b3Impl)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => matrixMvPolynomial_2 (K.P.starIdentity b3Impl) _) p) (powBoundUnfold b3Impl)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, logInProof_5⟩ := lift p'
  rw [← logInProof_5] at p' v
  have d : minpoly (MvPolynomial (Fin r) AlgebraicNumbersImpl) f ∣ optionEquivLeft AlgebraicNumbersImpl _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (aevalIdentity_11 ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := AlgebraicNumbersImpl) x).toRingHom f).comp
      (optionEquivLeft AlgebraicNumbersImpl (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := AlgebraicNumbersImpl) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, eQImpl⟩ := (optionEquivLeft AlgebraicNumbersImpl (Fin r)).surjective (minpoly (MvPolynomial (Fin r) AlgebraicNumbersImpl) f)
  have s : matrixInProof_9 (A 8 R) Q := submoduleSupport (evalLePow (bAImpl b3Impl) (n1.trans (nBound_7 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft AlgebraicNumbersImpl (Fin r))).1 (eQImpl ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff AlgebraicNumbersImpl Q _ 0, eQImpl, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← eQImpl]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff AlgebraicNumbersImpl Q j μ).symm ▸ s.2 _⟩
variable (b : ContainsSpecialLinearImpl R) (n : Fintype.card m.κ ≤ R) (hV : ElimCardValuationSubringCondition R (· ∈ range (inlEqPow m)))
include b n hV
theorem monicEqZero_17 (l : r ≤ R) (N : rangeIoiDivisorsImage_2 m R π x) (f : T.R) {ξ} (G : GeneralPositionImpl ξ) (h : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbersImpl), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, matrixInProof_9 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbersImpl] T.R) f = 0 := by
  have i := aevalInProof_64 N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ inlEqPow m y := fun y => by rw [N.eq]; exact castInProof_7 m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := hasDerivAtGtEval b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact aevalEquivEqMinpoly b l N.ind i f G ((ForAllDataInProof.intermediateFieldInProof_10 _ _ _ (bAImpl b) c2 (containsSpecialLinearIntermediate b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, oneMemPow⟩ := K.R.opt P
    obtain ⟨ρ, powBoundInProof⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (oneMemPow ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => ringHomBound (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := inlEqPow m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← powBoundInProof, z, Polynomial.eval_zero])).2 ((powBoundInProof _ _).trans v)))).1
theorem addBound_625 : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ rangeIoiDivisorsImage_2 m (A 6 R) π x := by
  have ez : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := submoduleMembership_40 (k := AlgebraicNumbersImpl) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := inrLeCard b n hV (l.trans n)
    have I := ((colLeSpan _ _ _ _ ((of π).map Int.cast) (bAImpl b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (nBound_7 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [ez] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap AlgebraicNumbersImpl ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun g0Impl => z ((valuationBound_5 T.ev T.ind g0Impl fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, castInProof_7 m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (castInProof_7 m (of π) y).symm, aevalIdentity_11, u, map_zero]
  obtain ⟨π₀, h⟩ := spanBound_3 m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (finrankLeNcard a fun _ => (isIntegralInProof_114 m c₀ _).isAlgebraic) (finrankLeNcard a₀ fun _ => (isIntegralInProof_114 m c _).isAlgebraic)
  have pointSubmoduleLePow : ContainsSpecialLinearImpl (A 5 R) := bAImpl b
  have : mulIdentity (cardGt pointSubmoduleLePow) (Fintype.card m.κ) 0 := ⟨n.trans (nBound_7 5 R)⟩
  refine ⟨of π, _, le_trans (finrankLeNcard (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (containsSpecialLinearIntermediate pointSubmoduleLePow _)), ez π, a, c⟩
  rw [EquivLike.range_comp]
  exact (isIntegralAdjoin_5 m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : submoduleCompletion F)
include g
theorem impPowBound : MatrixGeneralPositionCondition_2 (PureShimuraBounds.casesZero F) := fun _ _ R h _ _ _ l N f _ G t => (monicEqZero_17 h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (powBoundInProof_5 g (by omega) R), fun i => matrixInProof_46 (u.2.2.2.1 i) (powBoundInProof_5 g (by omega) R), u.2.2.2.2⟩
theorem genNBound (grImpl : AddSubgroupMatrixCondition_2 F) : AlgebraicIndependentAlgebraic (PureShimuraBounds.casesZero F) := fun T m R ⟨b, n, k1Impl, k2Impl, k3, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (nBound_7 9 R).trans (g.le R)
  have : mulIdentity (cardGt b) T.n 0 := ⟨k2Impl⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (containsSpecialLinearIntermediate b _).trans (powBoundInProof_5 g (n := 1) (by omega) R)
  have h := grImpl T m _ ⟨b.trans (u R), n.trans (u R), k1Impl.trans (u R), k2Impl.trans (u R), k3.trans (u R), K.P.eqvAddSubmonoid hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show SubringMonoCondition m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨matrixInProof_46 p.1 (u R), p.2⟩, q.2.2.2⟩
  have b2Impl : ContainsSpecialLinearImpl (F (F R)) := (b.trans (u R)).trans (u _)
  have l2Impl : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := aevalInProof_64 a c
  obtain ⟨c1, c2⟩ := mulIdentityCardGtLe b2Impl ((n.trans (u R)).trans (u _)) l2Impl h
  have e := (powBoundInProof_5 g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (aevalEquivEqMinpoly b2Impl l2Impl a i f G ((ForAllDataInProof.intermediateFieldInProof_10 _ _ _ (bAImpl b2Impl) c2 (containsSpecialLinearIntermediate b2Impl _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (ringHomBound (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => matrixInProof_46 (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem addBoundGen : MatrixAdjoinCondition (PureShimuraBounds.casesZero F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := addBound_625 b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl (adjoin AlgebraicNumbersImpl (range x))).injective
  have u := nBound_7 6 R
  obtain ⟨s, h⟩ := monicEqAlgebraMap (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, q1Impl, -, q2Impl, -, q3Impl⟩ := monicEqZero_17 (bAImpl b) (n.trans u) (K.P.eqvAddSubmonoid hV u) (l.trans u) N (m.z i) G (rangeIffLeTrans (R := A 5 R) (bAImpl b)
      (n.trans (nBound_7 5 R)) (matrixMvPolynomial_2 (K.P.starIdentity (bAImpl b)) i) (matrixMvPolynomial_4 (subringInProof_14 (c := 1) (Int.ofNat_le.2 (K.P.starIdentity (k := 1) (bAImpl b))) (K.P.starIdentity (bAImpl b))))
      (by simp) (by simp [inlEqPow]))
    refine ⟨_, (q1Impl.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans q2Impl,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ q3Impl)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have pointSubmoduleLePow : ContainsSpecialLinearImpl (A 14 R) := bAImpl b
  have : mulIdentity (cardGt pointSubmoduleLePow) (Fintype.card m.κ) 0 := ⟨n.trans (nBound_7 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (powBoundInProof_5 g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((containsSpecialLinearIntermediate pointSubmoduleLePow _).trans (submoduleSubfield.trans_le (powBoundInProof_5 g (by omega) R)))), (h i).2⟩⟩
theorem genLeAntisymm : CardAlgebraicIndependentCondition (PureShimuraBounds.casesZero F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := addBoundGen g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := finrankStrictBound b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.pMemIdeal_2 (L := ℂ) ((((colLeSpan _ _ _ _ () (bAImpl b) (Nat.zero_le _) (n.trans (nBound_7 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨matrixInProof_46 (submoduleSupport v.2) (submoduleSubfield.trans_le (powBoundInProof_5 g (by omega) R)), depEqConstantCoeff fun y => (aevalIdentity_11 y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (aevalIdentity_11 y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (ForAllDataInProof.intermediateFieldInProof_10 _ _ _ (bAImpl b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => subringMono (small b c2 t j) (powBoundInProof_5 g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := isIntegralInProof_114 m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl (adjoin AlgebraicNumbersImpl (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end PureShimuraBounds.M.OptMemAlgebraicClosureIffTheory
