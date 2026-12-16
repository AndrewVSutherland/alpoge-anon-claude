import P.PureShimuraBounds.AlgebraicPointConditions.BallCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.K.P Metric PureShimuraBounds.CanonicalModels
open SiegelModularVarieties (IdealIndRenameBindData)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def evalIdentity_12 (c : μ × subringInProof_17 κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := valuationLtOne_3 fun w => c (m, w)
def natDegreeBound (g : subringInProof_17 κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem inrIdentity_5 (g : subringInProof_17 κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (valuationLtOne_3 g)) * v i = natDegreeBound g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [valuationLtOne_3, finsuppAntidiagIffDegree, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem sumIdentity_107 (g : subringInProof_17 κ d → ℂ) : (valuationLtOne_3 g).IsHomogeneous k ↔ ∀ w, (finsuppAntidiagIffDegree w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (coeffIdentity_27 g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (finsuppAntidiagIffDegree : subringInProof_17 κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((coeffIdentity_27 g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (coeffEqZero_5 g q)).elim
theorem valueEqZero_407 (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : subringInProof_17 κ d → ℂ, (∀ y, y ∈ Y → eval y (valuationLtOne_3 g) = 0) → natDegreeBound g (x, v) = 0 := by
  refine ⟨fun u g z => (inrIdentity_5 g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, subringEqP t.2 ▸ (inrIdentity_5 _ x v).trans (u _ ((subringEqP t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem valuationConditionGt_4 (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : ElimCardValuationSubringCondition R (· ∈ Y)) (y' : ElimCardValuationSubringCondition R (· ∈ Y')) :
    ElimCardValuationSubringCondition (A 6 R) fun c : μ × subringInProof_17 κ k → ℂ => ValuationCondition Y Y' k (evalIdentity_12 c) := by
  have b1Impl : ContainsSpecialLinearImpl (A 1 R) := b.trans (P.rBound_3 1 R)
  have I := by
    have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
    have := (logDet.subringLinearMap (s := cardGt b) y).comp
    exact ((ForAllDataInProof.colLeSpan Unit κ (A 1 R) (fun p => p.2 ∈ Y) () b1Impl (Nat.zero_le _) (n.trans (P.rBound_3 1 R)) (addSubmonoidImp b)).2 _ (Set.mem_insert _ _)).1
  rw [addIdentity_20] at I
  have pointSubmoduleLePow : ContainsSpecialLinearImpl (A 5 R) := b.trans (P.rBound_3 5 R)
  have : mulIdentity (cardGt pointSubmoduleLePow) R 0 := ⟨P.rBound_3 5 R⟩
  have : mulIdentity (cardGt pointSubmoduleLePow) (Fintype.card κ) 0 := ⟨n.trans (P.rBound_3 5 R)⟩
  have : mulIdentity (cardGt pointSubmoduleLePow) (Fintype.card μ) 0 := ⟨n'.trans (P.rBound_3 5 R)⟩
  have : mulIdentity (cardGt pointSubmoduleLePow) k 0 := ⟨l.trans (P.rBound_3 5 R)⟩
  have := (logDet.subringLinearMap (s := cardGt pointSubmoduleLePow) y).comp
  have := (logDet.subringLinearMap (s := cardGt pointSubmoduleLePow) y').comp
  have h1 : valuationSubringInProof ℂ (cardGt pointSubmoduleLePow) (fun p : (μ × subringInProof_17 κ k → ℂ) × (κ → ℂ) => matrixInProof_44 (evalIdentity_12 p.1) p.2) 30 :=
    valuationSubringInProof.continuousAtGt (f := fun p m => eval p.2 (valuationLtOne_3 fun w => p.1 (m, w))) ⟨subgroupEquivEval _ _ _, natDegreeNeEval_2 _ _⟩ fun _ => rfl
  have h2 : ∀ d [mulIdentity (cardGt pointSubmoduleLePow) d 0], valuationSubringInProof ℂ (cardGt pointSubmoduleLePow) (fun p : (subringInProof_17 κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => natDegreeBound p.1 p.2) 30 := fun d _ =>
    ⟨subgroupEquivEval _ _ _, by unfold natDegreeBound; exact natDegreeNeEval_2 _ _⟩
  have := valuationSubringInProof.comp₂ (g := fun (c : μ × subringInProof_17 κ k → ℂ) x => matrixInProof_44 (evalIdentity_12 c) x) h1
  have := valuationSubringInProof.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => natDegreeBound g q) (h2 k)
  have := valuationSubringInProof.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => natDegreeBound g q) (h2 (A 5 R))
  have h3 : logDet intermediateFieldInProof_2 (cardGt pointSubmoduleLePow) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : subringInProof_17 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (valuationLtOne_3 g) = 0) →
      natDegreeBound g q = 0) 60 := ⟨subgroupEquivEval _ _ _, aMembership_2 _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : subringInProof_17 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (valuationLtOne_3 g) = 0) →
      natDegreeBound g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.continuousAtGt (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : logDet intermediateFieldInProof_2 (cardGt pointSubmoduleLePow) (fun _ (c : μ × subringInProof_17 κ k → ℂ) => (∀ m w, (finsuppAntidiagIffDegree w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → matrixInProof_44 (evalIdentity_12 c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ matrixInProof_44 (evalIdentity_12 c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ matrixInProof_44 (evalIdentity_12 c) x' = s • matrixInProof_44 (evalIdentity_12 c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, natDegreeBound (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨subgroupEquivEval _ _ _, mvPolynomialValuationSubring _ _⟩
  refine eqvAddSubmonoid (h4.continuousAtGt (S' := fun _ c => ValuationCondition Y Y' k (evalIdentity_12 c)) fun _ c => ⟨fun g => ⟨fun m => (sumIdentity_107 _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.imm _ m _ ((valueEqZero_407 I m _).2 ((hT q).1 t)) fun j => (inrIdentity_5 _ _ _).trans (z j)⟩, fun ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ =>
    ⟨fun m => (sumIdentity_107 _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, continuousLinearMapInProof, fun x m w t z =>
      subgroupInProof_2 (x, w) m ((hT _).2 ((valueEqZero_407 I m _).1 t)) fun j => (inrIdentity_5 _ _ _).symm.trans (z j)⟩⟩).h ((cardGtMvPolynomial pointSubmoduleLePow 99).trans_eq (addIdentity_20 1 5 R))

theorem natDegreeNeEval (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × subringInProof_17 κ k) ℂ, ∀ c, eval c P = matrixInProof_44 (evalIdentity_12 c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [matrixInProof_44, evalIdentity_12, evalEqSum_3]⟩

theorem small (constantCoeffEqAlgebraMap : SubgroupAlgebraicIndependent) (subringEqOne : EvalExpCondition) (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : ElimCardValuationSubringCondition R (· ∈ Y))
    (y' : ElimCardValuationSubringCondition R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : ValuationCondition Y Y' k a₀) (coeffIffRange : ∀ c : ℂ → μ × subringInProof_17 κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, ValuationCondition Y Y' k (evalIdentity_12 (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => matrixInProof_44 (evalIdentity_12 (c t)) x) (e • matrixInProof_44 (evalIdentity_12 (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ matrixInProof_9 (A 90 R) (a m)) ∧ ∀ x ∈ Y, IdealIndRenameBindData (matrixInProof_44 a₀ x) (matrixInProof_44 a x) := by
  have G := valuationConditionGt_4 b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × subringInProof_17 κ k → ℂ, a₀ = evalIdentity_12 c₀ :=
    ⟨fun p => (a₀ p.1).coeff (finsuppAntidiagIffDegree p.2), funext fun m => (subringEqP (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, ContainsSpecialLinearImpl (A j R) := fun j => b.trans (P.rBound_3 j R)
  have evalEqPow : ∀ j, 6 ≤ j → logDet intermediateFieldInProof_2 (cardGt (B j)) (fun _ (c : μ × subringInProof_17 κ k → ℂ) => ValuationCondition Y Y' k (evalIdentity_12 c)) 9 ∧ (∀ m, valuationSubringInProof ℂ (cardGt (B j))
      (fun p : (μ × subringInProof_17 κ k → ℂ) × (κ → ℂ) => matrixInProof_44 (evalIdentity_12 p.1) p.2 m) 30) ∧ mulIdentity (cardGt (B j)) (contDiffAtEqFderiv ℂ (μ × subringInProof_17 κ k → ℂ)) 9 ∧
      mulIdentity (cardGt (B j)) (Fintype.card κ) 0 ∧ mulIdentity (cardGt (B j)) k 0 := fun j o => by
    have : mulIdentity (cardGt (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.rBound_3 j R)⟩
    have : mulIdentity (cardGt (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.rBound_3 j R)⟩
    have : mulIdentity (cardGt (B j)) k 0 := ⟨l.trans (P.rBound_3 j R)⟩
    exact ⟨⟨subgroupEquivEval _ _ _, eqvAddSubmonoid G ((monotoneIterateOfIdLeLtAckRightLe_2 o R).trans ((cardGt (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      valuationSubringInProof.continuousAtGt (f := fun p : (μ × subringInProof_17 κ k → ℂ) × (κ → ℂ) => eval p.2 (valuationLtOne_3 fun w => p.1 (m, w))) ⟨subgroupEquivEval _ _ _, natDegreeNeEval_2 _ _⟩ fun _ => rfl, ⟨subgroupEquivEval _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, MvPolynomialMatrixCondition ℂ (A 16 R) x → ∀ i j, matrixInProof_44 (evalIdentity_12 c₀) x j ≠ 0 → IsAlgebraicSubringCondition (A 20 R) (matrixInProof_44 (evalIdentity_12 c₀) x i / matrixInProof_44 (evalIdentity_12 c₀) x j) := fun x m s i j e => by
    obtain ⟨k1Impl, k2Impl, _, _, _⟩ := evalEqPow 16 (by omega)
    have := k1Impl.comp
    have := valuationSubringInProof.comp₂ (g := fun (c : μ × subringInProof_17 κ k → ℂ) x => matrixInProof_44 (evalIdentity_12 c) x i) (k2Impl i)
    have := valuationSubringInProof.comp₂ (g := fun (c : μ × subringInProof_17 κ k → ℂ) x => matrixInProof_44 (evalIdentity_12 c) x j) (k2Impl j)
    have D : ElimCardValuationSubringCondition (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × subringInProof_17 κ k → ℂ, ValuationCondition Y Y' k (evalIdentity_12 c) ∧ ¬matrixInProof_44 (evalIdentity_12 c) p.1 j = 0 ∧
      p.2 * matrixInProof_44 (evalIdentity_12 c) p.1 j = matrixInProof_44 (evalIdentity_12 c) p.1 i := addSubmonoidImp (B 16)
    have c1 : contDiffAtEqFderiv ℂ (κ → ℂ) ≤ A 1 (A 16 R) := containsSpecialLinearIntermediate (B 16) _
    have c2 : contDiffAtEqFderiv ℂ ℂ ≤ A 1 (A 16 R) := containsSpecialLinearIntermediate (B 16) _
    rw [addIdentity_20] at D c1 c2
    have := ((ForAllDataInProof.intermediateFieldInProof_10 _ _ _ (B _) c1 c2 _ D () x (matrixInProof_44 (evalIdentity_12 c₀) x i / matrixInProof_44 (evalIdentity_12 c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [addIdentity_20] at this
      exact addIdentity_20 1 19 R ▸ ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ (B _) (c1.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) (c2.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) _ _
        (monotoneIterateOfIdLe s (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := natDegreeNeEval (k := k) x i
    obtain ⟨Q, q2Impl⟩ := natDegreeNeEval (k := k) x j
    obtain ⟨γ, r2, addBound, e1, zMod_4⟩ := constantCoeffEqAlgebraMap _ _ _ P Q (B _) G (by simpa only [p2, q2Impl] using t)
    obtain ⟨e, h⟩ := coeffIffRange γ r2 addBound x m
    simp only [p2, q2Impl] at zMod_4 e1
    exact zMod_4 ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨k1Impl, k2Impl, _, _, _⟩ := evalEqPow 20 (by omega)
  have := k1Impl.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // MvPolynomialMatrixCondition ℂ (A 20 R) p.1 ∧ IsAlgebraicSubringCondition (A 20 R) p.2.1 ∧ p.2.1 * matrixInProof_44 (evalIdentity_12 c₀) p.1 p.2.2.2 = matrixInProof_44 (evalIdentity_12 c₀) p.1 p.2.2.1},
      logDet intermediateFieldInProof_2 (cardGt (B 20)) (fun _ (c : Unit × (μ × subringInProof_17 κ k → ℂ)) => p.1.2.1 * matrixInProof_44 (evalIdentity_12 c.2) p.1.1 p.1.2.2.2 = matrixInProof_44 (evalIdentity_12 c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : CsImpl ℂ (cardGt (B 20)) x 0 := ⟨s1⟩
    have : CsImpl ℂ (cardGt (B 20)) w 0 := ⟨fun _ => s2⟩
    have := valuationSubringInProof.comp₂ (g := fun (c : μ × subringInProof_17 κ k → ℂ) x => matrixInProof_44 (evalIdentity_12 c) x i) (k2Impl i)
    have := valuationSubringInProof.comp₂ (g := fun (c : μ × subringInProof_17 κ k → ℂ) x => matrixInProof_44 (evalIdentity_12 c) x j) (k2Impl j)
    exact ⟨subgroupEquivEval _ _ _, aMembership_2 _ _⟩
  have D := addSubmonoidImp (B 20) (h := logDet.depGt (S := fun _ (c : Unit × (μ × subringInProof_17 κ k → ℂ)) => ValuationCondition Y Y' k (evalIdentity_12 c.2)) (h' := logDet.hIntervalIntegrableGt (h := this)))
  have c1 : contDiffAtEqFderiv ℂ (μ × subringInProof_17 κ k → ℂ) ≤ A 1 (A 20 R) := containsSpecialLinearIntermediate (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := containsSpecialLinearIntermediate (B 20) _
  rw [addIdentity_20] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (ForAllDataInProof.intermediateFieldInProof_10 Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [addIdentity_20] at r
  have s := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [addIdentity_20] at s
  have nz : ∀ {a}, ValuationCondition Y Y' k a → ∀ x ∈ Y, ∃ j, matrixInProof_44 a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨evalIdentity_12 c, fun m => ⟨g.hom m, matrixInProof_211 (fun w => impOfNatLe (s ((m, w), ())) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) (c2.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R))⟩, fun x m => ?_⟩
  have aevalEqZero : ∀ i j, matrixInProof_44 (evalIdentity_12 c₀) x i * matrixInProof_44 (evalIdentity_12 c) x j = matrixInProof_44 (evalIdentity_12 c₀) x j * matrixInProof_44 (evalIdentity_12 c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := evalEqPow 6 le_rfl
    have := subringEqOne κ (A 7 R) (· ∈ Y) (evalIdentity_12 c₀ i * evalIdentity_12 c j - evalIdentity_12 c₀ j * evalIdentity_12 c i) (B _) (n.trans (P.rBound_3 _ R)) (matrixCommuteEq y (P.rBound_3 _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((containsSpecialLinearIntermediate (B 6) _).trans_eq (addIdentity_20 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [addIdentity_20] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), monotoneIterateOfIdLe s (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have primrecGtUnpair := u j
    simp only [matrixInProof_44] at u1 primrecGtUnpair e
    rw [map_sub, map_mul, map_mul, ← u1, ← primrecGtUnpair]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨matrixInProof_44 (evalIdentity_12 c) x o / matrixInProof_44 (evalIdentity_12 c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((aevalEqZero o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, aevalEqZero, mul_comm]

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.KillKillData
