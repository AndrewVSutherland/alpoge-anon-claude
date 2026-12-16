import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.SpreadingOutSubrings.MetricStrictBound
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.PureShimuraBounds.SpreadingOutSubrings.NRow

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimuraBounds.K.P
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData idealEqFinrank)
open M (inlEqPow modelInProof_2 SubringMatrixCondition_5 submoduleAddSubmonoid GeneralPositionImpl CardAlgebraicIndependentCondition GeneralPositionMatrixCondition)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem impAevalIff (h : SubmoduleMatrixCondition ℂ R a u) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a u := fun x => (h x).imp fun _ p => ⟨matrixInProof_46 p.1 l, p.2⟩
theorem mvPolynomialRec (h : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 i) a u) (l : i ≤ j := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 j) a u := impAevalIff h (s.up l)
theorem recInProof_5 {f : σ → β} (h : ∀ i, SubmoduleMatrixCondition ℂ R a (f i)) : SubmoduleMatrixCondition ℂ R a f := fun x => h x.1 x.2
theorem recInProof_6 {v : γ} (h : SubmoduleMatrixCondition ℂ R a u) (h' : SubmoduleMatrixCondition ℂ R a v) : SubmoduleMatrixCondition ℂ R a (u, v) := Sum.rec h h'
theorem singleOneVecMul {G : FlipCondition N ℂ} (h : ∀ i j, SubmoduleMatrixCondition ℂ R a (G i j)) : SubmoduleMatrixCondition ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : SubringMatrixCondition_5 s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem isAlgClosedIsLocalRing (φ : β → ℂ → ℂ) [h : valuationSubringInProof ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (mulIdentity.submatrixIdentity h'.c).le
  rw [s.succImpl]
  exact r1 α β _ (s.factorialBoundIdentity k) (mulIdentity.submatrixIdentity c1).le (mulIdentity.r c1).le a u c hu (polynomialNotForall h'.h e o)
theorem idealSpan (φ : β → ℂ) [h : valuationSubringInProof ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a (φ u) :=
  isAlgClosedIsLocalRing r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem natDegreeBound [mulIdentity s (contDiffAtEqFderiv ℂ α) 1] [mulIdentity s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a y) (hz : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a z)
    (l : 20 ≤ k) : (SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a w → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a x) ∧ (SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a x → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => isAlgClosedIsLocalRing r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (recInProof_6 h (recInProof_6 hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := idealSpan r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (recInProof_6 h (recInProof_6 hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : logDet intermediateFieldInProof_2 s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 2)) a c := by
  have h' := h.up l
  have c1 := (mulIdentity.submatrixIdentity h'.c).le
  have w := ((ForAllDataInProof.intermediateFieldInProof_10 (α × β) ℂ _ (s.factorialBoundIdentity k) c1 (mulIdentity.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.succImpl]
  exact r1 α β _ (s.factorialBoundIdentity _) (mulIdentity.submatrixIdentity c2).le (mulIdentity.r c2).le a u c (mvPolynomialRec hu) (impAevalIff w ((a2 _).trans (s.succImpl k).ge))
variable [FInProof intermediateFieldInProof_2 s] [mulIdentity s (contDiffAtEqFderiv ℂ α) 1] [mulIdentity s N 0]
theorem bindEqAdd {G Y : FlipCondition N ℂ} {r v : MatrixMvPolynomialCondition N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 30) a (G i j))
    (hvImpl : ∀ i, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 30) a (v i)) (i : Fin N) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 32) a (r i) :=
  fin r1 a2 (fun (u : FlipCondition N ℂ × MatrixMvPolynomialCondition N ℂ) t => ∃ r : MatrixMvPolynomialCondition N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (recInProof_6 (singleOneVecMul hG) (recInProof_5 hvImpl)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : LieLattice N} [submoduleInProof_25 s L 0] [mulIdentity s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : TotalDegreeCondition R Q) (o : 1 ≤ R) {cc : Fin N → FlipCondition N ℂ} {G g : FlipCondition N ℂ}
    (𝒟 : Finset (FlipCondition N ℚ)) (d : ∀ h, Lie.IsUnitCondition L h → ∃ δ ∈ 𝒟, ∃ k, constantCoeffEqAdd (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * idealEqFinrank δ) (isUnitDet_2 : IsUnit g) (existsCastSubmatrix : ∀ x, g * continuousInProof_2 cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 60) a (cc j i k))
    (hG : ∀ i j, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 60) a (G i j)) (e) : SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 62) a ((constantCoeffEqAdd (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := subringEqP ((mvPolynomialBound_12 (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 isUnitDet_2
  by_cases m : e ∈ Set.range (finsuppAntidiagIffDegree : subringInProof_17 (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : matrixInProof_9 R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact subringInProof_14 (q.2 m) o⟩
    have := valuationSubringInProof.aevalEqEval (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → FlipCondition N ℂ) × FlipCondition N ℂ) t => ∃ (g : FlipCondition N ℂ) (f : subringInProof_17 (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : MatrixMvPolynomialCondition N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : MatrixMvPolynomialCondition N ℂ, eval x (valuationLtOne_3 f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (recInProof_6 (recInProof_5 fun j => singleOneVecMul (hc j)) (singleOneVecMul hG))
      ⟨g, _, ⟨u, existsCastSubmatrix⟩, fun x => (congrArg _ dg).trans (evalIdentity_137 _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (constantCoeffEqAdd (Int.castRingHom ℂ) (idealEqFinrank δ * g * G) Q).coeff (finsuppAntidiagIffDegree m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 isUnitDet_2), isHomogeneousEqEval u existsCastSubmatrix l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (finsuppAntidiagIffDegree m)) ?_) (coeffIdentity_27 f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (evalIdentity_137 _ (g' * G) Q x).trans (e x).symm)
    show _ = constantCoeffEqAdd _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, mulIdentity_71 _ k, w, mvPolynomialIdentity_43]
  · rw [show (constantCoeffEqAdd (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (coeffEqZero_5 _ m)]
    exact mvPolynomialRec (isAlgClosedIsLocalRing r1 (fun (_ : FlipCondition N ℂ) t => t) (singleOneVecMul hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [FInProof intermediateFieldInProof_2 s] in
theorem singleIdentity_5 [mulIdentity s n 0] {B : Type} [CommRing B] {P : RangeIsAlgClosedCondition B N n} (ok : P.SubringLamCondition) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.supportMemIdeal (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) a (ε x) → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 32) a (ε (P.supportMemIdeal u e i)))
    (k2Impl : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.supportMemIdeal [i] b j - P.l i j * P.supportMemIdeal [i] b k)) :
    (∀ i j k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.supportMemIdeal (i :: w j) (b j) k = P.d i (P.supportMemIdeal (w j) (b j) k) + (P.supportMemIdeal (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (33 + 2 * u.length)) a (ε ((P.supportMemIdeal u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := idealSpan r1 (fun u : (MatrixMvPolynomialCondition n ℂ × MatrixMvPolynomialCondition n ℂ) × MatrixMvPolynomialCondition n ℂ × MatrixMvPolynomialCondition n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (recInProof_6 (recInProof_6 (recInProof_5 fun i => hj [] i k (by simp)) (recInProof_5 fun i => hj [i] e j (by simp)))
          (recInProof_6 (recInProof_5 fun i => hj [] i j (by simp)) (recInProof_5 fun i => hj [i] e k (by simp))))
      rw [show P.supportMemIdeal [] e = P.l e from rfl, k2Impl]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := idealSpan r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (MatrixMvPolynomialCondition N ℂ × MatrixMvPolynomialCondition N ℂ) × MatrixMvPolynomialCondition N ℂ × MatrixMvPolynomialCondition N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (recInProof_6 (hd _ i _ (ih j k))
          (recInProof_6 (recInProof_6 (recInProof_5 fun p => mvPolynomialRec (ih j p)) (recInProof_5 fun p => mvPolynomialRec (g i p k)))
            (recInProof_6 (recInProof_5 fun p => mvPolynomialRec (g i p j)) (recInProof_5 fun p => mvPolynomialRec (ih p k)))))
      rw [show P.supportMemIdeal (i :: u) e = P.d i ∘ P.supportMemIdeal u e + P.supportMemIdeal u e ᵥ* P.Γ i from rfl, polynomialIdentity_2 _ _ _ _ j k (ok.aevalEqPolynomial i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact mvPolynomialRec this
end PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
