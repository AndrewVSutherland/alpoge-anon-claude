import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.MainMulVecInjective
import P.PureShimuraVarieties.SiegelSets.NormLePow
import P.PureShimuraVarieties.SiegelSets.UpMax

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
open PureShimura PureShimura.L PureShimura.N.endInProof Matrix K
open SiegelModularVarieties (matrixInProof_33)
variable {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) {w : MatrixMvPolynomialCondition D.n ℝ} {G : FlipCondition D.n ℤ}
def submoduleAddSubmonoid (R : ℕ) (G : FlipCondition D.n ℤ) (U : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) : Prop := (∀ i j, |G i j| ≤ R) ∧ ∀ x, x ∈ U ↔ ∃ v, matrixInProof_33 G *ᵥ v = x
def AbsLeAbsOfNonnegCondition (Q : FlipCondition D.n ℝ) (J : Set (Fin D.n)) (w : MatrixMvPolynomialCondition D.n ℝ) : Prop := (∀ i ∈ J, (Q *ᵥ w) i = 0) ∧
  (∀ z, (∀ i ∈ J, (Q *ᵥ z) i = 0) → ∀ v, ad D.L ℝ w *ᵥ v = (2 : ℝ) • v → ad D.L ℝ w *ᵥ ad D.L ℝ z *ᵥ v = (2 : ℝ) • ad D.L ℝ z *ᵥ v) ∧
  ∀ v a b c e, a = ad D.L ℝ w *ᵥ v - (2 : ℝ) • v → b = ad D.L ℝ w *ᵥ a + a → c = ad D.L ℝ w *ᵥ b - b →
    e = ad D.L ℝ w *ᵥ c + (2 : ℝ) • c → ad D.L ℝ w *ᵥ e = 0
def diagonalFMembership (Q : FlipCondition D.n ℝ) (J : Set (Fin D.n)) (π : FlipCondition D.n ℝ) : Prop := ∃ w, AbsLeAbsOfNonnegCondition Q J w ∧ πᵀ = π ∧
  (∀ x, ad D.L ℝ w *ᵥ π *ᵥ x = (2 : ℝ) • π *ᵥ x) ∧ ∀ x, ad D.L ℝ w *ᵥ x = (2 : ℝ) • x → π *ᵥ x = x
theorem diagonalFMembershipCountable (Q : FlipCondition D.n ℝ) (J) : {π | diagonalFMembership Q J π}.Countable := by
  choose! w h using fun π (h : diagonalFMembership Q J π) => h
  let T := fun π => LinearMap.toContinuousLinearMap (ad D.L ℝ (w π)).mulVecLin
  have k : ∀ π π', diagonalFMembership Q J π → diagonalFMembership Q J π' → ‖T π - T π'‖ < 1 → π * π' = π' := fun π π' a b d => mulVec_injective (funext fun x =>
    (mulVec_mulVec _ _ _).symm.trans ((h π a).2.2.2 _ (mapSubMapSmulEq d ((h π' b).1.2.1 _ (h π a).1.1) ((h π' b).2.2.1 x) ((h π a).1.2.2 _))))
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun π => Metric.ball (T π) 2⁻¹) (fun π a π' b n =>
    Metric.ball_disjoint_ball (le_of_not_gt fun d => n ?_)) (fun _ _ => Metric.isOpen_ball) fun _ _ => Metric.nonempty_ball.2 (by norm_num)
  rw [show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, dist_eq_norm] at d
  have := congrArg transpose (k π π' a b d)
  rwa [transpose_mul, (h π a).2.1, (h π' b).2.1, k π' π b a (norm_sub_rev (T π) _ ▸ d)] at this
theorem totalDegreeEqAeval {q : ℚ} (h : IsAlgebraicSubringCondition R (q : ℝ)) : IsAlgebraicSubringCondition R q := P.memLiftsLiftsIffCoeffLifts (Rat.castHom ℝ) h
theorem coeffGt (s : Sc) (n : ℕ) {q : ℚ} {j : ℕ} [MvPolynomialCarrier_3 ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by decide) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 n) q := K.integralBound (K := ℚ) (b := q) s n l ()
theorem bindEqAdd {σ τ : Type} [Fintype σ] (B : ContainsSpecialLinearImpl R) (c : Fintype.card (Option σ) ≤ R) {M : τ → σ → ℚ} {g : τ → ℚ} (m : ∀ t s, IsAlgebraicSubringCondition R (M t s))
    (h : ∀ t, IsAlgebraicSubringCondition R (g t)) {z : σ → ℚ} (e : ∀ t, M t ⬝ᵥ z + g t = 0) : ∃ z', (∀ t, M t ⬝ᵥ z' + g t = 0) ∧ ∀ s, IsAlgebraicSubringCondition (A 1 R) (z' s) := by
  have k : ∀ t (x : Option σ → ℚ), (fun o => ((o.elim (g t) (M t) : ℚ) : ℂ)) ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔
      g t * x none + M t ⬝ᵥ (fun i => x (some i)) = 0 := fun t x => by
    simp only [dotProduct, Fintype.sum_option, Option.elim]
    norm_cast
  obtain ⟨x, ⟨a, b⟩, d⟩ := (ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Option σ) R (Set.range fun t o => ((o.elim (g t) (M t) : ℚ) : ℂ)) B c (by
    rintro _ ⟨t, rfl⟩ ⟨_ | o, _⟩
    exacts [P.algebraMapIff_2 (Rat.castHom ℂ) (h t), P.algebraMapIff_2 (Rat.castHom ℂ) (m t o)])).2 (.X none)
    ((MvPolynomial.totalDegree_X _).trans_le (le_trans (by decide) B))
    ⟨fun o => o.elim 1 z, Set.forall_mem_range.2 fun t => (k t _).2 (by simpa [add_comm] using e t), by simp⟩
  replace d : x none ≠ 0 := by simpa using d
  have i := fun o => Rat.coe_int_num_of_den_eq_one (b o).1
  have j : ∀ o, |(x o).num| ≤ A 1 R := fun o => by exact_mod_cast (i o).symm ▸ (b o).2
  refine ⟨(x none)⁻¹ • fun i => x (some i), fun t => ?_, fun s => CastNeZeroValInjectiveTheory.oneLeAbsPolynomial (ValInvImpTheory.coeffEqSupport B (by decide)) (Rat.num_ne_zero.2 d) (j none)
    (j (some s)) (by rw [i, i]; exact mul_inv_cancel_left₀ d _)⟩
  rw [dotProduct_smul, eq_neg_of_add_eq_zero_right ((k t x).1 (a _ ⟨t, rfl⟩)), smul_eq_mul]
  field_simp
  ring

open Complex Filter Topology
variable {m : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}
def polynomialMvPolynomial_6 (G : Fin m → FlipCondition D.n ℤ) (p : ℝ × MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ (x : MatrixMvPolynomialCondition D.n ℝ) (s : Fin m → MatrixMvPolynomialCondition D.n ℝ) (t : Fin m → ℝ),
  (x ∈ D.X ∧ ‖x‖ ≤ p.1) ∧ (∀ j, 0 ≤ t j ∧ ∀ i, |s j i| ≤ p.1) ∧ D.subringInProof_7 (I • comapIdentity (∑ j, t j • matrixInProof_33 (G j) *ᵥ s j)) x p.2 ∧
    ∀ (τ : Fin m × Fin D.n × Bool → ℝ) (v : Fin m × Fin D.n × Bool → MatrixMvPolynomialCondition D.n ℝ), (∀ k, 0 ≤ τ k ∧ ∀ i, |p.1 * (v k i - s k.1 i)| ≤ 1) →
      TwoFamGenSymData D p.1 (∑ k, τ k • matrixInProof_33 (G k.1) *ᵥ v k)
def toLexInProof (R : ℕ) (G : Fin m → FlipCondition D.n ℤ) : Prop := m ≤ D.n ∧ ∃ w, TotalDegreeValuationSubringCondition D w ∧ (∃ G₀, submoduleAddSubmonoid R G₀ (N.A.ev w 2)) ∧ ∀ j, ∃ U ≤ N.A.ev w 2, submoduleAddSubmonoid R (G j) U
variable (D) in
def matrixInProof_9 (R : ℕ) (p : ℝ × MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ (m : ℕ) (G : Fin m → FlipCondition D.n ℤ), toLexInProof R G ∧ polynomialMvPolynomial_6 G p
theorem polynomialMvPolynomial_6.up {G : Fin m → FlipCondition D.n ℤ} {ρ ρ' : ℝ} (h : polynomialMvPolynomial_6 G (ρ, y)) (l : ρ ≤ ρ') : polynomialMvPolynomial_6 G (ρ', y) :=
  let ⟨x, s, t, a, b, c, d⟩ := h
  ⟨x, s, t, ⟨a.1, a.2.trans l⟩, fun j => ⟨(b j).1, fun i => ((b j).2 i).trans l⟩, c, fun τ v k x m => (d τ v (fun j => ⟨(k j).1, fun i =>
    le_trans (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg ((norm_nonneg _).trans a.2) l) (abs_nonneg _))
      ((k j).2 i)⟩) x m).imp fun _ q => ⟨q.1, q.2.trans l⟩⟩
end PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
