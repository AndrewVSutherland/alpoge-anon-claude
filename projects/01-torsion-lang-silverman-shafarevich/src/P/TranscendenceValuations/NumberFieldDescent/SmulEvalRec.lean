import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.IsHomogeneousXAevalBind
import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv
set_option autoImplicit false

namespace SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
end SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
namespace SmallPointsDescentNumberField.M.MapsIsHomogeneousXPowTheory
open SmallPointsDescent SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
variable [matrixInProof_40]
attribute [local irreducible] EffectiveElimination.iteratedTower
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm EffectiveElimination.C.SumAlgEquivSumAssocTheory
open EffectiveElimination.C (vEqZero)
open Fintype (card)
noncomputable section
def subringInProof_5 (k j : ℕ) (U : ℝ) (a : NumberFieldFinrankCarrier) : Prop := ProjectiveDynamics.varLocalHeight ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def filterInProof_4 (N d : ℕ) : (matrixInProof_7 N d → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] subringInProof_4 N AlgebraicClosureCarrier :=
  ⟨⟨vEqZero, fun a b => by simp [vEqZero, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [vEqZero, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : NumberFieldFinrankCarrier} {ι : Type} [Fintype ι]
theorem smImpl {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (containsSpecialLinear i k)
theorem submoduleMatrix_9 : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (smImpl (by norm_num))
theorem logHeightLeFinrank_2 (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (matrixInProof_7 N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (cMFieldProperties 3 20 (Le.pow (Le.add (.subInProof_2 h') .ackBound) (Le.add (.subInProof_2 h) .ackBound)))
theorem aevalIdentity_2 (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (cMFieldProperties 1 (i + 1) (Le.mul (.subInProof_2 (cMFieldProperties 1 0 (Le.add (.subInProof_2 (cardLeMinpoly 0)) .ackBound))) (.subInProof_2 h')))
theorem spanBound_5 (fr : MatrixIsHomogeneousCondition) (w : Fin (N + 1) → NumberFieldFinrankCarrier) (u : matrixInProof_7 N d → NumberFieldFinrankCarrier) :
    eval (fun i => (w i : AlgebraicClosureCarrier)) (vEqZero fun μ => (u μ : AlgebraicClosureCarrier)) = (eval w (vEqZero u) : NumberFieldFinrankCarrier) :=
  (congrArg (eval _) (((fr NumberFieldFinrankCarrier N d).1 u).2 AlgebraicClosureCarrier (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).symm).trans (map_eval (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem ackMembership : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ submoduleMatrix_9) u1
theorem up {j' : ℕ} (h : subringInProof_5 k j U a) (l : j ≤ j') : subringInProof_5 k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ submoduleMatrix_9 l) (zero_le_one.trans u1))
theorem mulEqDiagonal {c : ℕ} (l : c ≤ T 37 k) (h : ProjectiveDynamics.varLocalHeight ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : subringInProof_5 k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (ackMembership u1)))
theorem lo (h : ProjectiveDynamics.varLocalHeight ![1, a] ≤ U) : subringInProof_5 k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ submoduleMatrix_9))
variable (ev : MvPolynomialCardCondition_5)
include ev
theorem subringInProof_89 (p : Prop) [Decidable p] : subringInProof_5 k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem aevalEqOptionEquivLeft {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → NumberFieldFinrankCarrier} (l : card ι ≤ T 26 k) (b : Bounded g R) (l' : g ≤ T 26 k)
    (h : ∀ i, subringInProof_5 k j U (c i)) : subringInProof_5 k (j + 1) U (aeval c R) := mulEqDiagonal u1 (boxInProof (addBound_16 le_rfl)) (ev.1 ι _ R c _ l (boundedDegree_14 l' b) (ackMembership u1) h)
theorem iffSubmoduleSpan_2 {c d : NumberFieldFinrankCarrier} (p : subringInProof_5 k j U a) (q : subringInProof_5 k j U b) (r : subringInProof_5 k j U c) (s : subringInProof_5 k j U d) : subringInProof_5 k (j + 1) U (a * b - c * d) := by
  simpa using aevalEqOptionEquivLeft u1 ev (c := ![a, b, c, d]) (smImpl (by simp)) (boundedDegree_23 (boundedDegree_19 (boundedDegreeMvPolynomial_9 0) (boundedDegreeMvPolynomial_9 1)) (boundedDegree_19 (boundedDegreeMvPolynomial_9 2) (boundedDegreeMvPolynomial_9 3))) (smImpl (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem inlIdentity_2 {a b : ι → NumberFieldFinrankCarrier} (l : card ι ≤ T 24 k) (p : ∀ i, subringInProof_5 k j U (a i)) (q : ∀ i, subringInProof_5 k j U (b i)) : subringInProof_5 k (j + 1) U (∑ i, a i * b i) := by
  simpa using aevalEqOptionEquivLeft u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (cMFieldProperties 1 24 (Le.add (.subInProof_2 l) (.subInProof_2 l))))
    (boundedDegreeCard_2 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeMvPolynomial_9 _)).1
    (cMFieldProperties 1 24 (Le.add .ackBound (.subInProof_2 l))) (Sum.rec p q)
theorem optionEquivLeftEqZero {w : ι → NumberFieldFinrankCarrier} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, subringInProof_5 k j U (w i)) :
    subringInProof_5 k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using aevalEqOptionEquivLeft u1 ev (boxInProof l) (boundedDegreeCard_2 fun i => boundedDegree_14 ((mul_one _).trans_le (m i)) (boundedDegree_20 (boundedDegreeMvPolynomial_9 i) (μ i))).2
    (cMFieldProperties 1 24 (Le.mul (.subInProof_2 l) (.subInProof_2 l'))) p
theorem subringEval {w : Fin (N + 1) → NumberFieldFinrankCarrier} {u : matrixInProof_7 N d → NumberFieldFinrankCarrier} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, subringInProof_5 k j U (u i)) (q : ∀ i, subringInProof_5 k j U (w i)) :
    subringInProof_5 k (j + 2) U (eval w (vEqZero u)) := by
  simp only [vEqZero, map_sum, smul_eval]
  refine inlIdentity_2 u1 ev (boxInProof (logHeightLeFinrank_2 h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold ProjectiveDynamics.aevalEqZero
  split_ifs
  · simpa using optionEquivLeftEqZero u1 ev ((Fintype.card_fin _).trans_le (cMFieldProperties 1 20 (Le.add (.subInProof_2 h) .ackBound))) (boxInProof h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using subringInProof_89 u1 ev False
variable (li : CardCondition_2) {D : IsSymmSubCondition M κ δ} {Y : Set (SubmoduleSubringCarrier M)} (totalDegreeIffEval : D.MvPolynomialIsHomogeneousCondition_2 G Y) (submoduleZModDerivationGtGt : ∀ x ∈ Y, D.I ≤ colLeSpan AlgebraicClosureCarrier x)
include li totalDegreeIffEval submoduleZModDerivationGtGt
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] subringInProof_4 M AlgebraicClosureCarrier) (hDLeG : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (hvImpl : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → NumberFieldFinrankCarrier), (∀ i, subringInProof_5 k 0 U (u i)) → ∃ v : NumberFieldFinrankCarrier, subringInProof_5 k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → AlgebraicClosureCarrier} (h : ∀ r, Φ r u ∈ D.I)
include l hDLeG hh hvImpl h
theorem linearIndependentEqInl {V : Type} [AddCommGroup V] [Module AlgebraicClosureCarrier V] (φ : (ι → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] V) (z : φ u ≠ 0) : ∃ u' : ι → NumberFieldFinrankCarrier,
    (∀ i, subringInProof_5 k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 hvImpl using hvImpl
  choose v v1 v2 using fun (a : Y × γ) i => hvImpl a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => subringInProof_89 u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : NumberFieldFinrankCarrier → AlgebraicClosureCarrier), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, p3Impl, primrecGtPair⟩ := li _ ι V v φ u _ (ackMembership u1) v1 (fun a => by rw [← e, mvPolynomialMatrix.subringInProof_3.ev (submoduleZModDerivationGtGt _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => mulEqDiagonal u1 (addBound_16 l) (p1 i), fun r => by_contra fun n => ?_, p3Impl, primrecGtPair⟩
  obtain ⟨x, m, q⟩ := totalDegreeIffEval _ ⟨n, _, hDLeG, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) (p2 (⟨x, m⟩, r)))))
theorem valueEqZero_656 {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → NumberFieldFinrankCarrier,
    (∀ i, subringInProof_5 k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, p3Impl, primrecGtPair⟩ := linearIndependentEqInl u1 ev li totalDegreeIffEval submoduleZModDerivationGtGt l Φ hDLeG hh hvImpl h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => mulEqDiagonal u1 (c := 2) (smImpl (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => p3Impl (congrArg Subtype.val z), fun i o => by simp [primrecGtPair i o]⟩
  rw [show (fun i => ((u' i / u' μ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) = (u' μ : AlgebraicClosureCarrier)⁻¹ • fun i => (u' i : AlgebraicClosureCarrier) from _root_.funext fun i =>
    (map_div₀ (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem mvPolynomialIffAeval (fr : MatrixIsHomogeneousCondition) (l : M ≤ k) (l1 : N ≤ T 20 k) (l2Impl : d ≤ T 20 k) (π : subringInProof_4 N AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] subringInProof_4 M AlgebraicClosureCarrier)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier} {z : ℕ} (hZImpl : ∀ i, (Z i).IsHomogeneous z)
    (hDLeG : d + z ≤ G) (hvImpl : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → NumberFieldFinrankCarrier) (q : Fin (M + 1) → NumberFieldFinrankCarrier) (c : AlgebraicClosureCarrier), c ≠ 0 ∧ (∀ i, subringInProof_5 k 2 U (w i)) ∧
      idealMvPolynomial_2 U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : AlgebraicClosureCarrier)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → matrixInProof_7 N d → AlgebraicClosureCarrier} (h : ∀ g, π (vEqZero (a (r g))) * Z (s g) - π (vEqZero (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (vEqZero (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × matrixInProof_7 N d → NumberFieldFinrankCarrier, (∀ i, subringInProof_5 k 6 U (a' i)) ∧ (∀ g, π (vEqZero fun μ => a' (r g, μ)) * Z (s g) -
      π (vEqZero fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (vEqZero fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × matrixInProof_7 N d → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] subringInProof_4 M AlgebraicClosureCarrier := π.toLinearMap ∘ₗ filterInProof_4 N d ∘ₗ LinearMap.funLeft AlgebraicClosureCarrier AlgebraicClosureCarrier (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr AlgebraicClosureCarrier N d).1 _).1
  refine (linearIndependentEqInl u1 ev li totalDegreeIffEval submoduleZModDerivationGtGt (j := 5) (boxInProof (aevalIdentity_2 l (logHeightLeFinrank_2 l1 l2Impl))) (fun g => LinearMap.mulRight AlgebraicClosureCarrier (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight AlgebraicClosureCarrier (Z (r g)) ∘ₗ L (s g)) hDLeG (fun g u => ((hL _ u).mul (hZImpl _)).sub ((hL _ u).mul (hZImpl _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ AlgebraicClosureCarrier D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := hvImpl x m
  have t := fun (u : Fin (M + 1) × matrixInProof_7 N d → NumberFieldFinrankCarrier) (p : ∀ i, subringInProof_5 k 0 U (u i)) i => subringEval u1 ev l1 l2Impl (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, iffSubmoduleSpan_2 u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (vEqZero fun μ => (u (r g, μ) : AlgebraicClosureCarrier)) * _ - π (vEqZero fun μ => (u (s g, μ) : AlgebraicClosureCarrier)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, spanBound_5 fr, spanBound_5 fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem subringMembership_50 (fr : MatrixIsHomogeneousCondition) (l : M ≤ k) (l1 : δ ≤ T 20 k) (l2Impl : d ≤ T 20 k) (hDLeG : d + δ ≤ G)
    (hvImpl : ∀ x ∈ Y, ∃ p : Fin (M + 1) → NumberFieldFinrankCarrier, idealMvPolynomial_2 U p ∧ x = fun i => (p i : AlgebraicClosureCarrier)) {f : Fin (M + 1) × matrixInProof_7 M δ → NumberFieldFinrankCarrier} (c1 : ∀ i, subringInProof_5 k 6 U (f i))
    {c : AlgebraicClosureCarrier} (c0 : c ≠ 0) (hc : ∀ i, (vEqZero fun μ => (f (i, μ) : AlgebraicClosureCarrier)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × matrixInProof_7 M d → NumberFieldFinrankCarrier, (∀ q, subringInProof_5 k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (vEqZero fun μ => (g' (l, μ) : AlgebraicClosureCarrier)) * vEqZero (fun μ => (f (l, μ) : AlgebraicClosureCarrier)) ∈ D.I := by
  have hf := fun N d u => ((fr AlgebraicClosureCarrier N d).1 u).1
  choose γ hγ using fun l => (fr AlgebraicClosureCarrier M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × matrixInProof_7 M d) → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] subringInProof_4 M AlgebraicClosureCarrier, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (vEqZero fun μ => u (some (l, μ))) * vEqZero (fun μ => (f (l, μ) : AlgebraicClosureCarrier)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight AlgebraicClosureCarrier _ ∘ₗ filterInProof_4 M d ∘ₗ LinearMap.funLeft AlgebraicClosureCarrier AlgebraicClosureCarrier fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (valueEqZero_656 u1 ev li totalDegreeIffEval submoduleZModDerivationGtGt (j := 10) (Fintype.card_option.trans_le (cMFieldProperties 1 24 (Le.add (.subInProof_2 (aevalIdentity_2 l (logHeightLeFinrank_2 (cardLeMinpoly 20) l2Impl)))
    .ackBound))) (fun _ : Unit => Φ) hDLeG (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := hvImpl x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, iffSubmoduleSpan_2 u1 ev (up u1 (q none) (Nat.zero_le _)) (optionEquivLeftEqZero u1 ev (w := fun _ : Unit => p i) (smImpl (by simp))
      (cMFieldProperties 1 20 (Le.add (.subInProof_2 l2Impl) (.subInProof_2 l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (inlIdentity_2 u1 ev ((Fintype.card_fin _).trans_le
        (cMFieldProperties 1 0 (Le.add (.subInProof_2 (cardLeMinpoly 0)) .ackBound))) (fun l => subringEval u1 ev (cardLeMinpoly 20) l2Impl (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => subringEval u1 ev (cardLeMinpoly 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (subringInProof_89 u1 ev True), ?_⟩⟩
    simp [e, spanBound_5 fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem associatedInProof (fr : MatrixIsHomogeneousCondition) {κ d : ℕ} {u u' : matrixInProof_7 (κ + 1) d → AlgebraicClosureCarrier} {μ : matrixInProof_7 (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : detIsHomogeneous (vEqZero u) ∣ detIsHomogeneous (vEqZero u')) : Associated (detIsHomogeneous (vEqZero u)) (detIsHomogeneous (vEqZero u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr AlgebraicClosureCarrier κ d).2.2.2
  have z : detIsHomogeneous (vEqZero u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (detIsHomogeneous (vEqZero u')).totalDegree ≤ (detIsHomogeneous (vEqZero u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem existsMvPolynomialIdeal (par : SubringContainsSpecialLinear_3) (submoduleFgSpanIffFgSpanFinset : TranscendentalSubmoduleCondition) (pt : SubmoduleCondition_6) (li : CardCondition_2) (ev : MvPolynomialCardCondition_5) (fr : MatrixIsHomogeneousCondition) : SubmoduleFilterCondition := fun M κ δ D k G ok coverInProof_2 U u1 low => by
  obtain ⟨d, derivationMvPolynomial, e, n, u, a, μ, nd, p, μ1, μ2, hAbsLeIdentity_4⟩ := par M κ δ D k G ok
  obtain ⟨t, idealInProof_2, C₀, ce⟩ := submoduleFgSpanIffFgSpanFinset M κ δ D k G ok
  have totalDegreeIffEval := pt M κ δ D k G ok ((xBound_2 40 k).trans coverInProof_2) U low
  have le := ok.le
  have intermediateFieldMatrix : M ≤ k := by omega
  have hCardLeOfEmbeddingIdentity : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have analyticAtInProof : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (cMFieldProperties 1 0 (Le.add (.subInProof_2 (cardLeMinpoly 0)) .ackBound))
  have l1 : κ + 1 ≤ T 20 k := cMFieldProperties 1 0 (Le.add (.subInProof_2 (cardLeMinpoly 0)) .ackBound)
  have valueEqZero_22 : M ≤ T 20 k := cardLeMinpoly 20
  have hSmulEval : δ ≤ T 20 k := cardLeMinpoly 20
  have lt : t ≤ T 20 k := boxInProof idealInProof_2
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (cMFieldProperties 1 20 (Le.add (.subInProof_2 h) (.subInProof_2 h'))).trans coverInProof_2
  have hf := fun N d u => ((fr AlgebraicClosureCarrier N d).1 u).1
  have nn : ∀ i, subringInProof_5 k 1 U (n i) := fun i => mulEqDiagonal u1 (boxInProof ((nd i).trans derivationMvPolynomial))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (ackMembership u1)))
  have hw : ∀ p : Fin (M + 1) → NumberFieldFinrankCarrier, idealMvPolynomial_2 U p → ∃ w : Fin (κ + 1 + 1) → NumberFieldFinrankCarrier, (∀ i, subringInProof_5 k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : AlgebraicClosureCarrier)) (inlGtInr e (fun i => (n i : AlgebraicClosureCarrier)) P) = eval (fun i => (w i : AlgebraicClosureCarrier)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), inlIdentity_2 u1 ev (boxInProof analyticAtInProof) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (evalIdentity_106 _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, a4Impl⟩ := valueEqZero_656 u1 ev li totalDegreeIffEval (fun _ => And.left) (j := 4) (boxInProof (logHeightLeFinrank_2 l1 derivationMvPolynomial))
    (fun _ : Unit => (inlGtInr e fun i => (n i : AlgebraicClosureCarrier)).toLinearMap ∘ₗ filterInProof_4 _ d) (d := d) (g derivationMvPolynomial (Nat.zero_le _)) (fun _ u => isHomogeneousInProof_21 _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, w1Impl, w2Impl⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, subringEval u1 ev l1 derivationMvPolynomial
      (fun i => up u1 (q i) zero_le_two) w1Impl, by rw [one_mul, r]; exact (w2Impl _).trans (spanBound_5 fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) hAbsLeIdentity_4
  have as := associatedInProof fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [a4Impl i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', b1Impl, b2Impl, b3Impl⟩ := mvPolynomialIffAeval u1 ev li totalDegreeIffEval (fun _ => And.left) fr intermediateFieldMatrix l1 derivationMvPolynomial _ (fun _ => isHomogeneousInProof_21 _ _) (isHomogeneous_X AlgebraicClosureCarrier)
    (g derivationMvPolynomial (smImpl (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, w1Impl, w2Impl⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, w1Impl, h, r ▸ w2Impl, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr AlgebraicClosureCarrier M δ).2.1 _ (D.isHomogeneousInProof i)
  have subfieldInProof_4 : D.F (e 0) ∉ D.I := fun m => iNotMem_2 e p.ind (mvPolynomialMatrix.mvPolynomialEqAdjoin D.prime D.hom D.isHomogeneousInProof (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, c3Impl⟩ := mvPolynomialIffAeval u1 ev li totalDegreeIffEval (fun _ => And.left) fr intermediateFieldMatrix valueEqZero_22 hSmulEval (AlgHom.id _ _) (fun _ => id) D.isHomogeneousInProof (g hSmulEval hSmulEval)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := mvPolynomialMatrix.aevalNeIdeal D.prime D.hom D.isHomogeneousInProof (F' := fun i => vEqZero fun μ => (f' (i, μ) : AlgebraicClosureCarrier)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) subfieldInProof_4
  have c0 : c ≠ 0 := fun z => c3Impl (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => subringMembership_50 u1 ev li totalDegreeIffEval (fun _ => And.left) fr intermediateFieldMatrix hSmulEval lt (g lt hSmulEval)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : NumberFieldFinrankCarrier)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, subringInProof_5 k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (b1Impl i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ matrixInProof_7 (κ + 1) d ⊕ Fin (M + 1) × matrixInProof_7 (κ + 1) d ⊕ Fin (M + 1) × matrixInProof_7 M δ ⊕
      Fin (M + 1) × Fin (M + 1) × matrixInProof_7 M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := boxInProof (logHeightLeFinrank_2 l1 derivationMvPolynomial)
    have : _ ≤ T 25 k := boxInProof (aevalIdentity_2 intermediateFieldMatrix (logHeightLeFinrank_2 l1 derivationMvPolynomial))
    have : _ ≤ T 25 k := boxInProof (aevalIdentity_2 intermediateFieldMatrix (logHeightLeFinrank_2 valueEqZero_22 hSmulEval))
    have : _ ≤ T 25 k := aevalIdentity_2 intermediateFieldMatrix (aevalIdentity_2 intermediateFieldMatrix (logHeightLeFinrank_2 valueEqZero_22 lt))
    have : T 20 k ≤ T 25 k := boxInProof le_rfl
    have : 9 * T 25 k ≤ T 30 k := cMFieldProperties 1 25 (Le.mul .ackBound (.subInProof_2 le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (cMFieldProperties 2 37 (Le.pow (.subInProof_2 le_rfl) .ackBound) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold submoduleInProof_7.A
    simp only [submoduleInProof_7.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.vanishingIdealEqIdeal, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, b2Impl, b3Impl⟩
  · simp only [submoduleInProof_7.F, submoduleInProof_7.subalgebraMatrix, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end SmallPointsDescentNumberField.M.MapsIsHomogeneousXPowTheory
