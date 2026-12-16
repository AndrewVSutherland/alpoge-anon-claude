import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.JacobiForms.Pull
import P.MixedShimuraVarieties.JacobiForms.MaxLeRange

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open MvPolynomial PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Finsupp (degree mapDomain)
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity)
open OptimalSubvarieties.C (finsuppAntidiagIffDegree mulIdentity_147 mapDomainIdentity evalEqMul maxLeRange)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev evalEqSuccAbove (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem valueNeZero_49 {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : evalEqSuccAbove a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem mulNeZeroMulMulMulCommMap {a a' : κ → ℂ} {b b' : ι → ℂ} : IdealIndRenameBindData a a' → IdealIndRenameBindData b b' → IdealIndRenameBindData (evalEqSuccAbove a b) (evalEqSuccAbove a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem kMembership_6 {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    evalEqSuccAbove a b i / evalEqSuccAbove a b j ∈ K := by
  rw [evalEqSuccAbove, evalEqSuccAbove, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem mapDomainIdentity_4 (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    finsuppAntidiagIffDegree (evalEqSuccAbove a b) d = finsuppAntidiagIffDegree a (mapDomain Prod.fst d) * finsuppAntidiagIffDegree b (mapDomain Prod.snd d) := by rw [mapDomainIdentity, mapDomainIdentity, ← mulIdentity_147]
theorem degreeIdentity (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem degreeEqN_2 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem closedIffMvPolynomial {θ : A → κ → ℂ} : ClosedImpl X (isHomogeneousIdentity θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ isHomogeneousIdentity θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem supportEqAlgebraMap {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : ClosedImpl X' (isHomogeneousIdentity θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : ClosedImpl X (isHomogeneousIdentity θ) W := closedIffMvPolynomial.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (closedIffMvPolynomial.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem closedInProof_4 {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : ClosedImpl X (isHomogeneousIdentity θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    ClosedImpl X (isHomogeneousIdentity θ) W := supportEqAlgebraMap c id f (closedIffMvPolynomial.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem mvPolynomialIdentity_6 {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (evalEqSuccAbove a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (evalEqSuccAbove a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (evalEqSuccAbove a b ∘ (i, ·)) = a i • b from rfl, RelAevalAllRelData.mvPolynomialIdentity_2 (h t u).1, RelAevalAllRelData.mvPolynomialIdentity_2 (h t u).2]
  ring
theorem intermediateFieldGt (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * finsuppAntidiagIffDegree (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * finsuppAntidiagIffDegree (evalEqSuccAbove (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * finsuppAntidiagIffDegree (evalEqSuccAbove (φ p) (ψ p)) d ≠ 0) :
    ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (φ' p) (ψ p)) W := closedIffMvPolynomial.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ eQImpl using k
  obtain ⟨G, hG, e⟩ := mvPolynomialIdentity_6 t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((degreeIdentity _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (evalEqSuccAbove (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * finsuppAntidiagIffDegree (evalEqSuccAbove (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [eQImpl d b q a, evalEqMul, mapDomainIdentity_4]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem evalEqSupport_2 (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * finsuppAntidiagIffDegree y d := eval_eq _ _

theorem algebraMapIdentity_4 (l : OptimalSubvarieties.submoduleFrame) (b1Impl : OptimalSubvarieties.B1Impl) {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (t : A → Pt (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ OptimalSubvarieties.detEqUniv g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (OptimalSubvarieties.co M (t p)) (ψ p)) W) : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := closedIffMvPolynomial.1 c
  refine intermediateFieldGt (fun p => OptimalSubvarieties.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [evalEqSupport_2, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => maxLeRange 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, memSupportIffCoeffSum, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => maxLeRange 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => OptimalSubvarieties.C.degreeIffExpIdentity (by rw [degreeIdentity, degreeIdentity, degreeEqN_2 hP u.1, degreeEqN_2 hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => finsuppAntidiagIffDegree (OptimalSubvarieties.co M (t q)) δ, OptimalSubvarieties.C.supportIff_2.2 n0, fun d u => ⟨degreeEqN_2 hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => OptimalSubvarieties.C.coeffEqEval _ _ _ (fun S => ?_) f memSupportIffCoeffSum, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← OptimalSubvarieties.C.addEqMul_7, hj, OptimalSubvarieties.C.sumEqProd_2, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', evalEqSupport_2, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [mapDomainIdentity_4, mapDomainIdentity_4, OptimalSubvarieties.C.distBoundEqPowBound l b1Impl m (OptimalSubvarieties.C.isSymmInProof_3 D.symm S.toAdd.2), mul_assoc, mul_assoc (SiegelModularVarieties.ex _), mul_comm (_ * _)]; rfl

theorem closedGt (x : LieCanonicalHeightsAddBoundGraphData) {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) {M : ℕ} (maxLeMaxRightMap : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ} {Θ : MatrixMvPolynomialCondition E.n ℝ → κ₂ → ℂ} {𝒯 finiteSet 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' finiteSet) (B₂ : E.Base M Θ 𝒮) (y : A → MatrixMvPolynomialCondition D.n ℝ) (y' : A → MatrixMvPolynomialCondition D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (Θ (elimBound_2 e (y p) (y' p))) (ψ p)) W) :
    ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (evalEqSuccAbove (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := closedIffMvPolynomial.1 c
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
  obtain ⟨k', hValuePos_43, hMatrixNonnegIdentity⟩ := B'.full
  obtain ⟨l, -, submoduleZMod⟩ := B₂.full
  refine intermediateFieldGt (fun p => Θ (elimBound_2 e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨valueNeZero_49 u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨degreeEqN_2 (hP.pow _) w, ?_⟩, fun q w => by rw [← evalEqSupport_2, map_pow, z q w, zero_pow (mul_pos mvPolynomialInProof hValuePos_43).ne'],
    by rw [← evalEqSupport_2, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.subringInProof_4 M (l * (j * (k * k'))) fun u => finsuppAntidiagIffDegree (Θ u) (mapDomain Prod.fst d) := (submoduleZMod _ _).2 ⟨_, isHomogeneous_monomial 1
    ((degreeIdentity _ d).trans (degreeEqN_2 (hP.pow _) w)), fun _ _ => by rw [evalEqMul, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := RelAevalAllRelData.mvPolynomialEqEval_4 D.X D'.X θ θ' (fun p q => finsuppAntidiagIffDegree (Θ (elimBound_2 e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (primeInProof _ _).1 (subringGtElimBound_2 h x.ch x.lv maxLeMaxRightMap f1 x.cone hq)) fun p hp => (hMatrixNonnegIdentity _ _).1 (subringGtElimBound h x.ch x.lv maxLeMaxRightMap f2 x.cone hp)
  obtain ⟨G, hG, hDLeG⟩ := mvPolynomialIdentity_6 Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (hDLeG _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end MixedShimura.T
