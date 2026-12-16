import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv
import P.PureShimuraVarieties.GeneralPosition.MvPolynomialEqEval

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Matrix PureShimura.L MvPolynomial
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) (ch : N.EqvSymCondition) {f : MatrixMvPolynomialCondition E.n ℝ → ℂ}
  {x : MatrixMvPolynomialCondition D.n ℝ} {x' : MatrixMvPolynomialCondition D'.n ℝ}

theorem elimBoundEqMul {κ κ' : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    intermediateFieldIdentity e θ θ' (elimBound_2 e x x') p = θ x p.1 * θ' x' p.2 := by rw [intermediateFieldIdentity, elimBoundEqX, elimBoundIdentity]
theorem secMemSubalgebra {κ : Type} {s : MatrixMvPolynomialCondition E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.castGtDet) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.castGtDet := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (AutomorphicForms.P.subalgebraInProof_6 E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (AutomorphicForms.P.subalgebraInProof_6 E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (AutomorphicForms.P.subalgebraInProof_6 E).mul_mem a (m i)
theorem pull {F : Dt} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : MatrixMvPolynomialCondition F.n ℝ → ℂ} (m : g ∈ F.castGtDet) :
    (fun z : MatrixMvPolynomialCondition E.n ℝ => g fun i => z (j i)) ∈ E.castGtDet := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem matrixEqFinitePlace {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (elimBound_2 e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((elimBoundIff h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (elimBoundLeNorm x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem inlMembership {g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : g ∈ D.castGtDet) : (fun z : MatrixMvPolynomialCondition E.n ℝ => g fun i => z (e (.inl i))) ∈ E.castGtDet :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := uEqElimBound e z
    have := (elimBoundIff h u v).1 b
    rw [elimBoundIdentity_12 h ch this.1 this.2, elimBoundEqX, elimBoundEqX]
    exact ⟨this.1, rfl⟩) m
theorem inrMembership {g : MatrixMvPolynomialCondition D'.n ℝ → ℂ} (m : g ∈ D'.castGtDet) : (fun z : MatrixMvPolynomialCondition E.n ℝ => g fun i => z (e (.inr i))) ∈ E.castGtDet :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := uEqElimBound e z
    have := (elimBoundIff h u v).1 b
    rw [elimBoundIdentity_12 h ch this.1 this.2, elimBoundIdentity, elimBoundIdentity]
    exact ⟨this.2, rfl⟩) m
theorem elimBoundMembership_3 (m : f ∈ E.castGtDet) (b' : x' ∈ D'.X) : (fun x => f (elimBound_2 e x x')) ∈ D.castGtDet := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => elimBound_2 e ξ (D'.co D'.y₀ x'), d.comp (differentiableGtElimBound.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((elimBoundIff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (elimBoundIdentity_12 h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (matrixEqFinitePlace h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨elimBound_2 e x x', (elimBoundIff h x x').2 ⟨b, b'⟩, elimBoundIdentity_12 h ch b b'⟩
theorem elimBoundMembership_2 (m : f ∈ E.castGtDet) (b : x ∈ D.X) : (fun x' => f (elimBound_2 e x x')) ∈ D'.castGtDet := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => elimBound_2 e (D.co D.y₀ x) ξ, d.comp (differentiableGtElimBound.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((elimBoundIff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (elimBoundIdentity_12 h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (matrixEqFinitePlace h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨elimBound_2 e x x', (elimBoundIff h x x').2 ⟨b, b'⟩, elimBoundIdentity_12 h ch b b'⟩
variable (lv : F.CanonicalHeightsImpl) {M k : ℕ} (h3 : 3 ∣ M) (m : E.subringInProof_4 M k f)
include lv h3 m
theorem elimBoundEqCastGt {γ δ} (g : γ ∈ D.subMembership M) (g' : δ ∈ D'.subMembership M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (elimBound_2 e (arithmeticAction γ x) (arithmeticAction δ x')) = (D.castGt (idealIdentity ℂ γ) x * D'.castGt (idealIdentity ℂ δ) x') ^ k * f (elimBound_2 e x x') := by
  rw [← arithmeticActionEqElimBound, ← castGtIdentity_3 h ch b b', ← castInProof_6]
  exact m.2 _ ((subMembershipIff_2 h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((elimBoundIff h x x').2 ⟨b, b'⟩)
theorem subringGtElimBound_2 (cn : AutomorphicForms.BasisAevalIdentityCondition) (b' : x' ∈ D'.X) : D.subringInProof_4 M k fun x => f (elimBound_2 e x x') :=
  ⟨elimBoundMembership_3 h ch m.1 b', fun γ g x b => by
    have := elimBoundEqCastGt h ch lv h3 m g (one_mem _) b b'
    rwa [TorCondition.arithmeticActionEqEval, idealIdentityEqOne, AutomorphicForms.P.castGtEqOne cn b', mul_one] at this⟩
theorem subringGtElimBound (cn : AutomorphicForms.BasisAevalIdentityCondition) (b : x ∈ D.X) : D'.subringInProof_4 M k fun x' => f (elimBound_2 e x x') :=
  ⟨elimBoundMembership_2 h ch m.1 b, fun γ g x' b' => by
    have := elimBoundEqCastGt h ch lv h3 m (one_mem _) g b b'
    rwa [TorCondition.arithmeticActionEqEval, idealIdentityEqOne, AutomorphicForms.P.castGtEqOne cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem baseEvalGt (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) : BaseClosedCondition := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' finiteSet m0 maxLeMaxRightMap B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 maxLeMaxRightMap
    obtain ⟨T, hT, rfl⟩ := (evalGt E M _ Θ 𝒮 m0 maxLeMaxRightMap A W).2 cl
    obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
    obtain ⟨k', hValuePos_43, hMatrixNonnegIdentity⟩ := B'.full
    obtain ⟨l, -, submoduleZMod⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ isHomogeneousIdentity (intermediateFieldIdentity e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (elimBound_2 e x x') = 0 → G (elimBound_2 e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (elimBound_2 e x x') = 0 → F (elimBound_2 e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have isHomogeneousIdentity : E.subringInProof_4 M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (submoduleZMod _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := isHomogeneousIdentity
      have f2 := isHomogeneousIdentity
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := RelAevalAllRelData.mvPolynomialEqEval_4 D.X D'.X θ θ' (fun p q => eval (Θ (elimBound_2 e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (primeInProof _ _).1 (subringGtElimBound_2 h ch lv maxLeMaxRightMap f1 cn hq))
        fun p hp => (hMatrixNonnegIdentity _ _).1 (subringGtElimBound h ch lv maxLeMaxRightMap f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (intermediateFieldIdentity e θ θ' (elimBound_2 e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (elimBound_2 e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (elimBound_2 e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (intermediateFieldIdentity e θ θ' (elimBound_2 e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (elimBoundEqMul θ θ' _).trans (mul_comm _ _), show (intermediateFieldIdentity e θ θ' (elimBound_2 e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => elimBoundEqMul θ θ' _, RelAevalAllRelData.mvPolynomialIdentity_2 (ho i).1, RelAevalAllRelData.mvPolynomialIdentity_2 (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos mvPolynomialInProof hValuePos_43).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG hDLeG using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := uEqElimBound e z
    obtain ⟨c, c'⟩ := (elimBoundIff h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (hDLeG F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (hDLeG F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (TorCondition.xInclusion _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine secMemSubalgebra (s := intermediateFieldIdentity e θ θ') (fun p => ?_) P
      have u := inlMembership h ch (B.differentiableAtGtTop p.1)
      have v := inrMembership h ch (B'.differentiableAtGtTop p.2)
      exact AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (subMembershipIff_2 h lv maxLeMaxRightMap γ).1 g
      obtain ⟨x, x', rfl⟩ := uEqElimBound e z
      obtain ⟨c, c'⟩ := (elimBoundIff h x x').1 b
      have d := TorCondition.aevalMemO (((lv D M).1 α).1 a).1 c
      have d' := TorCondition.aevalMemO (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [arithmeticActionEqElimBound]
      refine ⟨(elimBoundIff h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : intermediateFieldIdentity e θ θ' (elimBound_2 e (arithmeticAction α x) (arithmeticAction β x')) = (s * s') • intermediateFieldIdentity e θ θ' (elimBound_2 e x x') := funext fun p => by
        rw [Pi.smul_apply, elimBoundEqMul, elimBoundEqMul, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, RelAevalAllRelData.mvPolynomialIdentity_2 hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
