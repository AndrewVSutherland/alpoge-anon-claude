import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.Range

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.P
open MvPolynomial Finset AckLeAckLtAckRightTheory Complex
attribute [local irreducible] finrankEqSubmodule

section
variable {K α β γ ι : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] {R R' : ℕ} {f : α → β} {T : intermediateFieldInProof K} {t : Finset ι}
theorem mono (h : addSubmonoidInProof K R f) (l : R ≤ R') : addSubmonoidInProof K R' f := fun j => (h j).imp fun _ k => ⟨matrixInProof_46 k.1 l, k.2⟩
theorem eqvInProof_4 {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (matrixInProof_46 p l) (matrixInProof_46 q l)
theorem singleSubalgebra {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem eqvAddSubmonoid {S : T.W → α → Prop} (h : EqvAddSubmonoidCondition T R S) (l : R ≤ R') : EqvAddSubmonoidCondition T R' S := fun _ _ _ _ e => h _ _ _ _ (eqvInProof_4 e l)
theorem co (h : addSubmonoidInProof K R f) (j) : addSubmonoidInProof K R fun a => LstSubgroupCondition.e (K := K) (f a) j := fun _ => h j
theorem ofFnEqCoeff (h : ∀ j, addSubmonoidInProof K R fun a => LstSubgroupCondition.e (K := K) (f a) j) : addSubmonoidInProof K R f := fun j => h j ()
theorem addSubmonoidGtA (l : 1 ≤ R) : addSubmonoidInProof K R fun a : α => a := fun j => ⟨X j, matrixMvPolynomial_2 l j, fun _ => (eval_X _).symm⟩
theorem coeffEqSupport {b : β} (h : MvPolynomialMatrixCondition K R b) : addSubmonoidInProof K R fun _ : α => b := fun j => ⟨C _, matrixMvPolynomial_4 (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : addSubmonoidInProof K R f) (k : addSubmonoidInProof K R g) : EqvAddSubmonoidCondition T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem mprInProof {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, addSubmonoidInProof K R (f i)) : addSubmonoidInProof K (finrankEqSubmodule^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, matrixMonomial c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : contDiffAtEqFderiv K α ≤ R)
include n
theorem inlMemInr {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, addSubmonoidInProof K R (f i)) : addSubmonoidInProof K (finrankEqSubmodule^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, submoduleMemCard n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : contDiffAtEqFderiv K β ≤ R) (l : 2 ≤ R) (h : addSubmonoidInProof K R f)
include n' l h
theorem accCard : ∃ φ : MvPolynomial (LstSubgroupCondition.ι K β) K → MvPolynomial (LstSubgroupCondition.ι K α) K, ∀ P, (matrixInProof_9 R P → matrixInProof_9 (finrankEqSubmodule^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨matrixBind n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : addSubmonoidInProof K R g) : addSubmonoidInProof K (finrankEqSubmodule^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := accCard n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem powGt_16 {S : T.W → β → Prop} (k : EqvAddSubmonoidCondition T R S) : EqvAddSubmonoidCondition T (finrankEqSubmodule^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := accCard n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem starIdentity {R : ℕ} (b : ContainsSpecialLinearImpl R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem mNePolynomial (K : Type) [Field K] : MvPolynomialTotalDegreeCondition_3 K := fun α β _ _ _ b n n' => ⟨addSubmonoidGtA (starIdentity b), fun j => addSubmonoidGtA (K := K) (α := α × β) (starIdentity b) (Sum.inl j),
  fun j => addSubmonoidGtA (K := K) (α := α × β) (starIdentity b) (Sum.inr j),
  fun _ => coeffEqSupport, fun _ _ _ _ h k => mono (comp n n' (starIdentity b) h k) (powBoundUnfold b), fun _ _ _ c h => ⟨mono (mprInProof c h) (powBoundUnfold b),
    mono (inlMemInr n c h) (powBoundUnfold b)⟩, fun _ _ _ h k => eqvAddSubmonoid (powGt_16 n n' (starIdentity b) h k) (powBoundUnfold b)⟩

theorem algebraMapIff_2 {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem memLiftsLiftsIffCoeffLifts {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R (φ z)) : IsAlgebraicSubringCondition R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem polynomialMonomial {K : Type} [CommRing K] {R : ℕ} {z : K} (b : ContainsSpecialLinearImpl R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : IsAlgebraicSubringCondition R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := starIdentity b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [LstSubgroupCondition ℝ α] {R : ℕ} (b : ContainsSpecialLinearImpl R)
include b
theorem starRingEndSubringCard {z : ℂ} (h : IsAlgebraicSubringCondition R z) : MvPolynomialMatrixCondition ℝ (finrankEqSubmodule^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → IsAlgebraicSubringCondition (finrankEqSubmodule^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := subringCard_2 h (polynomialMonomial b 16 le_rfl u) (starIdentity b)
    subringCard_3 this (algebraMapIff_2 _ this) ((starIdentity b).trans (xLePow_2 4 R))
  refine memLiftsLiftsIffCoeffLifts ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem effectiveShafarevichArithmetic {P : MvPolynomial (LstSubgroupCondition.ι ℝ α) ℂ} (h : matrixInProof_9 R P) : addSubmonoidInProof ℝ (finrankEqSubmodule^[8] R) fun a : α => eval (fun i => (LstSubgroupCondition.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (LstSubgroupCondition.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (xLePow_2 _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [starRingEndSubringCard b (h.2 m) j, subringCard ((starIdentity b).trans (xLePow_2 _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : contDiffAtEqFderiv ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : addSubmonoidInProof ℝ R f) : ∃ P, matrixInProof_9 (finrankEqSubmodule^[12] R) P ∧ ∀ a, f a = eval (fun i => (LstSubgroupCondition.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, matrixInProof_9 R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ algebraMapIff_2 _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), matrixMonomial (R := finrankEqSubmodule^[8] R) ((starIdentity b (k := 2)).trans (xLePow_2 8 R)) fun j _ => matrixInProof_99 n (k j)
    (matrixMvPolynomial_4 (polynomialMonomial b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (starIdentity b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (LstSubgroupCondition.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (LstSubgroupCondition.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem addSubmonoidGtProd_2 {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, addSubmonoidInProof ℝ R (f i)) :
    addSubmonoidInProof ℝ (finrankEqSubmodule^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    effectiveShafarevichArithmetic (b.trans ((xLePow_2 12 R).trans (xLePow_2 8 _))) (submoduleMemCard (n.trans (xLePow_2 12 R)) (c.trans (xLePow_2 12 R)) p)
end
class InrInlCondition (α : Type) [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, LstSubgroupCondition.e (K := ℝ) (LstSubgroupCondition.e (K := ℂ) x j) b = LstSubgroupCondition.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, LstSubgroupCondition.e (K := ℝ) (LstSubgroupCondition.e (K := ℂ) x j) b = LstSubgroupCondition.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℝ α] [u : InrInlCondition α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : InrInlCondition ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : InrInlCondition Unit := ⟨(·.elim), (·.elim)⟩
instance [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℝ β] [v : InrInlCondition β] : InrInlCondition (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : InrInlCondition (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : InrInlCondition (Matrix σ τ α) := inferInstanceAs (InrInlCondition (σ → τ → α))
variable (b : ContainsSpecialLinearImpl R) (n' : contDiffAtEqFderiv ℂ α ≤ R) (n : contDiffAtEqFderiv ℝ α ≤ R)
include b n n'
theorem addSubmonoidGt_3 {P : MvPolynomial (LstSubgroupCondition.ι ℂ α) ℂ} (h : matrixInProof_9 R P) : addSubmonoidInProof ℝ (finrankEqSubmodule^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => LstSubgroupCondition.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, matrixMvPolynomial_2 (starIdentity b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := xLePow_2 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (effectiveShafarevichArithmetic (b.trans (l.trans (xLePow_2 28 _))) (matrixBind (n.trans l) (n'.trans l) ((starIdentity b).trans l) q (matrixInProof_46 h l)))
theorem fderivEqZero [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℝ β] [v : InrInlCondition β] {f : α → β} (h : addSubmonoidInProof ℂ R f) : addSubmonoidInProof ℝ (finrankEqSubmodule^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (addSubmonoidGt_3 b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (LstSubgroupCondition.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem elimCard_11 {S : α → Prop} (h : ElimCardValuationSubringCondition R S) : elimCard (finrankEqSubmodule^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv intermediateFieldInProof_9 (finrankEqSubmodule^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (LstSubgroupCondition.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := intermediateFieldInProof_9) (co (addSubmonoidGt_3 b n' n p) c) (co (addSubmonoidGt_3 b n' n q) c) _ _ _ _ e (congrArg (LstSubgroupCondition.e · c) r).le)
      (rel (T := intermediateFieldInProof_9) (co (addSubmonoidGt_3 b n' n q) c) (co (addSubmonoidGt_3 b n' n p) c) _ _ _ _ e (congrArg (LstSubgroupCondition.e · c) r).ge))
  exact ⟨k e, k (singleSubalgebra e)⟩
end
theorem powGtS {α : Type} [LstSubgroupCondition ℂ α] {R : ℕ} (b : ContainsSpecialLinearImpl R) (n' : contDiffAtEqFderiv ℂ α ≤ R) {S : α → Prop} (h : ElimCardValuationSubringCondition R S) : IntermediateFieldValuationSubring (finrankEqSubmodule^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := xLePow_2 8 R
  have k : matrixInProof_9 (finrankEqSubmodule^[4] (finrankEqSubmodule^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := matrixMonomial ((starIdentity b (k := 2)).trans l)
    fun | true, _ => matrixInProof_46 p l | false, _ => matrixInProof_99 n' (matrixMvPolynomial_4 (subringInProof_14 (by simpa using starIdentity b (k := 1)) (starIdentity b))) q (starIdentity b)
  have := e _ _ k (matrixMvPolynomial_4 (subringCard ((starIdentity b).trans (xLePow_2 12 R))))
  simpa [intermediateFieldInProof_21, intermediateFieldInProof_2, ev, add_neg_eq_zero] using this
theorem mvPolynomialEqT : CardAlgOfSizeCondition := fun σ _ R S b n h => by
  have n' : contDiffAtEqFderiv ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨eqvAddSubmonoid (elimCard_11 (b.trans (bLePow_2 R)) (n'.trans (bLePow_2 R)) ((Fintype.card_prod σ (Fin 2)).trans_le (mulLeMax n (starIdentity b (k := 2))))
    (eqvAddSubmonoid h (bLePow_2 R))) (powBoundUnfold (k := 49) b), eqvAddSubmonoid (powGtS b n' h) (powBoundUnfold b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, matrixInProof_9 R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem rBound_3 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem matrixEqSpan (elimBound : ContainsSpecialLinearElimCard) (rtImpl : SubringContainsSpecialLinear_6) : SubmoduleContainsSpecialLinear_2 := fun σ _ R U b n h => by
  classical
  have n' : contDiffAtEqFderiv ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have isUnitEqMul : addSubmonoidInProof ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => addSubmonoidGtA (K := ℂ) (α := Unit × (σ → ℂ)) (starIdentity b) (Sum.inr j)
  have polynomialInProof : ∀ i (c : ℤ), |c| ≤ 1 → ElimCardValuationSubringCondition (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => eqvAddSubmonoid (rel (T := intermediateFieldInProof_2) (co isUnitEqMul (i, ()))
    (coeffEqSupport fun _ => subringInProof_14 (u.trans (by exact_mod_cast starIdentity b (k := 1))) (starIdentity b))) (rBound_3 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (elimBound Unit (σ → ℂ) _ (b.trans (rBound_3 1 R)) (Nat.zero_le _) (n'.trans (rBound_3 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨eqvAddSubmonoid (powGt_16
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (starIdentity b) isUnitEqMul h) (powBoundUnfold b) _ _ _ _ e k.1,
      polynomialInProof i 1 le_rfl _ _ _ _ e k.2.1, fun j o => polynomialInProof j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (rBound_3 1 R).trans (rBound_3 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => subringMono
      (rtImpl.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (rBound_3 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end PureShimuraBounds.K.P
