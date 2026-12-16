import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.subringInProof_13
open Matrix PureShimura SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open PureShimura.mvPolynomialInProof_2 (subgroupEquiv_2 arithmeticActionMembership arithmeticActionIdentity arithmeticActionIdentity_2)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2)
variable {D : Dt} {Γ Γ' : Subgroup (memPts D.n)} {k k' : ℕ} {f f' : FrameMatrix D.L D.y₀ → ℂ} {γ : memPts D.n}

def valuationStrictBound (γ : memPts D.n) (F : FrameMatrix D.L D.y₀) : FrameMatrix D.L D.y₀ := (idealIdentity ℂ γ * of F :)
theorem mulIdentity_18 (γ δ : memPts D.n) (F : FrameMatrix D.L D.y₀) : valuationStrictBound (γ * δ) F = valuationStrictBound γ (valuationStrictBound δ F) := by
  rw [valuationStrictBound, idealIdentityIdentity_2, Matrix.mul_assoc]; rfl
theorem nIdentity_2 (F : FrameMatrix D.L D.y₀) : valuationStrictBound 1 F = F := by rw [valuationStrictBound, idealIdentityEqOne, Matrix.one_mul]; rfl
theorem isForm_6 : IsForm D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem yEqZero : IsForm D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem isForm (a : IsForm D.L D.y₀ Γ k f) (b : IsForm D.L D.y₀ Γ k' f') : IsForm D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem isForm_4 (a : IsForm D.L D.y₀ Γ k f) (b : IsForm D.L D.y₀ Γ k f') : IsForm D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem isForm_3 (a : IsForm D.L D.y₀ Γ k f) (j : ℕ) : IsForm D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact isForm_6
  | succ j h => rw [pow_succ]; exact isForm h a
theorem minpolyEqAevalIdentity {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → FrameMatrix D.L D.y₀ → ℂ} (a : ∀ i, IsForm D.L D.y₀ Γ (k i) (f i)) :
    IsForm D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact isForm_6
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact isForm (a i) h
theorem isForm_7 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : IsForm D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : IsForm D.L D.y₀ Γ' k (f ∘ valuationStrictBound γ) :=
  ⟨a.holo.comp (fun F _ => ((subringInProof_2.const (idealIdentity ℂ γ)).mul (subringInProof_2.idImpl F)).productSubmodules.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, ofRealIdentity_11 h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (idealIdentity ℂ γ) (of B) g).symm).trans (a.wt _ _ (ofRealIdentity_11 h u) g d),
    fun β v _ B u => (congrArg f (show valuationStrictBound γ (valuationStrictBound β B) = valuationStrictBound (γ * β * γ⁻¹) (valuationStrictBound γ B) by
      rw [← mulIdentity_18, ← mulIdentity_18, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (ofRealIdentity_11 h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (valuationStrictBound γ B)‖ ^ 2 * ‖det A‖ ^ k) (idealIdentityEqMul h (of B)).symm).trans_le
      (c _ _ (ofRealIdentity_11 h u))⟩
theorem valueEqZero_626 (lv : F.CanonicalHeightsImpl) (h : γ ∈ D.subMembership 1) {x} : (∀ B, IsFrame D.L D.y₀ x B → f (valuationStrictBound γ B) = 0) ↔
    ∀ B, IsFrame D.L D.y₀ (arithmeticAction γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (valuationStrictBound γ⁻¹ B) ((congrArg (IsFrame D.L D.y₀ · _) (arithmeticActionIdentity_2 γ x)).mp (ofRealIdentity_11 (subgroupEquiv_2 lv (inv_mem h)) u))
    rwa [← mulIdentity_18, mul_inv_cancel, nIdentity_2] at this, fun z _ u => z _ (ofRealIdentity_11 (subgroupEquiv_2 lv h) u)⟩
theorem tor (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) {x} (u : x ∈ D.X) : ∃ B₀, IsFrame D.L D.y₀ x B₀ ∧ ∀ Γ k f, IsForm D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, IsFrame D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, finsuppStrictBound, w1Impl, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f w1Impl).trans ((mul_eq_zero_iff_right (pow_ne_zero k finsuppStrictBound)).1 ((a.wt _ _ (h x u).1 w finsuppStrictBound).trans z))

open Polynomial in
theorem primrecGtRange {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem submoduleZModEqAlg {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem subgroupEquivForallMemImage (lv : F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) : SubgroupMemPtsCondition := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have auImpl := fun γ (u : γ ∈ Λ) => subgroupEquiv_2 lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ valuationStrictBound γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, isForm_7 (auImpl _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨arithmeticAction γ⁻¹ x, hV.ge ⟨arithmeticActionMembership lv (l1 (inv_mem u)) v.1,
      fun f w => (valueEqZero_626 lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using arithmeticActionIdentity_2 γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, IsForm D.L D.y₀ Λ k p) ∧ ∀ x ∈ fixedFieldMemIcc Λ V, ∀ B, IsFrame D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ arithmeticActionMembership lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨arithmeticActionMembership lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (valueEqZero_626 lv (l1 (inv_mem u))).2
      (by rw [arithmeticActionIdentity_2]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, oneMemPow, powBoundInProof, oneBound⟩ := submoduleZModEqAlg fun γ u => s2 γ (auImpl γ u)
  replace oneMemPow := oneMemPow.trans s1
  obtain ⟨B₀, b1Impl, b2Impl⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (valuationStrictBound (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (powBoundInProof q), _, hV.ge
    ⟨arithmeticActionMembership lv (l1 (powBoundInProof q)) u.1, fun f w => (hT f w).elim fun k a => (valueEqZero_626 lv (l1 (powBoundInProof q))).1 (b2Impl _ _ _ (isForm_7 (auImpl _ (powBoundInProof q)) a.2 (n _ (powBoundInProof q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (arithmeticActionIdentity_2 _ y).symm⟩
  choose f f1 f2 using this
  choose k k1Impl k2Impl using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ IsForm D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ fixedFieldMemIcc Λ V, ∀ B, IsFrame D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => k1Impl q).trans (Nat.mul_le_mul_right δ oneMemPow),
      minpolyEqAevalIdentity Finset.univ fun q => isForm_7 (auImpl _ (powBoundInProof q)) (k2Impl q) (n _ (powBoundInProof q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (oneBound γ a).1
    exact (valueEqZero_626 lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (mulIdentity_18 _ _ B).symm).trans (((k2Impl q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (oneBound 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ b1Impl).symm.trans (primrecGtRange (fun q => h (valuationStrictBound (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ valuationStrictBound (o q)) ^ (j + 1)) (IsForm D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => isForm_4) yEqZero fun q _ => isForm_3 (isForm_7 (auImpl _ (powBoundInProof q)) h1 (n _ (powBoundInProof q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ valuationStrictBound (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le oneMemPow)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ b1Impl)
  · obtain ⟨π, p⟩ := (oneBound μ v).2
    have e : ∀ q, h (valuationStrictBound (o (π q)) (valuationStrictBound μ B)) = h (valuationStrictBound (o q) B) := fun q => (congrArg h (show _ = valuationStrictBound (o (π q) * μ * (o q)⁻¹) (valuationStrictBound (o q) B) by
      rw [← mulIdentity_18, ← mulIdentity_18, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (ofRealIdentity_11 (auImpl _ (powBoundInProof q)) w))
    exact (Finset.sum_apply (valuationStrictBound μ B) _ _).trans (((π.sum_comp fun q => h (valuationStrictBound (o q) (valuationStrictBound μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ valuationStrictBound (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (powBoundInProof q) v, z, b, (congrArg (arithmeticAction (o q)) e).trans
      (arithmeticActionIdentity _ _ z).symm⟩ _ (ofRealIdentity_11 (auImpl _ (powBoundInProof q)) w))).trans (zero_pow j.succ_ne_zero)
end PureShimuraBounds.B.subringInProof_13
