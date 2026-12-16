import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PairIdentityAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Dt
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory (ofRealIdentity_4)
section
variable {n p : ℕ}
theorem normMulTransLe {q : primesSubringMonomial p} {N M : ℕ} {a : FlipCondition n (expAevalIdentity p)} (d : N ∣ M) (h : PosLinMonLinData q 1 ((N : expAevalIdentity p) • a)) : PosLinMonLinData q 1 ((M : expAevalIdentity p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (oneDivisibility q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem commuteIff {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem existsSubgroupCommute {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, AddSubgroupCondition M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, AddSubgroupCondition N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨iffDualNumberOnePos.2 fun _ => ⟨outEqF, outEqF⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).subringLinearMap (_root_.zpow_natCast _ _).symm, (c k).fderivIdentity.subringLinearMap (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
theorem existsCoprime {x : (FlipCondition D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, isAlgebraicIff A = (d : ℚ) • x.1) (b : ∃ A, isAlgebraicIff A = (d : ℚ) • x⁻¹.1) :
    matrixInProof_3.DenEqvCondition D D d x.1 := K.addIff_2.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.fderivIdentityMulNonsingInv_2 h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem grpRed_2 : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.BinaryPolynomialTopCondition := fun D C p hp e h3 c1 c2 c3Impl ofNatCond ofNatCond_2 grp red rat logPos_2 selGrp_2 P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, polynomialMvPolynomial, hg⟩ subgroupNormSq hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, AddSubgroupCondition 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have derivationMk_3 := expPowPos hp.out hg.2.1 (coeUnitsInvGrp bs.2.2.2.1) hg.2.2.1
  have hReflIdentity : ZsImpl e γ θ γ := ⟨kMembership_2 bs.2.2.2.1, .refl _, polynomialMvPolynomial.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | ZsImpl e γ θ η ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs η.1) ∧ ∃ t ∈ T, AddSubgroupCondition 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (mulIdentity_54 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').subringLinearMap (mulIdentity_563 ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (pIdentity_4 (P := P)).symm ▸ (r2 _ _ polynomialMvPolynomial.2.1).2.1 _ (.inl (r2 _ _ polynomialMvPolynomial.2.1).1), 1, T.one_mem,
        (derivationMk_3.pow 0).subringLinearMap (by group)⟩ }
  have hS := selGrp_2 P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.fderivIdentity.mul ((hg.2.1.mul d).mul hg.2.1.fderivIdentity)).subringLinearMap (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := PureShimura.hMap_11.pEqZero s (fun i j => ∃ η ∈ S, AddSubgroupCondition 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ ofNatCond) (fun s' ssImpl l => ?_) fun j _ =>
    ⟨(encardBound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.fderivIdentity).subringLinearMap (by group))).trans hS,
      (encardBound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.fderivIdentity.mul d).subringLinearMap (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have x2Impl : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have powBoundInProof_2 : 2 * p ^ ofNatCond_2 + 1 ≤ N * p * (N * p) ^ ofNatCond_2 := (show _ ≤ 3 * p ^ ofNatCond_2 by have := pow_pos hp.out.pos ofNatCond_2; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left x2Impl _) powBoundInProof_2).trans_eq (by generalize N * p = X; ring)))
  have aevalIff_5 := fun i (m : i ∈ s') => (ht i (ssImpl m)).1
  have key : ∀ i x M, Commute x (t i) → AddSubgroupCondition M (g⁻¹ * x * g) → IsUnitMvPolynomialCondition M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.subringLinearMap (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, κ, hAlgebraMapIdentity_17, h⟩ := logPos_2 _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.c3Impl h3⟩
    l polynomialMvPolynomial.1 fun i m => ⟨(rat P b γ bs).1, polynomialMvPolynomial.2.1, K.mulMemSubgroupZMod (ht i (ssImpl m)).2 subgroupNormSq, key i γ 1 ((hT _ (aevalIff_5 i m)).2 _ (.inr hReflIdentity)) derivationMk_3,
      key i θ N ((hT _ (aevalIff_5 i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ hAlgebraMapIdentity_17
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : AddSubgroupCondition 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (coeUnitsInvGrp hAlgebraMapIdentity_17).subringLinearMap (by group)
  have z : ZsImpl e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (aevalIff_5 i auxTerm)) (aevalIff_5 j measurableGtMvPolynomial),
    d.subringLinearMap (by rw [mul_assoc (t i)⁻¹, ((hT _ (aevalIff_5 j measurableGtMvPolynomial)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (derivationCondition_2 : E.DerivationCondition) (notBallCountable : E.SubfieldExplicitInequalities D) (h3 : 3 < p)
include derivationCondition_2 notBallCountable h3
theorem mvPolynomialEqT {x : (FlipCondition D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (subfieldInProof_4 : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (FlipCondition D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, isAlgebraicIff A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ subgroupZMod D p ∧ (∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F → ev q t = ev q (aLePow p (x ^ ofRealIdentity_4 D.n))) ∧
      (∀ η, Commute η (aLePow p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, AddSubgroupCondition M (t ^ k) := by
  classical
  choose τ t1 t2 j t3Impl using fun q : primesSubringMonomial p => PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.pairIdentityAlgebraMap _ D.L q.1.1 (ev q (aLePow p x)) (L.detNeZero D.mem) (mapMatrixInProof _ (mapMatrixInProof _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (primesSubringMonomial p), ∃ σ : U D.n p, σ.1 ∈ subgroupZMod D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.kMemSubgroupZMod K.powZeroTransLeMem, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.existsSubgroupZModSubalgebra h3 derivationCondition_2 notBallCountable (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.mapMatrixSubringMonomial h3 r1).1
      refine ⟨σ * ρ, K.mulMemSubgroupZMod a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (primesSubringMonomial p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left subfieldInProof_4.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F → ev q (aLePow p x ^ ofRealIdentity_4 D.n * σ) = ev q (aLePow p (x ^ ofRealIdentity_4 D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (aLePow p)]
  refine ⟨aLePow p x ^ ofRealIdentity_4 D.n * σ, K.mulMemSubgroupZMod (B.powMemSubgroupZMod (K.matrixMemSubgroupZMod (existsCoprime hx (mul_pos n0 subfieldInProof_4) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (aEqB_2 fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => dualNumber_4.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((aLePow p x ^ ofRealIdentity_4 D.n * σ) ^ k) = (ev q (aLePow p x) ^ ofRealIdentity_4 D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → PosLinMonLinData q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : expAevalIdentity p) • y.1) := fun y r =>
      normMulTransLe ((Finset.dvd_prod_of_mem (fun q : primesSubringMonomial p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (t3Impl q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (t3Impl q k u v).2⟩
  have : ∀ (y : (FlipCondition D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (aLePow p (y ^ (ofRealIdentity_4 D.n * k))) = ev q t →
      PosLinMonLinData q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : expAevalIdentity p) • t.1) := fun y t r e => normMulTransLe (dvd_mul_right _ _) (transLeMatrix_2 e
    (matrixInProof_327 (F := F ^ (ofRealIdentity_4 D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (aLePow p (x ^ (ofRealIdentity_4 D.n * k))) = ev q ((aLePow p x ^ ofRealIdentity_4 D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : padicAlgCl D C p} {P : Pt e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.addSubgroupLam e c) (hw : w.1 ∈ subgroupZMod D p) (mulIdentity_9 : AddSubgroupCondition 1 w)
include h hw mulIdentity_9
theorem existsDerivationConditionMulIdentity (d : CardSubMembershipCondition e P γ θ g N N₁) (subgroupNormSq : g.1 ∈ subgroupZMod D p) (𝒪 : Submonoid (FlipCondition D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, isAlgebraicIff A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (FlipCondition D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (aLePow p (x j)) (aLePow p (x i))) ∧ (∀ η, η = θ ∨ ZsImpl e γ θ η → Commute (w⁻¹ * η * w) (aLePow p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F i * F j → PosLinMonLinData q 1 (g⁻¹ * (w * aLePow p ((x i ^ ofRealIdentity_4 D.n)⁻¹ * x j ^ ofRealIdentity_4 D.n) * w⁻¹) * g).1 ∧
        PosLinMonLinData q 1 (g⁻¹ * (w * aLePow p ((x j ^ ofRealIdentity_4 D.n)⁻¹ * x i ^ ofRealIdentity_4 D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 t3Impl M univPiFinset using fun i m => mvPolynomialEqT derivationCondition_2 notBallCountable h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, T2Impl⟩ := existsSubgroupCommute (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ ZsImpl e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((mulIdentity_9.mul (univPiFinset i m k)).mul mulIdentity_9.fderivIdentity).subringLinearMap conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => commuteIff (t3Impl i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (t3Impl j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, r⟩ := h P γ θ g N N₁ N₂ T d subgroupNormSq (fun t m => ⟨(T2Impl t m).1, fun η a => (T2Impl t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.mulMemSubgroupZMod (K.mulMemSubgroupZMod hw (t1 i m)) (coe_units_inv w ▸ (K.mulEqSubgroupZMod h3 hw).2)⟩) l
  refine ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, fun q a => ?_⟩
  have a1 := t2 i auxTerm q fun b => a (b.mul_right _)
  have a2 := t2 j measurableGtMvPolynomial q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (aLePow p (x i ^ ofRealIdentity_4 D.n)) → ev q (t j) = ev q (aLePow p (x j ^ ofRealIdentity_4 D.n)) →
      AddSubgroupCondition 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → PosLinMonLinData q 1 (g⁻¹ * (w * aLePow p ((x i ^ ofRealIdentity_4 D.n)⁻¹ * x j ^ ofRealIdentity_4 D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => transLeMatrixEq (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * aLePow p ((x i ^ ofRealIdentity_4 D.n)⁻¹ * x j ^ ofRealIdentity_4 D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (iffDualNumberOnePos.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.subringLinearMap (by group)), this j i a2 a1 (r.fderivIdentity.subringLinearMap (by group))⟩
theorem encardLePow_7 {b u} {W : ℕ → memPts D.n} (bs : BsImpl P b γ.1) (polynomialMvPolynomial : θ.1 ∈ subgroupZMod D p ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs θ.1) ∧ Commute γ θ) (groupInProof_4 : AddSubgroupCondition N θ) (lieSubalgebraLieSpan : subfieldInProof_3 u γ.1)
    (lw : ∀ M, subringInProof p M → SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff (W M).1)) w.1) (Q : FlipCondition D.n ℚ → Prop) (hQ : ∀ s : (FlipCondition D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (FlipCondition D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (aLePow p s') (aLePow p s)) ∧ ∀ η, η = θ ∨ ZsImpl e γ θ η → Commute (w⁻¹ * η * w) (aLePow p s)) {g : FlipCondition D.n ℚ} (lv : subringInProof p N₁) (hg : D.Hom D g)
    (cg : matrixInProof_10 p g * θ.1 = θ.1 * matrixInProof_10 p g) (dg : MvPolynomialIsHomogeneousCondition_2 N₁ g) (inlInrSubmodule : ∃ A, isAlgebraicIff (u (N₁ ^ 2)) * g = g * isAlgebraicIff A) :
    Set.encard {Λ : Set (FlipCondition D.n ℚ) | ∃ (s : FlipCondition D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ MvPolynomialIsHomogeneousCondition_2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ ofRealIdentity_4 D.n * isAlgebraicIff (W (N₁ ^ 2))⁻¹.1 * g * isAlgebraicIff A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity dg
  obtain ⟨A, inlInrSubmodule⟩ := inlInrSubmodule
  have l2Impl : subringInProof p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have instLogDetMax := aEqZero_5 (p := p) dg
  replace lw := normIff_2.1 (lw _ l2Impl)
  generalize W (N₁ ^ 2) = W at lw
  let V := evalGtIdentity (Int.castRingHom ℚ) W
  have sub : ∀ x y : (FlipCondition D.n ℚ)ˣ, (∀ q : primesSubringMonomial p, q.1.1 ∣ N₁ → PosLinMonLinData q 1 ((aLePow p g)⁻¹ * (w * aLePow p (x⁻¹ * y) * w⁻¹) * aLePow p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * isAlgebraicIff A) →
      ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * isAlgebraicIff A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := finitePlaceEqAlgebraMap {q : primesSubringMonomial p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((mulOneInvMul (x := aLePow p V * w⁻¹) instLogDetMax (normIff_2.2 fun q => ?_) q).valuationIdentity_13 (k q m)).valuationIdentity_13 (mulOneInvMul (x := w * aLePow p V⁻¹) instLogDetMax (normIff_2.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = aLePow p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (iffDualNumberOnePos.1 mulIdentity_9 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (matrixInProof_126 W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← matrixIdentity_17, ← mulIdentity_7, W.mul_inv, K.matrixEqOne_5, matrixIdentity_22] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, mulIdentity_7, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine PureShimura.hMap_11.encardLeB fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (FlipCondition D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ MvPolynomialIsHomogeneousCondition_2 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ ofRealIdentity_4 D.n).1 * V⁻¹.1 * g * isAlgebraicIff A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 using this
  obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, r⟩ := existsDerivationConditionMulIdentity derivationCondition_2 notBallCountable h3 h hw mulIdentity_9 (g := aLePow p g) ⟨⟨b, bs⟩, polynomialMvPolynomial, mapMatrixInProof _ hg.1, instLogDetMax, fun q => powPosLeRfl instLogDetMax
    (normIff_2.1 (lieSubalgebraLieSpan _ l2Impl.1 l2Impl.2.2) q).symm (mulPosCastMul ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((matrixIdentity_17 _ _).symm.trans
      ((congrArg _ inlInrSubmodule).trans (matrixIdentity_17 _ _)))).trans ((aLePow p g).inv_mul_cancel_left _))) (matrixInProof_126 A)), groupInProof_4.subringLinearMap (by rw [mul_assoc, ← show aLePow p g * θ = θ * aLePow p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.matrixMemSubgroupZMod (existsCoprime hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, matrixMapInjectiveEq N₁ A⟩) s x F (fun i m =>
      let ⟨pairIdentity, _, A, B, a, b⟩ := powBoundInProof_8 i m; let k := hQ _ (x1 i m) (x2Impl i m)
      ⟨⟨x1 i m, k.1.1, pairIdentity, fun j m' => k.1.2 _ (x1 j m') (x2Impl j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : primesSubringMonomial p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((powBoundInProof_2 i auxTerm).mul_left (powBoundInProof_2 j measurableGtMvPolynomial)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((valuePos_6 i auxTerm).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (valuePos_6 j measurableGtMvPolynomial).symm))

end
theorem grpRed (derivationCondition_2 : E.DerivationCondition) (aut : SpecialPointFrobenius.DetMatrixCondition_2) (evalEqSum : CoreConditionSpanInsertCondition) (vIdentityToLin : GroundNumberFieldCondition_5) : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition := fun D C p hp e h3 ofNatCond c1 c2 c3Impl notBallCountable logLeFinrank grp red oneBound withLpEqStar
    P b γ u t θ N W w 𝔱 V x bs mk lieSubalgebraLieSpan cN polynomialMvPolynomial isSymmOneUnivIdentity lw ⟨wK, ⟨x₀, valuationBound⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace withLpEqStar := withLpEqStar.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (withLpEqStar _ wK.1).1.1
  have hAlgEqDivMem := (withLpEqStar _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := hAlgEqDivMem.1
  obtain ⟨θ, rfl⟩ := MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity (rightNeZeroOfMulDet polynomialMvPolynomial.1)
  simp only [subalgebraExpSym, ← coe_units_inv, inv_inv] at wK tg
  have mulIdentity_9 : AddSubgroupCondition 1 w := (coeUnitsInvGrp wK).fderivIdentity
  have subringInProof_25 : MvPolynomialIsHomogeneousCondition D.L w.1 := MvPolynomialIsHomogeneousCondition.fderivIdentity (withLpEqStar _ wK.1).1.2 w.inv_mul
  have hCommuteEqUnits : Commute γ (aLePow p θ) := Units.ext (matrixIdentity_138 polynomialMvPolynomial.2.1 hAlgEqDivMem (matrixNormNonnegEq hp.out h3 lieSubalgebraLieSpan (evalEqSum D C _ _ _ mk t isSymmOneUnivIdentity)))
  have padicIntDistinct : Commute w (aLePow p θ) := Units.ext (matrixIdentity_138 polynomialMvPolynomial.2.1 ⟨w.isUnit, subringInProof_25⟩ (by
    have := matrixEqZero_121 hp.out h3 (Φ := 1) (z := zeroLocusGt t) (a := w.1 - 1) fun M l => ⟨isAlgebraicIff (W M).1 - 1, normIff_2.2 fun q => by
      rw [matrixIdentity_198, matrixIdentity_22, sub_sub_sub_cancel_right]; exact normIff_2.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (TorCondition.castInProof _ _).symm.trans (congrArg zeroLocusGt (hw M l).1)⟩
    rwa [matrixIdentity_22, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have hGrp := K.matrixMemSubgroupZMod (p := p) polynomialMvPolynomial.1
  have fx : ∀ η, ZsImpl e γ (aLePow p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ isAdicCompleteIdeal_2 p z = isAdicCompleteIdeal_2 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have mvPolynomialEval_5 : w.1 ∈ subgroupZMod D p := by simpa only [← coe_units_inv, inv_inv] using (K.mulEqSubgroupZMod h3 wK.1).2
  have dt := fun s : (FlipCondition D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg inlInrSubmodule => (encardLePow_7 derivationCondition_2 notBallCountable h3 (θ := aLePow p θ) logLeFinrank mvPolynomialEval_5 mulIdentity_9 bs ⟨hGrp, ?_, hCommuteEqUnits⟩
    (aEqZero_5 (rightNeZeroOfMulDet polynomialMvPolynomial.1)) lieSubalgebraLieSpan (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ valuationBound.1.1 _ a.1 (dt s) (matIdentity valuationBound.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := vIdentityToLin D 𝔱 x₀ s valuationBound ⟨a, dt s, b⟩
        Units.ext (matrixIdentity_138 k ⟨(aLePow p s').isUnit, mapMatrixInProof (subringMonomial p) a'.1⟩ ((matrixIdentity_136 _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (matrixIdentity_138 polynomialMvPolynomial.2.1
      ⟨(MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity dg).map (subringMonomial p).mapMatrix, mapMatrixInProof (subringMonomial p) hg.1⟩ (by rw [matrixIdentity_136, gt])) dg inlInrSubmodule).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos polynomialMvPolynomial.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (matrixInProof_10 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine matrixEqZero_121 hp.out h3 fun M l => ⟨isAlgebraicIff (W M)⁻¹.1, normIff_2.2 fun q => K.onePosOneMul (normIff_2.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (aLePow p (evalGtIdentity (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (matrixInProof_126 _) (iffDualNumberOnePos.1 mulIdentity_9 q).2, ?_⟩
      have i : ∀ v, isAlgebraicIff (W M)⁻¹.1 *ᵥ isAlgebraicIff (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← mulIdentity_7, Units.inv_mul, K.matrixEqOne_5, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((isAlgebraicIff (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show isAlgebraicIff (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, matrixIdentity_136, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (injectiveInProof_64 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * matrixInProof_10 p θ, P.E * matrixInProof_3.idealEqFinrank θ⁻¹.1⟩ (.inr ⟨N, cN, θ, polynomialMvPolynomial.1, (matrixEqY_3 polynomialMvPolynomial isSymmOneUnivIdentity).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← castEqMatrix, θ.inv_mul, singleIdentity_4, Matrix.mul_one]⟩)).fieldIdentity _
  obtain ⟨t₀, m, k⟩ := vIdentityToLin D 𝔱 x₀ s valuationBound ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (matrixIdentity_138 k ⟨Units.isUnit _, ((subringInProof_25.fderivIdentity w.mul_inv).mul (withLpEqStar _ (c.elim (· ▸ hGrp) (ga ·.1))).1.2).mul subringInProof_25⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (aLePow p θ ^ c3Impl) ⟨(withLpEqStar _ hGrp).2, hCommuteEqUnits.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(padicIntDistinct.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, padicIntDistinct.inv_mul_cancel]
  exact (matrixIdentity_136 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (polynomialMvPolynomial.2.2 1 one_pos).2 _).2 (((polynomialMvPolynomial.2.2 _ oneBound).2 _).1 (injectiveInProof_64 ((matrixIdentity_136 _ _).symm.trans this)))))

end PureShimura.PadicFrobenius.hMap_11
