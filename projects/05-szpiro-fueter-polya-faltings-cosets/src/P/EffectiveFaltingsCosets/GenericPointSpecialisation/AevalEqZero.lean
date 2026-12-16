module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueIdentity2
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AevalEqZero2
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.PderivEqAeval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_17
open MvPolynomial LogForms GCondition_10 Arithmetic.AmpleCotangent

private theorem evalEqAeval_24 {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (SubalgebraMatrixCondition_3 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (SubalgebraMatrixCondition_3 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let addBound_13 := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (addBound_13 u : L)
  have hl : LinearIndependent E l := addBound_13.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then addBound_13.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have hcoefImpl : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (addBound_13.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hcoefImpl α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem mvPolynomialEqZero_15 {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem mvPolynomialEqAeval_5 {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem evalIdentity_243 {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem evalEqZero_142 (S : UltrafilterTendstoTendstoCharZero) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.Point K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.SrcCompatAevalIffTgtData w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.Point S.E) (z : Fin (S.r + 1) → S.E), P.SrcCompatAevalIffTgtData z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, SubalgebraMatrixCondition_3, hl, hexpImpl⟩ := evalEqAeval_24 (E := S.E) G
  rw [hexpImpl M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.Point S.E) (z : Fin (S.r + 1) → S.E), P.SrcCompatAevalIffTgtData z → z o₁ = 1 → aeval z (SubalgebraMatrixCondition_3 u) = 0 := by
    intro P z hP hz
    have h1 := hexpImpl L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (SubalgebraMatrixCondition_3 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId S.E L) z (SubalgebraMatrixCondition_3 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, hqe⟩ := aevalIdentity_35 (SubalgebraMatrixCondition_3 u) o₁ _ le_rfl
  have hvImpl : ∀ p ∈ (Set.univ : Set (S.G.Point S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.SrcCompatAevalIffTgtData ((p.1.rep o₁)⁻¹ • p.1.rep) := (Point.repInProof p).smul (inv_ne_zero h0)
      have hzo : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz hzo
      rw [← hqe S.E _ hzo] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, h1, mul_zero, mul_zero]
  have hPolynomialGtAlgebraMap : aeval W.1.rep (X o₁ * q) = 0 :=
    (UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => hvImpl p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (Point.repInProof W).existsAlgebraMapRange hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 ((isHomogeneous_X _ _).mul hq), hPolynomialGtAlgebraMap, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, hqe K₀ w hwo] at hw0
  rw [CharZeroMvPolynomialCondition.aevalIdentity_21 i' w, hw0, map_zero, mul_zero]

theorem aevalEqZero_42 (S : UltrafilterTendstoTendstoCharZero) (hC : AddSubgroupPointCondition) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (hdefImpl : S.MvPolynomialIsHomogeneousCondition_23 ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : Tangent ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have aevalInProof_83 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (hdefImpl (S.ρ i) e he).1 (fun P => (Point.repInProof P).aevalIffEval S.homogeneous i) b
    have := mvPolynomialEqZero_15 (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.AevalCondition b x := ⟨hb, hxb, aevalInProof_83⟩
  obtain ⟨mvPolynomialGt_4, hxP⟩ : ∃ P : S.G.Point L, P.SrcCompatAevalIffTgtData x :=
    Point.existsPoint S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have hValueNeZero_28 : ζ b ≠ 0 := by
    intro hValueNeZero_28
    have h0 := hgen.2.2 L mvPolynomialGt_4 (X b) 1 (isHomogeneous_X _ b) (by simp [hValueNeZero_28])
    obtain ⟨u, -, hxu⟩ := (Point.repInProof mvPolynomialGt_4).existsAlgebraMapRange hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, hZImpl⟩ := UltrafilterTendstoTendstoCharZero.generatesEqUniv hC S hgen
  obtain ⟨o₁, e, he, hMulNeMulNeZero_4⟩ : ∃ o₁ e, S.ω.AevalCondition o₁ e ∧ (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e :=
    Point.existsPointSmul S.homogeneous _
  have hZ0 : Z.Specialises S.E (0 : S.G.Point S.E) := by
    have : (0 : S.G.Point S.E) ∈ S.supportMatrix Z := by rw [hZImpl]; trivial
    exact this
  have hOIdentity_2 : Z.1.rep o₁ ≠ 0 := hZ0.lamNeZero (Point.repInProof Z) hMulNeMulNeZero_4 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, starInProof_8⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have hPointIdentity : Z.SrcCompatAevalIffTgtData w := starInProof_8 ▸ (Point.repInProof Z).smul (inv_ne_zero hOIdentity_2)
  have hwo : w o₁ = 1 := by simp [starInProof_8, hOIdentity_2]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (Point.aevalEqZero_5 hPointIdentity hMulNeMulNeZero_4 hwo he.2.1).1 hZ0
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) mvPolynomialGt_4).SrcCompatAevalIffTgtData fun m => i₁ (x m) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).SrcCompatAevalIffTgtData fun m => i₀ (w m) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hPointIdentity
  generalize hAlgebraMapEqEval : S.G.map S.homogeneous (i₁.restrictScalars S.k) mvPolynomialGt_4 = ExpCastNonnegCondition at hX
  generalize hWdef : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = submoduleInProof_105 at hW
  have hYLePow : S.supportMatrix (ExpCastNonnegCondition - submoduleInProof_105) = Set.univ := by
    obtain ⟨ex, hex⟩ := GConditionCondition.existsPointSpecialises S mvPolynomialGt_4
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises S.E (ex - p) := by
      have : ex - p ∈ S.supportMatrix Z := by rw [hZImpl]; trivial
      exact this
    have := LogForms.GroupLaw.restrictScalarsSpecialises S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [hAlgebraMapEqEval, hWdef, sub_sub_cancel] at this
    exact this
  let algebraicClosureInProof_20 := AlgebraicClosure K
  let hMap_297 : S.E →ₐ[S.k] algebraicClosureInProof_20 := IsAlgClosed.lift
  letI : Algebra S.E algebraicClosureInProof_20 := hMap_297.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E algebraicClosureInProof_20 := IsScalarTower.of_algebraMap_eq fun c => (hMap_297.commutes c).symm
  have hMvPolynomial_14 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K algebraicClosureInProof_20 (ζ m)) q = algebraMap K algebraicClosureInProof_20 (aeval ζ q) := fun q =>
    CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.k K algebraicClosureInProof_20) ζ q
  have hAevalConditionIdentity_3 : S.ω.AevalCondition o fun m => algebraMap K algebraicClosureInProof_20 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K algebraicClosureInProof_20 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [hMvPolynomial_14, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, dependsOnInProof_15⟩ : ∃ P : S.G.Point algebraicClosureInProof_20, P.SrcCompatAevalIffTgtData fun m => algebraMap K algebraicClosureInProof_20 (ζ m) :=
    Point.existsPoint S.homogeneous hAevalConditionIdentity_3.2.2 ⟨o, hAevalConditionIdentity_3.1, by simp [hgen.1.2.1]⟩
  have hSpecialisesIdentity_2 : (ExpCastNonnegCondition - submoduleInProof_105).Specialises S.E Z₁ := GConditionCondition.specialisesInProof_3 S hYLePow algebraicClosureInProof_20 Z₁
  have hYSubsetMulAction : (ExpCastNonnegCondition - submoduleInProof_105).1.rep o ≠ 0 :=
    hSpecialisesIdentity_2.lamNeZero (Point.repInProof _) dependsOnInProof_15 (by simp [hgen.1.2.1])
  obtain ⟨v, hvdef⟩ : ∃ v, v = ((ExpCastNonnegCondition - submoduleInProof_105).1.rep o)⁻¹ • (ExpCastNonnegCondition - submoduleInProof_105).1.rep := ⟨_, rfl⟩
  have topInProof_64 : (ExpCastNonnegCondition - submoduleInProof_105).SrcCompatAevalIffTgtData v := hvdef ▸ (Point.repInProof _).smul (inv_ne_zero hYSubsetMulAction)
  have hvo : v o = 1 := by simp [hvdef, hYSubsetMulAction]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (Point.aevalEqZero_5 topInProof_64 dependsOnInProof_15 hvo hAevalConditionIdentity_3.2.1).1 hSpecialisesIdentity_2 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, hMvPolynomial_14] at h
    exact (map_eq_zero_iff _ (algebraMap K algebraicClosureInProof_20).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', logHeightLeFinrank⟩ := aevalIdentity_35 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [logHeightLeFinrank K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (ExpCastNonnegCondition - submoduleInProof_105) q' _ hq' h0
    rw [← logHeightLeFinrank M v hvo, hvdef, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := existsAevalXIdentityAeval ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 hValueNeZero_28
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have hRepIdentity_2 : (0 : S.G.Point L).SrcCompatAevalIffTgtData fun m => algebraMap S.E L (e m) := by
    have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) hMulNeMulNeZero_4
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L mvPolynomialGt_4 (0 : S.G.Point L) x _ hxP hRepIdentity_2
  have hu : mvPolynomialGt_4.SrcCompatAevalIffTgtData fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L mvPolynomialGt_4 (0 : S.G.Point L) x _ hxP hRepIdentity_2 j l₀ hjl
    have h' : (mvPolynomialGt_4 - 0).SrcCompatAevalIffTgtData _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, minimalPeriodInProof, tendstoAtTop_26⟩ := hxP.existsAlgebraMapRange hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have hfunImpl : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, aevalEqEval_3 φ hφ, hfunImpl]
  have hJImpl : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [aevalEqEval_3 φ hφ, hfunImpl]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => aevalIdentity_35 (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let mvPolynomialEval_47 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let mvPolynomialEval_46 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have hAlgebraMapIdentity_137 : ∀ c : S.k, mvPolynomialEval_47 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [mvPolynomialEval_47, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have algebraMapCoordBlowupChartRing : ∀ c : S.k, mvPolynomialEval_46 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [mvPolynomialEval_46]
  have hSLImpl : ∀ P : MvPolynomial (Fin (S.r + 1)) L, mvPolynomialEval_47 P = 0 → mvPolynomialEval_46 P = 0 := fun P hP =>
    evalEqZero_62 i₁ i₀ hi w e hwe P hP
  have hOneIdentity_13 : (Sum.elim (fun t => mvPolynomialEval_46 (C (x t))) fun s => mvPolynomialEval_46 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [mvPolynomialEval_46]
  have hArithmeticFunctionIdentity : ∀ m, mvPolynomialEval_46 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L mvPolynomialEval_46 algebraMapCoordBlowupChartRing, hOneIdentity_13]
    have := congrFun tendstoAtTop_26 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : mvPolynomialEval_46 (Λ b) = u₀ := by rw [hArithmeticFunctionIdentity, hx.2.1, mul_one]
  have hAevalIdentity_61 : ∀ m, mvPolynomialEval_47 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M mvPolynomialEval_47 hAlgebraMapIdentity_137]
    have hElimIdentity_8 : (Sum.elim (fun t => mvPolynomialEval_47 (C (x t))) fun s => mvPolynomialEval_47 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [mvPolynomialEval_47]
    rw [hElimIdentity_8]
  have hMb : mvPolynomialEval_47 (Λ b) ≠ 0 := fun h0 => minimalPeriodInProof (hcb ▸ hSLImpl _ h0)
  have hHomogeneous_6 : mvPolynomialEval_47 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := hSLImpl _ h0
    rw [hΛ L mvPolynomialEval_46 algebraMapCoordBlowupChartRing, hOneIdentity_13] at this
    exact this
  have hPosIdentity_2 : (ExpCastNonnegCondition - submoduleInProof_105).SrcCompatAevalIffTgtData fun m => mvPolynomialEval_47 (Λ m) := by
    have h := S.G.sound M ExpCastNonnegCondition submoduleInProof_105 _ _ hX hW j l₀ (by rw [← hAevalIdentity_61]; exact hHomogeneous_6)
    have e' : (fun m => mvPolynomialEval_47 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext hAevalIdentity_61
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, hSizeNonneg⟩ := topInProof_64.existsAlgebraMapRange hPosIdentity_2
  have hDifferentiableAtIdentity : ∀ m, mvPolynomialEval_47 (Λ m) / mvPolynomialEval_47 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun hSizeNonneg m, congrFun hSizeNonneg b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with hUdef
  have hUbImpl : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self hValueNeZero_28, map_one]
  have hMulIdentity_282 : ∀ m, mvPolynomialEval_47 (Λ m) = mvPolynomialEval_47 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← hDifferentiableAtIdentity m, mul_div_cancel₀ _ hMb]
  set PosDefCondition : Fin (S.r + 1) → M := fun m => mvPolynomialEval_47 (J m) - U m * mvPolynomialEval_47 (J b) with homogeneousInProof_6
  have hHomogeneous_17 : PosDefCondition b = 0 := by simp [homogeneousInProof_6, hUbImpl]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * PosDefCondition l = 0 := by
    intro f hf
    obtain ⟨baseSuppIdentity, hfh, hfe⟩ := aevalIdentity_35 f b f.totalDegree le_rfl
    have hCase_5 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ hValueNeZero_28]
    have hAevalEqAlgebraMap_11 : aeval ζ baseSuppIdentity = 0 := by
      rw [hCase_5, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hfh, hfe K (fun m => ζ m / ζ b) (div_self hValueNeZero_28), hf,
        mul_zero]
    have hPoint_2 : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.Point F) (z : Fin (S.r + 1) → F), P.SrcCompatAevalIffTgtData z →
        aeval z baseSuppIdentity = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P baseSuppIdentity _ hfh hAevalEqAlgebraMap_11
      obtain ⟨a, -, hza⟩ := (Point.repInProof P).existsAlgebraMapRange hz
      rw [hza, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hfh, h0, mul_zero]
    have hcc : constantCoeff baseSuppIdentity = 0 := by
      have h0 : aeval ((0 : K) • ζ) baseSuppIdentity = 0 := by
        rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hfh, hAevalEqAlgebraMap_11, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have rEqZero : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) baseSuppIdentity = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m baseSuppIdentity) * J m
    have hPoint_3 : ∀ (P' : S.G.Point S.E) (z' : Fin (S.r + 1) → S.E), P'.SrcCompatAevalIffTgtData z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let mvPolynomialEval_48 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have expInProof_152 : ∀ c : S.k, mvPolynomialEval_48 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [mvPolynomialEval_48]
      have hElimIdentity_42 : (Sum.elim (fun t => mvPolynomialEval_48 (C (x t))) fun s => mvPolynomialEval_48 (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [mvPolynomialEval_48]
      let mvPolynomialInProof_1053 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have hFMemDep : ∀ (P : S.G.Point S.E) (z : Fin (S.r + 1) → S.E), P.SrcCompatAevalIffTgtData z → z b = 1 → aeval z (aeval mvPolynomialInProof_1053 baseSuppIdentity) = 0 := by
        intro P z hP _
        have hc' := CharZeroMvPolynomialCondition.aevalIdentity_21 ((aeval z).restrictScalars S.k) mvPolynomialInProof_1053 baseSuppIdentity
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have mvPolynomialCastRingHom_6 : ∀ m, aeval z (mvPolynomialInProof_1053 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [mvPolynomialInProof_1053, mvPolynomialEqAeval_5 z z', Algebra.algebraMap_self_apply]
        simp only [mvPolynomialCastRingHom_6]
        by_cases hNeInProof : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := hNeInProof
          exact hPoint_2 S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at hNeInProof
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext hNeInProof]
          exact rEqZero S.E
      have hD := aevalEqZero_50 S hdefImpl hxy hxb hyb _ hFMemDep
      rw [aevalIdentity_124 baseSuppIdentity mvPolynomialInProof_1053 x y] at hD
      refine Eq.trans ?_ hD
      show mvPolynomialEval_48 G = _
      simp only [G, map_sum, map_mul, aevalEqEval_3 mvPolynomialEval_48 expInProof_152, hΛ L mvPolynomialEval_48 expInProof_152, hJImpl L mvPolynomialEval_48 expInProof_152, hElimIdentity_42]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [mvPolynomialInProof_1053, mvPolynomialEqAeval_5]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mvPolynomialInProof_1053, pderivEqAeval_4, mvPolynomialEqAeval_5]
        rw [mul_comm]
        simp [mvPolynomialEval_48]
    have hGLeMul : mvPolynomialEval_47 G = 0 := evalEqZero_142 S i₁ i₀ hPointIdentity hwo G hPoint_3
    simp only [G, map_sum, map_mul, aevalEqEval_3 mvPolynomialEval_47 hAlgebraMapIdentity_137] at hGLeMul
    have hpd : ∀ m, aeval (fun i => mvPolynomialEval_47 (Λ i)) (pderiv m baseSuppIdentity) =
        mvPolynomialEval_47 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m baseSuppIdentity) := fun m => by
      rw [show (fun i => mvPolynomialEval_47 (Λ i)) = mvPolynomialEval_47 (Λ b) • U from funext fun i => by rw [hMulIdentity_282]; rfl,
        CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at hGLeMul
    rw [← Finset.mul_sum] at hGLeMul
    have hG' : ∑ m, aeval U (pderiv m baseSuppIdentity) * mvPolynomialEval_47 (J m) = 0 :=
      (mul_eq_zero.1 hGLeMul).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [hUdef, CharZeroMvPolynomialCondition.aevalIdentity_21 κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have squarefreeInProof_10 : ∑ m, U m * aeval U (pderiv m baseSuppIdentity) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U hUbImpl, hfU, smul_zero]
    rw [aevalIdentity_258 f baseSuppIdentity b (fun A _ _ z hz => (hfe A z hz).symm) U PosDefCondition hUbImpl hHomogeneous_17]
    simp only [homogeneousInProof_6, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have e3Impl : ∑ m, aeval U (pderiv m baseSuppIdentity) * (U m * mvPolynomialEval_47 (J b)) = mvPolynomialEval_47 (J b) * ∑ m, U m * aeval U (pderiv m baseSuppIdentity) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e3Impl, squarefreeInProof_10, mul_zero, sub_zero]
  have hQdisj : mvPolynomialEval_47 Q = 0 := by
    have hAlgebraMapEqMapAlgebraMap := aevalEqZero_88 hξ κ c hc PosDefCondition hY
    simp only [Q, map_sum, map_mul, map_sub, aevalEqEval_3 mvPolynomialEval_47 hAlgebraMapIdentity_137]
    have e1 : ∀ l, aeval (fun m => mvPolynomialEval_47 (Λ m)) (ch l) = mvPolynomialEval_47 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => mvPolynomialEval_47 (Λ m)) = mvPolynomialEval_47 (Λ b) • U from funext fun m => by rw [hMulIdentity_282]; rfl,
        CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (hch l).1, (hch l).2 M U hUbImpl]
    simp only [e1]
    rw [show (∑ l, mvPolynomialEval_47 (Λ b) ^ N * aeval U (c l) * (mvPolynomialEval_47 (J l) * mvPolynomialEval_47 (Λ b) - mvPolynomialEval_47 (Λ l) * mvPolynomialEval_47 (J b))) =
        mvPolynomialEval_47 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * PosDefCondition l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hMulIdentity_282 l]
      simp only [homogeneousInProof_6]
      ring, hAlgebraMapEqMapAlgebraMap, mul_zero]
  have hminImpl : ∀ m, mvPolynomialEval_46 (J m) - x m * mvPolynomialEval_46 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have hvImpl : ∀ (P : S.G.Point S.E) (z : Fin (S.r + 1) → S.E), P.SrcCompatAevalIffTgtData z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have mvPolynomialCastRingHom_6 : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, mvPolynomialEqAeval_5 z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, mvPolynomialCastRingHom_6]
      by_cases hNeInProof : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := hNeInProof
        have h := S.G.sound S.E P (0 : S.G.Point S.E) z e hP hMulNeMulNeZero_4 j l hl
        have h' : (P - 0).SrcCompatAevalIffTgtData _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.existsAlgebraMapRange h'
        have hzmImpl := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at hzmImpl hzb
        rw [hzmImpl, hzb]
        ring
      · push_neg at hNeInProof
        rw [hNeInProof m, hNeInProof b]
        ring
    have hD := aevalEqZero_50 S hdefImpl hxy hxb hyb _ hvImpl
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = mvPolynomialEval_46 (J l) := by
      intro l
      rw [hJImpl L mvPolynomialEval_46 algebraMapCoordBlowupChartRing, hOneIdentity_13]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, pderivEqAeval_4, mvPolynomialEqAeval_5]
      rw [mul_comm]
      simp [mvPolynomialEval_46]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun tendstoAtTop_26 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, mvPolynomialEqAeval_5]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, evalIdentity_243, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have hLogLeJ := hSLImpl Q hQdisj
  simp only [Q, map_sum, map_mul, map_sub, aevalEqEval_3 mvPolynomialEval_46 algebraMapCoordBlowupChartRing, hArithmeticFunctionIdentity] at hLogLeJ
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at hLogLeJ
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (mvPolynomialEval_46 (J l) * u₀ - u₀ * x l * mvPolynomialEval_46 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hminImpl l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at hLogLeJ
  exact (mul_eq_zero.1 hLogLeJ).resolve_left (pow_ne_zero _ minimalPeriodInProof)

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_17
