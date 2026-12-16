import P.SpecialClosureComplexity.AdicGaloisRepresentations.PolynomialIdentityLog
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ToValNormIntCastLeOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
open Filter Topology
section
variable {n : ℕ} {L : LieLattice n} {F : Type} [Field F]
theorem semiconjByMembership {W : FlipCondition n F} {S : Set (FlipCondition n F)} {𝒜 : Subalgebra F (FlipCondition n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem semiconjByPolynomial {W A B : FlipCondition n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem vMembership_7 {g x : FlipCondition n F} {V : adjoinFiniteDimensional n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem normalizerIffMul {V : adjoinFiniteDimensional n F} {a : MatrixMvPolynomialCondition n F} : a ∈ inlEqMvPolynomial L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq a, neg_mem_iff]
theorem minpolySeparable_5 {W A x x' : FlipCondition n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (semiconjByPolynomial h _).eq, minpoly.aeval, mul_zero]
theorem spectrumBound {J} (hJImpl : J ∈ pts L) {g ε : FlipCondition n ℂ} {a : MatrixMvPolynomialCondition n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : MvPolynomialIsHomogeneousCondition L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : mvPolynomialXCharpoly (ε * g + (1 - ε)) ≤ mvPolynomialXCharpoly (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (spectrumLeN _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, valueEqZero, zero_mulVec]⟩) fun o => ⟨a, o, valueEqZero_5 a⟩
  have f : g *ᵥ x = x := injectiveLieAlgebra hJImpl (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← mulIdentity_3, hx, valueEqZero]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : FlipCondition (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (semiconjByPolynomial s _).eq, mul_add, mul_assoc, mul_one]; abel,
    mvPolynomialXCharpoly, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem integralBoundIff_4 {V : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n ℂ} : a ∈ inlEqMvPolynomial L (integralBound V) ↔ a ∈ integralBound (inlEqMvPolynomial L V) := by
  refine ⟨fun h => toCMemIntegralBound.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := toCMemIntegralBound.1 (neg_mem (normalizerIffMul.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← mulVecDotProductEq, ← algebraMapIdentity_2] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine normalizerIffMul.2 (Submodule.span_le (p := (integralBound V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, normalizerIffMul.1 p b q, (mapMatrixIdentity_10 (Rat.castHom ℂ) _ b).trans (by rw [algebraMapIdentity_2]; rfl)⟩
theorem subEqCard_2 {l m : ℕ} [Fact l.Prime] {g : FlipCondition n ℚ_[l]} {a} (h : submoduleInProof_23 L (g ^ m) a) (o : 0 < m) : submoduleInProof_23 L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem submoduleEqSpectrum (valuationBound : NormedFieldCharZeroCondition) {n l : ℕ} [Fact l.Prime] (L : LieLattice n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : FlipCondition n F} (e : ε * ε = ε) (𝒯 : Submonoid (FlipCondition n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, submoduleInProof_23 L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine valuationBound F n m ⟨⟨(fun g : FlipCondition n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [addIdentity_508 e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← algebraMapIdentity_2]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : FlipCondition n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem subDepLeAevalIdentity (dimInProof_2 : F.LieValuationPrimesCondition) {D : Dt} {U y} (t : D.valuationPrimes U y) (u : U ≤ D.subDep y) : inlEqMvPolynomial D.L (D.subDep y) ≤ inlEqMvPolynomial D.L (aevalIdentity_2 D U) := fun a p => by
  have b : D.subDep y ≤ inlEqMvPolynomial D.L U := sInf_le ⟨fun x p x' q => normalizerIffMul.2 fun b r => by
    rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (normalizerIffMul.1 p _ (normalizerIffMul.1 q b r)) (normalizerIffMul.1 q _ (normalizerIffMul.1 p b r)), toRMemSubmodule.2 fun φ => normalizerIffMul.2 fun b r =>
      matrixIdentityMapNegEq φ y b ▸ toRMemSubmodule.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((dimInProof_2 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (normalizerIffMul.1 (b (normalizerIffMul.1 p x (u q))) x' r) (neg_mem (normalizerIffMul.1 (b (normalizerIffMul.1 p x' (u r))) x q))
    rwa [← mulVecDotProductEq, mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine normalizerIffMul.2 (Submodule.span_le (p := (aevalIdentity_2 D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} (R : PrimeMatrixLimTopData C k y) {σ : matrixInProof_61 k} {l : ℕ} [Fact l.Prime] {ε : FlipCondition D.n ℂ} {u}
theorem polynomialEqMatrix (h : C.SrcTgtCoreConditionToRData σ.1 y y u) : AdicIndexBounds.subfieldInProof_3.matrixInProof_19 (R.ϱ l σ) u := fun i j N o => by simpa [canonicalHeights_3, isAlgebraicIff] using (R.lim σ u h l).2 N o i j
theorem mvPolynomialIffHyperfilter (h : C.SrcTgtCoreConditionToRData σ.1 y y u) : subfieldInProof_3 u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using polynomialEqMatrix R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open AdicIndexBounds.subfieldInProof_3 in
theorem mvPolynomialIffMatrix {n : ℕ} {U : CoeffConstantZeroCondition n} {g : FlipCondition n ℚ_[l]} {u} (h : matrixInProof_19 g u) (f : SupportMonomialCondition u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ integralBound U, g.map i *ᵥ a ∈ integralBound U :=
  submoduleLeP_3 (K := ℂ) (P := (integralBound U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ toSubmoduleInProof _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (MatrixMvPolynomialCondition n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := cardDistinct (l := l) e
      obtain ⟨b, b1Impl, b2Impl⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨zeroLocusGt b, b1Impl, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact addLeMax_4 (h.inlIdentity a i N p) (mulEqZero (b2Impl i)) (by simp [zeroLocusGt])
    show g.map i *ᵥ toSubmoduleInProof ℂ a ∈ integralBound U
    rw [toSubmoduleIdentity_2]
    exact toCMemIntegralBound.2 fun φ => submoduleIff_3.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem qNeSubmodule (log : EncArrCondition) {a} (h : submoduleInProof_23 D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ submoduleInProof_23 D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).2 a' (subEqCard_2 (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem submoduleMemSubring (fullCondition_66 : CenLieCondition) (e : SubgroupCondition D ε) {ω} (h : ω ∈ PureShimura.W.TrdegOverCondition_2 D) : ∃ z : ℂ, z • ε = ε * matrixInProof_8 ω := by
  obtain ⟨s, a, -, b, c⟩ := (fullCondition_66 D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem addLeM_2 (valuationBound : NormedFieldCharZeroCondition) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (v : valuationSubringInProof l) (e : SubgroupCondition D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), normedFieldEqNorm v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ lieSub l C k y) {a} (p : submoduleInProof_23 D.L (R.ϱ l σ) a) :
    ∀ b ∈ integralBound (aevalIdentity_2 D U), mvPolynomialXCharpoly (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : adjoinFiniteDimensional D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, submoduleInProof_23 D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ matrixInProof_14 D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have smImpl : ∀ (c : ℚ_[l]) (x : MatrixMvPolynomialCondition D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, submoduleInProof_23 D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := qNeSubmodule log p o
    rw [e', smImpl]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ PureShimura.W.TrdegOverCondition_2 D, ∀ b ∈ T, matrixInProof_8 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := submoduleMemSubring fullCondition_66 e c
    rw [hT, mulIdentity_394 (z := matrixInProof_8 ω) (sumGt_5 (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have t3Impl : ∀ x ∈ lieSub l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10, canonicalHeightsEqMatrix]
      exact t2 ω c _ (t1 ⟨τ, matrixIff_2.2 f⟩ a (by rwa [← tendsto_nhds_unique s (mvPolynomialIffHyperfilter R (σ := ⟨τ, matrixIff_2.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : MatrixMvPolynomialCondition D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [smImpl]; exact T.smul_mem _ p
  have univPiFinset : aevalIdentity_2 D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (t3Impl _ (r x m)))
  exact submoduleEqSpectrum valuationBound D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨commuteInProof_34 v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact univPiFinset m) q)))
end
variable {S : EvenAevalIdentityValuationData}
theorem factorialBoundFactorial_2 (dimInProof_2 : F.LieValuationPrimesCondition) (valuationBound : NormedFieldCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (submoduleBound_3 : MatrixPrimeCondition) (powMemIdeal : MatrixIsIntegralCondition) (commuteRefl : ValuationConditionLieCondition) (idealMvPolynomial : ValuationPrimesAevalIdentity_2)
    (extInProof_123 : Ext S → SubmoduleSubalgebraCondition_5 S) : ExtArtinLSeriesCondition_2 S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, factorialBound⟩ := x.prodEqZero.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, prodEqZero⟩ := x.prodEqZero.2.1 D (topInProof_11 s) r₀ r2
  obtain ⟨c₁, valuationLtOne⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := powMemIdeal D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, valuationLtOne⟩ := valuationLtOne y k η hi hh
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2Impl b4Impl b3Impl m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (addLePow_6 x2Impl r1 ((Real.log_le_self (by positivity)).trans (powBoundInProof_41 x2Impl _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have p3Impl := cLtP w b3Impl (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -, ce, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (R := R) (by omega) mk).1 m) (by omega)
    (b4Impl ▸ matrixIff_2.1 σ.2 _ hz) (valuationLtOne p w (mt (·.mul_right _) b3Impl) (b4Impl ▸ matrixIff_2.1 σ.2)) (b4Impl ▸ mk)
  obtain ⟨θ, e1, e2, e3Impl, ⟨N, n1, j, n2Impl⟩, N', toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := ce x.ar.1
  obtain ⟨pairIdentity, -, d1, d2, ⟨_, -, d3⟩, -⟩ := prodEqZero.frob
  have subringInProof_8 : matrixInProof_4 δ *ᵥ z = z := submoduleIff (W := (matrixInProof_4 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (d2 a h))) prodEqZero.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z prodEqZero.tor.1.1 θ N N' (p ^ j) e3Impl.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (kMembership (Rat.castHom ℝ) e1) ((mapMatrixInProof (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) subringInProof_8)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((fullCondition_66 D).1 𝔱 δ (Submodule.ext fun b =>
      cenIff.trans (prodEqZero.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) n2Impl powBoundInProof_3 addLePow
  have t := submoduleBound_3 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W', -, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o logLeNatAbs => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast powMulPowLePowLeft (addLePow_6 p2 (addLePow_6 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast toNNRealSubmodule))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w1Impl, w2Impl, submoduleExpSym, -⟩ := t l o
  have u := w1Impl.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {matrixInProof_8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hSupportMonomialIdentity_2, rfl⟩ := qNeSubmodule log logLeNatAbs (mul_pos c0 pairIdentity)
    rw [← algebraMapIdentity_2, matrixMapSmulEq]
    refine semiconjByMembership ?_ _ (kMembership v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l _)).2 a hSupportMonomialIdentity_2).1 q))
    rintro _ rfl
    refine ⟨matrixInProof_8 δ ^ f, pow_mem (kMembership (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← canonicalHeightsEqMatrix v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map submoduleExpSym v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => idealMvPolynomial D U y _ (commuteRefl D U y ex.1).1 (integralBoundIff_4.2 (Submodule.span_mono (Set.image_mono (subDepLeAevalIdentity dimInProof_2 ex.1 ex.2.1))
    (integralBoundIff_4.1 (normalizerIffMul.2 (vMembership_7 (mvPolynomialIffMatrix (polynomialEqMatrix R mk) (x.prodEqZero.2.2.2.2.1 D σ y γ _ mk (subDep_2 hi.1)) v.κ) (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).2 a logLeNatAbs).1)))))) (minpolySeparable_5 (sep.map (f := Rat.castHom ℂ)) ((aevalIdentity_47 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (addLeM_2 valuationBound log fullCondition_66 v e (fun τ => extInProof_123 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) logLeNatAbs b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjByMembership (W := W.map v.κ) (𝒜 := vanishingIdealIff D (matrixInProof_8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commuteMatrix_3 v.κ w2Impl ω h).symm⟩]) π m
    have := (matrixInProof_25.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w1Impl.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w1Impl.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w1Impl.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pairIdentity) o
  rw [← pow_mul] at h
  rw [← powIdentity_72 i oneLtValuation log (show σ ∈ K R (3 ^ 2) from top.1) e o', powEqMatrix_2 i fullCondition_66 submoduleInProof_20 hValuationEqMax mvPolynomialEval e, ← powEqMatrix_2 v.κ fullCondition_66 w1Impl w2Impl submoduleExpSym e]
  obtain ⟨a', q, q0, hSupportMonomialIdentity_2, e'⟩ := qNeSubmodule log logLeNatAbs o'
  refine spectrumBound D.mem (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ (Algebra.adjoin_le ?_ (adjoinMembership_8 log h hSupportMonomialIdentity_2))) (mapMatrixInProof _ (isNonarchimedeanFactorial R l _).1.2)
    ((isNonarchimedeanFactorial R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrixMapSmulEq]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.GaloisRepresentations.B
