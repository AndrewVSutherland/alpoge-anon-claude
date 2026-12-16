import P.PureShimuraVarieties.GaloisActionOnPoints.OneSubMulMulOneSub
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EqLocusMemConsSelfTheory
open Matrix Filter Topology PureShimura.L Polynomial
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : FlipCondition D.n F}
  {α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {x : MatrixMvPolynomialCondition D.n ℚ}

theorem algebraMapIdentity_5 (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem algebraMapEqMvPolynomial_3 (a : FlipCondition D.n ℚ) : (algebraMap F K).mapMatrix (mvPolynomialInProof_5 F a) = mvPolynomialInProof_5 K a := Matrix.ext fun _ _ => algebraMapIdentity_5 _
theorem mulMemLinearMap (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) (W : Submodule K (MatrixMvPolynomialCondition D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [mapMatrixIdentity]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => algebraMapIdentity_5 _]
    exact hW z hz
theorem subDepMemClosure (h : AnalyticOnNhdBallMapsToKroneckerData D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem subringEqFromBlocks (h : AnalyticOnNhdBallMapsToKroneckerData D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem aevalMemAdjoin_2 {c} (h : c ∈ subalgebraInProof_19 D K) (P : ℚ[X]) : aeval c P ∈ subalgebraInProof_19 D K :=
  Algebra.adjoin_le (S := (subalgebraInProof_19 D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem aMemSubring (h : AnalyticOnNhdBallMapsToKroneckerData D α y x) : mvPolynomialInProof_5 K α ∈ subalgebraInProof_19 D K := by
  obtain ⟨P, rfl⟩ := subDepMemClosure h
  rw [← aeval_algHom_apply, mvPolynomialEqAlgebraMap_5]
  exact aevalMemAdjoin_2 (sMembership_5 _) P
theorem mNePolynomial {p c c' : FlipCondition D.n K} (ψ χ : FlipCondition D.n K →ₗ[K] FlipCondition D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem canonicalHeights_13 (el : IsAlgebraicSubDepCondition) (mulMemToSubmodule : SubmoduleEvalCondition_2) : InjectiveSubringMonomialCondition := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : subalgebraMatrix π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have toXInProof : subalgebraMatrix p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (MatrixMvPolynomialCondition D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, AnalyticOnNhdBallMapsToKroneckerData D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => mulMemLinearMap (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ hPoly mδ nd hρ tr => ?_⟩
  · have elimMvPolynomial := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => injectiveInProof_32 (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, toXInProof.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [toXInProof.colIdentity, MvPolynomialIsHomogeneousCondition.colIdentity az.2, a, b]
    · obtain ⟨P, hP⟩ := subringEqFromBlocks e
      have m := aMemSubring (K := K) e
      have := mNePolynomial (p := p) (c := mvPolynomialInProof_5 K α) (c' := mvPolynomialInProof_5 K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', toXInProof.mul m, ← mul_assoc, show z * (p * mvPolynomialInProof_5 K α) = p * mvPolynomialInProof_5 K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, mvPolynomialEqAlgebraMap_5, toXInProof.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact elimMvPolynomial.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (FlipCondition D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have toSubmoduleInProof_3 : ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → mvPolynomialInProof_5 F w.prod ∈ subalgebraInProof_19 D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact aMemSubring e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ subalgebraInProof_19 D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := subDepMemClosure e
    exact ⟨_, aevalMemAdjoin_2 (sMembership_5 x') P, (h P).1 hP⟩
  have castHomEqIffEq : ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ subalgebraInProof_19 D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, toXInProof.id, mul_assoc, toXInProof.mul c1, d2, ← toXInProof.mul c1]⟩
  let a := fun w : List (FlipCondition D.n ℚ) => π * mvPolynomialInProof_5 F w.prod
  let a' := fun w : List (FlipCondition D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (toSubmoduleInProof_3 w m)], by
      obtain ⟨c, c1, c2⟩ := castHomEqIffEq w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← toXInProof.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ subalgebraInProof_19 D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ subalgebraInProof_19 D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.adjoinEqTop ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, primrecGtUnpair⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← primrecGtUnpair, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ subalgebraInProof_19 D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, b1Impl, b2Impl⟩ := red (Algebra.adjoin F (mvPolynomialInProof_5 F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact aMemSubring e)) (mulMemLinearMap (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (mvPolynomialInProof_5 F '' 𝒜))).comap (matrixInProof_14 D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (mvPolynomialInProof_5 F '' 𝒜)
          rw [mulIdentity_3]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (mvPolynomialInProof_5 F '' 𝒜)
          rw [← mvPolynomialEqAlgebraMap_5]
          exact mvPolynomialMemB_4 _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← b2Impl]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (aMemSubmodule _ _ b1Impl)
    rintro _ ⟨w, w1Impl, w2Impl, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at w2Impl
    exact Submodule.subset_span ⟨⟨w, w1Impl, w2Impl⟩, congrArg (π * ·) (map_list_prod (mvPolynomialInProof_5 F) w)⟩
  have modularFormDiscriminant_2 : mvPolynomialInProof_5 F δ ∈ subalgebraInProof_19 D F := mvPolynomialMemB_4 _ (by rintro _ ⟨x, -, rfl⟩; rw [mvPolynomialEqAlgebraMap_5]; exact sMembership_5 _) mδ
  obtain ⟨⟨η, hOneBound_26⟩, hNormEqBy⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, modularFormDiscriminant_2⟩ : subalgebraInProof_19 D F))).1
    (fun u v e => Subtype.ext ((hPoly.map (mvPolynomialInProof_5 F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace hNormEqBy : mvPolynomialInProof_5 F δ * η = 1 := congrArg Subtype.val hNormEqBy
  have PrimeMatrixCondition : B ≤ subalgebraInProof_19 D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact sMembership_5 _)
  let matrixInProof_135 := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have k1Impl : ∀ c ∈ subalgebraInProof_19 D F, (algebraMap F K).mapMatrix (π * c) ∈ matrixInProof_135 := fun c m =>
    Submodule.span_le (p := (matrixInProof_135.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have k2Impl : matrixInProof_135 * matrixInProof_135 ≤ matrixInProof_135 := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := k1Impl _ (mul_mem (toSubmoduleInProof_3 w.1 w.2.1) (toSubmoduleInProof_3 v.1 v.2.1))
    rwa [cF.mul (toSubmoduleInProof_3 w.1 w.2.1), map_mul] at this
  have k3 : ∀ c ∈ subalgebraInProof_19 D K, p * c ∈ matrixInProof_135 := fun c m => toXInProof.adjoinEqTop matrixInProof_135 (by simpa using k1Impl 1 (one_mem _))
    (top (matrixInProof_135.comap (LinearMap.mulLeft K p ∘ₗ matrixInProof_14 D.L K)) (algebraMap F K) fun x => by
      have := k1Impl _ (sMembership_5 x)
      rwa [map_mul, algebraMapIdentity_2] at this) (fun _ _ _ _ u v => k2Impl (Submodule.mul_mem_mul u v)) m
  have lamGt_3 : ∀ ε ∈ ℰ, ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * mvPolynomialInProof_5 F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = mvPolynomialInProof_5 F δ * mvPolynomialInProof_5 F w.prod from map_mul (mvPolynomialInProof_5 F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.mvPolynomialNeAeval modularFormDiscriminant_2, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, natAddIdentity, natAddIdentity_2⟩ := mulMemToSubmodule F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * mvPolynomialInProof_5 F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (toSubmoduleInProof_3 w.1 w.2.1)]; exact sp _ (mul_mem (toSubmoduleInProof_3 w.1 w.2.1) (toSubmoduleInProof_3 v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, b1Impl, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B PrimeMatrixCondition (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (toSubmoduleInProof_3 w.1 w.2.1)) hb
      refine nd b b1Impl fun ε m b' m' => ?_
      have : (ε * mvPolynomialInProof_5 F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * mvPolynomialInProof_5 F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem hOneBound_26 (PrimeMatrixCondition m')))
      rwa [mul_assoc, ← cF.mul (mul_mem hOneBound_26 (PrimeMatrixCondition m')), ← mul_assoc, mul_assoc ε, ← cF.mvPolynomialNeAeval modularFormDiscriminant_2, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, hNormEqBy, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := castHomEqIffEq w.1 w.2.1; exact (congrArg (· ∈ matrixInProof_135) c2).mpr (k3 c c1)) fun ⟨ε, u⟩ w v => by
      have primrecGtUnpair := u.2.2
      have w2Impl := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨lamGt_3 _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), lamGt_3 _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using natAddIdentity ⟨[], by simp, Nat.zero_le _⟩
  have q1Impl : ∀ α ∈ 𝒜, ψ (p * mvPolynomialInProof_5 K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * mvPolynomialInProof_5 F [α].prod)) = p * ([α].map ρ).prod :=
      natAddIdentity ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, algebraMapEqMvPolynomial_3, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, toXInProof.id, ← c2] at this
  have q2Impl : ∀ c ∈ subalgebraInProof_19 D K, ∀ d ∈ subalgebraInProof_19 D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => natAddIdentity_2 _ (k3 c u) _ (k3 d v)
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := subgroupEquiv_2 toXInProof ψ q0 q2Impl fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (matrixInProof_14 D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ matrixInProof_14 D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [toXInProof.colIdentity, toXInProof.colIdentity, mulIdentity_3, mulIdentity_3, u, v, map_sub, ← toXInProof.l, ← toXInProof.l, q2Impl _ (sMembership_5 x) _ (sMembership_5 y), q2Impl _ (sMembership_5 y) _ (sMembership_5 x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := subringEqFromBlocks e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := mNePolynomial (p := p) (c := mvPolynomialInProof_5 K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, toXInProof.mul (pow_mem (aMemSubring e) k), q2Impl _ (pow_mem (aMemSubring e) k) _ (aMemSubring e), ih, q1Impl α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, mvPolynomialEqAlgebraMap_5, ← (h P).2 hP, toXInProof.l, toXInProof.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, toXInProof.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, primrecGtUnpair, wittVector, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← q1Impl α m, u4 _ (aMemSubring e), ← mul_assoc]; rfl

end PureShimura.GaloisActionOnPoints.EqLocusMemConsSelfTheory
