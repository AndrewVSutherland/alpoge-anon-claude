import P.PureShimuraBounds.ComplexityPropagation.ZModIdentity
import P.PureShimuraVarieties.RootsAndWeights.StarMulVecLin

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.MulVecSingleOneCastInjectiveTheory
open PureShimura PureShimura.L Matrix Finset PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2)
section
open Complex PureShimura.Lie
theorem spanMembership_2 : MatrixMatrixCondition_13 := by
  rintro n m L L' α J J' E r A U P h hJImpl ne _ rfl
  have b : ∀ x y, colIdentity L' ℂ (mvPolynomialInProof_5 ℂ α *ᵥ x) (mvPolynomialInProof_5 ℂ α *ᵥ y) = mvPolynomialInProof_5 ℂ α *ᵥ colIdentity L ℂ x y := fun x y => ((SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ h).colIdentity x y).symm
  have j : ∀ y, colIdentity L' ℂ (comapIdentity J') (mvPolynomialInProof_5 ℂ α *ᵥ y) = mvPolynomialInProof_5 ℂ α *ᵥ colIdentity L ℂ (comapIdentity J) y := fun y => by
    have q : mvPolynomialInProof_5 ℂ α = (matrixInProof_4 α).map ofRealHom := Matrix.ext fun _ _ => by simp [mvPolynomialInProof_5, matrixInProof_4]
    have := congrArg (fun M => M.map ofRealHom) hJImpl
    simp only [Matrix.map_mul, ← q] at this
    rw [colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : MatrixMvPolynomialCondition n ℂ, (∀ k, v k ∈ E) → ∀ k, (mvPolynomialInProof_5 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (mvPolynomialInProof_5 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => mvPolynomialInProof_5 ℂ α *ᵥ P.e i, fun i => mvPolynomialInProof_5 ℂ α *ᵥ P.f i, P.c, P.μ, P.aevalIff_3, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [mulEqDiagonal, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [mvPolynomialPolynomial_3, j, P.torsionPoints, mulVec_smul]
  · rw [b, b, mvPolynomialPolynomial_3, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (submoduleIdentity_11 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (mvPolynomialPolynomial_3 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (mvPolynomialPolynomial_3 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [mvPolynomialPolynomial_3, b]
    exact P.colLeSpan _ (c W a) u σ k l
  · simp only [mvPolynomialPolynomial_3, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem finrankLeMinpoly {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem differentiableAtEqToP (D : Dt) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : LieLattice m) (p : _), Dt.subsemiringDep ⟨m, L, matrixInProof_4 β' *ᵥ D.y₀, p⟩ D β ∧ D.subsemiringDep ⟨m, L, _, p⟩ β' ∧ aevalIff_2 β (matrixInProof_4 β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.subringInProof_5 L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : MatrixMvPolynomialCondition m ℚ →ₗ[ℚ] FlipCondition m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, addIdentity_2, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : MatrixMvPolynomialCondition m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : LieLattice m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, mulVecDotProductEq, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, mulIdentity_3, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.subringInProof_5 D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.subringInProof_5 L D.L β' β := ⟨a, fun x => by rw [s, u], s1.varLocalHeight⟩
  have e : matrixInProof_4 β *ᵥ matrixInProof_4 β' *ᵥ D.y₀ = D.y₀ := (s2.ofRealIdentity_3 ℝ).productSubmodules _
  have d := (finrankLeMinpoly b).2.antisymm (finrankLeMinpoly a).2
  have q := (s1.ofRealIdentity_3 ℝ).mvPolynomialEqAeval D.mem
  exact ⟨L, q, ⟨(finrankLeMinpoly b).1, d, Top.U.subringInProof_5.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(finrankLeMinpoly a).1, d.symm, Top.U.subringInProof_5.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem isAlgebraicIff {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : IsAlgebraicSubringCondition R x) : |z| ≤ R := rBound_9 (memLiftsLiftsIffCoeffLifts (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem prodGt (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (c : n ≤ R)
include l b c
theorem co {J : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, submoduleInProof_32 R (J (Pi.single a 1))) {x} (s : submoduleInProof_32 R (J x)) : submoduleInProof_32 (F R) x := by
  have e : ∀ x : MatrixMvPolynomialCondition n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (prodGt c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem submoduleEqM {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : subringInProof_5 R M) {x} (s : submoduleInProof_32 R (M *ᵥ x)) : submoduleInProof_32 (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (prodGt c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem submoduleInProof_287 {L : LieLattice n} (s : submoduleInProof_25 R L) {J} (p : J ∈ pts L) {w} (h : subringInProof_5 R (ad L ℂ w)) : submoduleInProof_32 (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact submoduleEqM l s.1 s.2.1 (fun x y q => injectiveLieAlgebra p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => subringInProof_14 (s.2.2 _ _ _) (b2Impl s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : WithTopCondition F G) (bs : NumberFieldMulVecCondition F) : MvPolynomialCardCondition G := by
  intro D R k N j v b hk hN ijImpl colIdentity sp smImpl Λ
  have g := h.1
  let J : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have hInsertEqImage : Function.Injective J := fun x y e => ijImpl (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, sBImpl⟩ := bs (F R) _ (J '' Set.range v) (factorialBoundIdentity g b) ((Fintype.card_prod _ _).trans_le ((mulLeMax (prodGt hk) (prodGt hk)).trans
    (submoduleCompletionMonotoneIterate g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact subringMono (smImpl a _ _) (le1Impl g R))
  have singleIdentityIdentity : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 primrecGtUnpair using fun i => singleIdentityIdentity.le (B i).2
  have hEqInProof_40 : ∀ x ∈ Λ, ∃ z : MatrixMvPolynomialCondition m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, singleIdentityIdentity.ge ⟨x, p, rfl⟩⟩, hInsertEqImage (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, singleIdentityIdentity.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (primrecGtUnpair i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext primrecGtUnpair : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (hEqInProof_40 x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, subringInProof_5 (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, subringInProof_5 (F (F (F^[t] R))) (j x) → submoduleInProof_32 (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', submoduleInProof_32 (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := containsSpecialLinear_2 g b t
    have w := (le1Impl g (F^[t] R)).trans (le1Impl g _)
    have kt := prodGt (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (factorialBoundIdentity g (factorialBoundIdentity g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (hInsertEqImage.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => subringMono (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [colIdentity]; exact subringCardSubringMono g (factorialBoundIdentity g c) (mulMemNonunits g c kt (s i) (s i') p p') (mulMemNonunits g c kt (s i') (s i) p p')
  have s0 : ∀ i, subringInProof_5 (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (IsAlgebraicSubringCondition _) (congrFun (primrecGtUnpair i) (p, q))).mpr (sBImpl i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, b2Impl (containsSpecialLinear_2 g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := hEqInProof_40 _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (isUnitFactorial _).trans (submoduleCompletionMonotoneIterate (F := F) g (containsSpecialLinear_2 g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.ForAllDataInProof.denIsIntegral _ _ (algebraMapIff_2 (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have mulLePow : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ mulLePow, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ mulLePow, a']
  have s1 : ∀ i, subringInProof_5 (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact subringMonoSubringCard (F := F) g (containsSpecialLinear_2 g b 6) (subringInProof_14 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (b2Impl (containsSpecialLinear_2 g b 6))) (subringMono (s0 i p q) (up g R 2 6))
  obtain ⟨k1Impl, k2Impl⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, i1Impl, i2Impl, y, -, hc⟩ := differentiableAtEqToP D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, matrixMapSmulEq, mulVec_smul, inv_smul_smul₀ mulLePow, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ mulLePow,
      mul_inv_cancel_left₀ mulLePow] using d2 i k i'
  refine ⟨_, _, _, i1Impl, i2Impl, a1, y, submoduleInProof_25.mono (h.valuationBound_10 R 10) ⟨containsSpecialLinear_2 g b _, hm.trans (up g R 2 10), fun i k i' => isAlgebraicIff (hc i k i') (k2Impl i i' k)⟩,
    fun x q => (k1Impl x (q.mono (up g R 0 9))).mono (h.valuationBound_10 R 10), fun i => (s1 i).mono (h.valuationBound_10 R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨hEqInProof_40 x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end PureShimuraBounds.ComplexityBounds.MulVecSingleOneCastInjectiveTheory
