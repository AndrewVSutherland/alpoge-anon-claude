import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.IntegralShimuraModels.HeckeFrobenius.NMembership
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
import P.PureShimuraVarieties.GaloisActionOnPoints.AdjoinRootCharpoly
import P.PureShimuraVarieties.GaloisActionOnPoints.Shift
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.PdMultipleMemSpanOfMemLocalizationTheory
open Matrix PureShimura.L PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank mvPolynomialInProof_3)

section
variable {n : ℕ} {L : LieLattice n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev AlgebraicClosureMvPolynomialCarrier : FlipCondition n ℤ →+* FlipCondition n R := (Int.castRingHom R).mapMatrix
theorem singleEqCastRingHom (i : Fin n) : ad L R (Pi.single i 1) = AlgebraicClosureMvPolynomialCarrier R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem algebraMapIdentity_2 (f : R →+* R') (a : MatrixMvPolynomialCondition n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity_23 (f : R →+* R') (A : FlipCondition n ℤ) : f.mapMatrix (AlgebraicClosureMvPolynomialCarrier R A) = AlgebraicClosureMvPolynomialCarrier R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem injectiveInProof_154 [CharZero R] : Function.Injective (AlgebraicClosureMvPolynomialCarrier R : FlipCondition n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem subEqZeroMapSubEq_4 {N : ℕ} {A B : FlipCondition n ℤ} (h : (N : R) = 0) (c : expSym N A B) : AlgebraicClosureMvPolynomialCarrier R A = AlgebraicClosureMvPolynomialCarrier R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem subringExtEqCastHom {x : MatrixMvPolynomialCondition n R} (h : ad L R x = 0) : (isKillingDistinct L ℤ).det • x = 0 := by
  have k : isKillingDistinct L R *ᵥ x = 0 := funext fun i => by
    have := traceIdentity (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (isKillingDistinct L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (isKillingDistinct L ℤ) : ((isKillingDistinct L ℤ).det : R) = (isKillingDistinct L R).det)]

theorem sMemEval {u u' Δ Δ' : FlipCondition n ℤ} {P : FlipCondition n R} {t c : ℤ} {S : Set (FlipCondition n ℤ)} (h1 : AlgebraicClosureMvPolynomialCarrier R (u * u') = AlgebraicClosureMvPolynomialCarrier R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, AlgebraicClosureMvPolynomialCarrier R (u * ad L ℤ a) = AlgebraicClosureMvPolynomialCarrier R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : AlgebraicClosureMvPolynomialCarrier R u * P = P * AlgebraicClosureMvPolynomialCarrier R u) (pd : AlgebraicClosureMvPolynomialCarrier R Δ * P = P * AlgebraicClosureMvPolynomialCarrier R Δ) (pd' : AlgebraicClosureMvPolynomialCarrier R Δ' * P = P * AlgebraicClosureMvPolynomialCarrier R Δ')
    (pc : ∀ i, AlgebraicClosureMvPolynomialCarrier R (L.c i) * P = P * AlgebraicClosureMvPolynomialCarrier R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ AlgebraicClosureMvPolynomialCarrier R g * P = AlgebraicClosureMvPolynomialCarrier R 1 * P ∧ Δ' * d' = d * Δ' ∧ AlgebraicClosureMvPolynomialCarrier R (u * d) * P = AlgebraicClosureMvPolynomialCarrier R (d' * u) * P) :
    AlgebraicClosureMvPolynomialCarrier R ((c * t * t * (isKillingDistinct L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u * P = P * AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u * AlgebraicClosureMvPolynomialCarrier R G * P = AlgebraicClosureMvPolynomialCarrier R G * (AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (AlgebraicClosureMvPolynomialCarrier R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u * AlgebraicClosureMvPolynomialCarrier R d * a + AlgebraicClosureMvPolynomialCarrier R Δ' * e + b * (AlgebraicClosureMvPolynomialCarrier R u * P) + AlgebraicClosureMvPolynomialCarrier R d * w -
        AlgebraicClosureMvPolynomialCarrier R d * a * (AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u) - AlgebraicClosureMvPolynomialCarrier R d * AlgebraicClosureMvPolynomialCarrier R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [mulVecDotProductEq, mulVec_mulVec, pa, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (AlgebraicClosureMvPolynomialCarrier R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : AlgebraicClosureMvPolynomialCarrier R u * P * AlgebraicClosureMvPolynomialCarrier R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : AlgebraicClosureMvPolynomialCarrier R (t • u - Δ) * P = P * AlgebraicClosureMvPolynomialCarrier R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (AlgebraicClosureMvPolynomialCarrier R) (hd (Pi.single i 1))
  rw [singleEqCastRingHom, show AlgebraicClosureMvPolynomialCarrier ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • AlgebraicClosureMvPolynomialCarrier R (ad L ℤ (u *ᵥ Pi.single i 1)) - AlgebraicClosureMvPolynomialCarrier R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize AlgebraicClosureMvPolynomialCarrier R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize AlgebraicClosureMvPolynomialCarrier R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (AlgebraicClosureMvPolynomialCarrier R Δ * a * AlgebraicClosureMvPolynomialCarrier R u') - (c * t) • (h2 * (AlgebraicClosureMvPolynomialCarrier R u * AlgebraicClosureMvPolynomialCarrier R (L.c i) * P * AlgebraicClosureMvPolynomialCarrier R u')) -
      (c * t * t * t) • (b * (P * AlgebraicClosureMvPolynomialCarrier R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (AlgebraicClosureMvPolynomialCarrier R Δ' * AlgebraicClosureMvPolynomialCarrier R u * P * AlgebraicClosureMvPolynomialCarrier R u')) +
      c • (A₂ * h2 * (AlgebraicClosureMvPolynomialCarrier R u * P * AlgebraicClosureMvPolynomialCarrier R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← matrixMapSmulEq, ← subIdentity, ← smul_mulVec, ← sub_mulVec, algebraMapIdentity_2, ← pb, matrixIdentity_13, ← map_zsmul] at g
  have := congrFun (subringExtEqCastHom g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : FlipCondition n R) :
    P ∈ Submodule.span R (AlgebraicClosureMvPolynomialCarrier R '' {z | ∀ C, AlgebraicClosureMvPolynomialCarrier R C * P = P * AlgebraicClosureMvPolynomialCarrier R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • AlgebraicClosureMvPolynomialCarrier R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • AlgebraicClosureMvPolynomialCarrier R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (AlgebraicClosureMvPolynomialCarrier R '' {z | ∀ C, AlgebraicClosureMvPolynomialCarrier R C * P = P * AlgebraicClosureMvPolynomialCarrier R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : Dt}
theorem aevalEqSpan (topSubmodule : ValuationPrimesSubmoduleCondition) {M e : ℕ} (M0 : 0 < M) (M3Impl : 3 ∣ M) (e0 : 0 < e) (t : D.valuationPrimes ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.subMembership M, G = (γ ^ e).1} := by
  let ι : FlipCondition D.n ℤ →ₗ[ℤ] FlipCondition D.n ℚ := (AlgebraicClosureMvPolynomialCarrier ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.subMembership M, G = (γ ^ e).1}) := fun i => by
    have := topSubmodule D M M0 M3Impl t (Pi.single i 1)
    rw [singleEqCastRingHom] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 M3Impl).trans ((((canonicalHeights D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (AlgebraicClosureMvPolynomialCarrier ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← injectiveInProof_154 (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem matrixInProof_12 {n : ℕ} (A : FlipCondition n ℝ) (x : MatrixMvPolynomialCondition n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem continuousLinearMapProj (D : Dt) : ∃ (m : ℤ) (P : FlipCondition D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.ofRealIdentity_2 y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, AlgebraicClosureMvPolynomialCarrier ℂ (ad D.L ℤ a) * P = P * AlgebraicClosureMvPolynomialCarrier ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : FlipCondition D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → AlgebraicClosureMvPolynomialCarrier ℚ B = t • β → AlgebraicClosureMvPolynomialCarrier ℂ B * P = P * AlgebraicClosureMvPolynomialCarrier ℂ B := by
  obtain ⟨e, h⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  have c : ∀ y, D.ofRealIdentity_2 y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (algebraMapIdentity_2 Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.vanishingIdealIff h GaloisActionOnPoints.MemIInfFiniteTendstoIInfTheory.isOpenMemTarget a.1 a.2)).exists_integral_multiple
  have k : ∀ B, AlgebraicClosureMvPolynomialCarrier ℝ B * e = e * AlgebraicClosureMvPolynomialCarrier ℝ B → AlgebraicClosureMvPolynomialCarrier ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * AlgebraicClosureMvPolynomialCarrier ℂ B := fun B b => by
    rw [← mapMatrixIdentity_23 Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : FlipCondition D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, matrixInProof_12] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (matrixInProof_12 e x).2 ⟨GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [algebraMapIdentity_2]; exact GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealIdentity_6 h _
  · rw [← mapMatrixIdentity_23 (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.aevalMemSubmodule h (g := matrixInProof_4 β) ⟨⟨isUnit_det_of_right_inverse (B := matrixInProof_4 β') (by rw [← mulIdentity_4, i, matrixEqOne]), matrixIdentity_14 b⟩, b.2⟩)

theorem existsDetNatAbs {d : ℕ} {δ : FlipCondition D.n ℚ} (h : DenEqvCondition D D d δ) : ∃ Δ Δ' : FlipCondition D.n ℤ, AlgebraicClosureMvPolynomialCarrier ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', AlgebraicClosureMvPolynomialCarrier ℚ g' * δ = δ * AlgebraicClosureMvPolynomialCarrier ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ AlgebraicClosureMvPolynomialCarrier ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : FlipCondition D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, AlgebraicClosureMvPolynomialCarrier ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, injectiveInProof_154 (R := ℚ) ?_, fun x => injectiveInProof_154 (R := ℚ) ?_, fun g g' s => injectiveInProof_154 (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = AlgebraicClosureMvPolynomialCarrier ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, matrixIdentity_13 (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, matrixIdentity_13]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (AlgebraicClosureMvPolynomialCarrier ℚ g'), ← i', ← mul_assoc (AlgebraicClosureMvPolynomialCarrier ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem natDegreeBound {p : ℕ} (v : valuationSubringInProof p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, distLeAdd.T.valuationEqOne_31 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem commuteInProof_4 (topSubmodule : ValuationPrimesSubmoduleCondition) : SubringValuationPrimesCondition := by
  intro D M e M0 M3Impl e0 tiImpl
  obtain ⟨c, c0, hs⟩ := aevalEqSpan topSubmodule M0 M3Impl e0 tiImpl
  have mvPolynomialInProof : (isKillingDistinct D.L ℤ).det ≠ 0 := fun z => detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (isKillingDistinct D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 mvPolynomialInProof), fun p v a N₁ i δ u u' hp matrixInProof_52 H _ _ wf cenImpl => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, equivPerm, β, b, i1Impl, i2Impl, f'⟩ := existsDetNatAbs H
  have dg : ∀ d γ : memPts D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N inlInr_2 cjImpl => ?_, fun cjImpl j x xV algebraMapRatFunc l => ?_⟩
  · have submoduleMatrix : N₁ ≠ 0 := fun z => mul_ne_zero c0 mvPolynomialInProof (Int.natAbs_eq_zero.1 (by rw [matrixInProof_52, z, mul_zero]))
    have K0 := mul_pos inlInr_2 (Nat.pos_of_ne_zero submoduleMatrix)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := sMemEval (P := (1 : FlipCondition D.n (ZMod K))) (subEqZeroMapSubEq_4 z (wf.inv _ K0).2) h2 (fun x => subEqZeroMapSubEq_4 z (wf.colIdentity _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := cjImpl γ g
        refine ⟨d, d', _, dg d _, by rw [subEqZeroMapSubEq_4 z (((canonicalHeights D _).1 _).1 m.1).2], equivPerm _ _ s, congrArg (· * 1) (subEqZeroMapSubEq_4 (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := injectiveInProof_154 (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have y1Impl : c * (isKillingDistinct D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [matrixInProof_52]; simp)
      obtain ⟨o, y1Impl⟩ := y1Impl
      obtain ⟨o', y⟩ := y
      obtain ⟨finiteIndexInProof_20, y2⟩ := (wf.zModIdentity N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * finiteIndexInProof_20, mul_left_cancel₀ (Int.natCast_ne_zero.2 submoduleMatrix) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * y1Impl + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := continuousLinearMapProj D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) mvPolynomialInProof) t0) m0
  obtain ⟨s, mvPolynomialInProof_9⟩ := natDegreeBound v hp C0
  choose P₀ ePImpl using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((q1Impl r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : FlipCondition D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext ePImpl⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have J0Impl := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have existsEqNegOfNatSmul : ∀ B, AlgebraicClosureMvPolynomialCarrier _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (AlgebraicClosureMvPolynomialCarrier ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← mapMatrixIdentity_23 q, ← map_mul, ← mapMatrixIdentity_23 v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, subalgebraMvPolynomial v D (j + s) (AlgebraicClosureMvPolynomialCarrier ℚ A) (AlgebraicClosureMvPolynomialCarrier ℚ B) → AlgebraicClosureMvPolynomialCarrier _ A * q.mapMatrix P = AlgebraicClosureMvPolynomialCarrier _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, existsEqNegOfNatSmul]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (q2Impl y hy) k r') r
    rwa [← map_sub, show idealEqFinrank (AlgebraicClosureMvPolynomialCarrier ℚ (A - B)) = AlgebraicClosureMvPolynomialCarrier ℂ (A - B) from mapMatrixIdentity_23 (Rat.castHom ℂ) _] at this
  have up : ∀ B, AlgebraicClosureMvPolynomialCarrier ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * AlgebraicClosureMvPolynomialCarrier ℂ B → AlgebraicClosureMvPolynomialCarrier _ B * P = P * AlgebraicClosureMvPolynomialCarrier _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, mapMatrixIdentity_23])
  have totalDegreeIffEval : ∀ B, AlgebraicClosureMvPolynomialCarrier ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * AlgebraicClosureMvPolynomialCarrier ℂ B → AlgebraicClosureMvPolynomialCarrier _ B * q.mapMatrix P = q.mapMatrix P * AlgebraicClosureMvPolynomialCarrier _ B :=
    fun B h => by rw [← mapMatrixIdentity_23 q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (AlgebraicClosureMvPolynomialCarrier v.V '' {z | ∀ C, AlgebraicClosureMvPolynomialCarrier v.V C * P = P * AlgebraicClosureMvPolynomialCarrier v.V C → C * z = z * C}),
      AlgebraicClosureMvPolynomialCarrier _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * AlgebraicClosureMvPolynomialCarrier _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [mapMatrixIdentity_23, ← map_mul, ← map_mul, subEqZeroMapSubEq_4 z (cenImpl Z (fun x => (h _ (up _ (q4Impl x))).symm) _ J0Impl)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (existsEqNegOfNatSmul _).1 (sMemEval (subEqZeroMapSubEq_4 z (wf.inv _ J0Impl).2) h2 (fun x => subEqZeroMapSubEq_4 z (wf.colIdentity _ J0Impl x).1) hd (pu _ (flat P)) (totalDegreeIffEval _ (q5 _ _ _ _ H.2.1 i2Impl f))
    (totalDegreeIffEval _ (q5 _ _ _ _ b i1Impl f')) (fun k => totalDegreeIffEval _ (by have := q4Impl (Pi.single k 1); rwa [singleEqCastRingHom] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := cjImpl (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), equivPerm _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w hComapSubmoduleIdentity vAddRingChar using this
  choose B eB using (wf.zModIdentity (p ^ j) _ J0Impl (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((AlgebraicClosureMvPolynomialCarrier ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (isKillingDistinct D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, vAddRingChar]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, q3Impl x algebraMapRatFunc, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← mapMatrixIdentity_23 (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (AlgebraicClosureMvPolynomialCarrier ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem mvPolynomialInProof_9 (sum_mem (t := Finset.univ) fun r _ => mul_mem (hComapSubmoduleIdentity r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show idealEqFinrank (δ - isAlgebraicIff (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - AlgebraicClosureMvPolynomialCarrier ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (mapMatrixIdentity_23 (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (isKillingDistinct D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((AlgebraicClosureMvPolynomialCarrier ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end PureShimura.HeckeFrobenius.PdMultipleMemSpanOfMemLocalizationTheory
