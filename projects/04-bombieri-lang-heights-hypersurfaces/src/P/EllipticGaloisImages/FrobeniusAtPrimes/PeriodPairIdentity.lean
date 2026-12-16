module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.XRepAlgebraMap
public import P.EllipticGaloisImages.TateParameters.JInvIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def mvPolynomialInProof_490 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem mvPolynomialIdentity_188 {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (mvPolynomialInProof_490 E z) = mvPolynomialInProof_490 E (fun a => f (z a)) := by
  simp [mvPolynomialInProof_490, map_prod, map_sub, map_sum, map_mul]

private theorem oneBound_204 {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((mvPolynomialInProof_490 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (mvPolynomialInProof_490 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, mvPolynomialInProof_490, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (mvPolynomialInProof_490 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(mvPolynomialInProof_490 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have hmonImpl : (MvPolynomial.aeval s (mvPolynomialInProof_490 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmonImpl
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem subLtOne_4 {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((mvPolynomialInProof_490 E x).coeff m - (mvPolynomialInProof_490 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (mvPolynomialInProof_490 E x') = MvPolynomial.map r (mvPolynomialInProof_490 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvPolynomialIdentity_188 O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvPolynomialIdentity_188 O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (mvPolynomialInProof_490 E x')) = 0 := by
    rw [mvPolynomialIdentity_188, mvPolynomialInProof_490, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, mvPolynomialIdentity_188, mvPolynomialInProof_490, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def mulActionZMod_3 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem zModNeZero_10 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def periodPair_17 (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else corollariesInProof_2 b.1 p * periodPair_2 b.1 p b.2 τ

private theorem subringMembership_64 (hE : PrimeZModCondition) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧ MDiffHasSumCondition p p (periodPair_17 p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : periodPair_17 p b = fun _ => 0 := funext fun τ => by simp [periodPair_17, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : periodPair_17 p b = fun τ => (corollariesInProof_2 b.1 p : ℂ) * periodPair_2 b.1 p b.2 τ :=
      funext fun τ => by simp [periodPair_17, h]
    rwa [hf']

private theorem zModEqPeriodPair (hL : PrimeZModCondition_2) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    periodPair_17 p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = periodPair_17 p b τ := by
  by_cases h : b.2 = 0
  · simp [periodPair_17, h]
  · simp only [periodPair_17, h, zModNeZero_10 g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem subschemeEqX {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    {c : ℂ} (hc : c ∈ subringInProof_6 p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have oneLeExpExp : zModStdAddChar p ^ p = 1 := by
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hPowEqPolynomial_2 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, oneLeExpExp, map_one])
  have hzvImpl : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, hPowEqPolynomial_2, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, hzvImpl, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem supportEqPolynomial {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    (c : Polynomial (subringInProof_6 p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (subringInProof_6 p).subtype (ιM t) c := by
  choose d hd1Impl hd2Impl using fun i => subschemeEqX v ιM p hζ (c.coeff i).2
  refine ⟨d, hd1Impl, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hd2Impl]
  rfl

private theorem sumLeOne {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem sumLtOne_3 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem periodPairIdentity_4 (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, CorollariesCondition_2 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (algebraMapInProof_164 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    (hcmImpl : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → NullCondition A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (hjqImpl : q.valuation K (jInv W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀) (j₀ : M) (hMulLeAdd : ιM j₀ = modularFormDiscriminant τ₀)
    (aevalInProof_80 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = corollariesInProof_2 k p * periodPair_2 k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (xRepAlgebraMap k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, complexInProof_17, -⟩ := id hτ
  set V := w'.valuation M
  set fromBlocksInProof_2 := algebraMap L M (algebraMap K L (jInv W)) with fromBlocksAlgebraMap
  have hMapNeZeroDistinct : ιM fromBlocksInProof_2 = modularFormDiscriminant τ := by
    have h1 : ιM fromBlocksInProof_2 = ι (algebraMap K L (jInv W)) := RingHom.congr_fun algebraMapInProof_164 _
    have hValueNeZero_15 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, jInvIdentity hT.periodPair_7 _ hValueNeZero_15 Λ hΛ τ complexInProof_17]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hValuationEqBy_3 : V fromBlocksInProof_2 ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [fromBlocksAlgebraMap, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' hjqImpl _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = fromBlocksInProof_2 - (fromBlocksInProof_2 - j₀) by ring]
    exact V.map_sub_le hValuationEqBy_3 aevalInProof_80.le
  let _ := mulActionZMod_3 p
  obtain ⟨H, hH⟩ := hT.symmetric (subringInProof_6 p) (Fin 3 × (Fin 2 → ZMod p)) p p (periodPair_17 p)
    (Fact.out : p.Prime).pos (subringMembership_64 hT.symmetricInProof_2 p)
    (fun g b τ => zModEqPeriodPair hT.symmetricInProof p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with hBallIdentity_2
  have hMemFilterIdentity_3 : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let nodeInProof : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (xRepAlgebraMap b.1 p W (e b.2))
  have hxv : ∀ b, ιM (nodeInProof b) = periodPair_17 p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [nodeInProof, periodPair_17, h]
    · simp only [nodeInProof, periodPair_17, h, ite_false]
      rw [← periodPairIdentity_3 ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun algebraMapInProof_164 _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = periodPair_17 p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [periodPair_17, h]⟩
    · obtain ⟨y, hy⟩ := hcmImpl τ₀ A hA hArithmeticActionMemA b.1 b.2 h
      exact ⟨y, by simp [periodPair_17, h, hy]⟩
  choose eisensteinSeriesUpperHalfPlane hyv using hy
  have hAlgebraMapIdentity_46 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = periodPair_17 p b t) →
      MvPolynomial.map ιM (mvPolynomialInProof_490 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant t)) H := by
    intro z t hz
    rw [mvPolynomialIdentity_188]
    simp only [hz, mvPolynomialInProof_490]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (mvPolynomialInProof_490 E nodeInProof).coeff m = ∑ i ∈ (H.coeff m).support, d i * fromBlocksInProof_2 ^ i ∧
      (mvPolynomialInProof_490 E eisensteinSeriesUpperHalfPlane).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := supportEqPolynomial V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, hMapNeZeroDistinct, ← MvPolynomial.coeff_map, hAlgebraMapIdentity_46 nodeInProof τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, hMulLeAdd, ← MvPolynomial.coeff_map, hAlgebraMapIdentity_46 eisensteinSeriesUpperHalfPlane τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have isIntegralInProof_186 := oneBound_204 V E hMemFilterIdentity_3 nodeInProof fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact sumLeOne V _ d hd hValuationEqBy_3
  have hIsIntegralIdentity_2 := oneBound_204 V E hMemFilterIdentity_3 eisensteinSeriesUpperHalfPlane fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact sumLeOne V _ d hd hj0
  obtain ⟨σ, hσ, hNode_4⟩ := subLtOne_4 V E hMemFilterIdentity_3 nodeInProof eisensteinSeriesUpperHalfPlane isIntegralInProof_186 hIsIntegralIdentity_2 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact sumLtOne_3 V _ d hd hValuationEqBy_3 hj0 aevalInProof_80
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v hvImpl => ⟨eisensteinSeriesUpperHalfPlane (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← zModEqPeriodPair hT.symmetricInProof p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [periodPair_17, hvImpl]
  · simpa [nodeInProof, hvImpl] using hNode_4 (k, v)

end Corollaries
