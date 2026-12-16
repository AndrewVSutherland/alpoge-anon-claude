import P.SpecialClosureComplexity.AdicGaloisRepresentations.Snd
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PolynomialIdentityLog
import P.PureShimuraVarieties.AdelicGaloisAction.TransposeMulEquivFun

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B Filter
open Algebra (adjoin)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open E (snocLast canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity (mvPolynomialXCharpoly MvPolynomialCardCondition_2 adjugateMatrix MvPolynomialCharZeroCondition Ext)
open AdicIndexBounds (matrixInProof_25 subIffIdeal)
open GaloisRepresentations (PrimeMatrixLimTopData matrixInProof_61 SubmoduleFiniteDimensionalCondition NumberFieldMatrixCondition PrimeMatrixCondition_6 NumberFieldMvPolynomialCondition_2 MatrixPrimeCondition MatrixIsIntegralCondition CenLieCondition SubalgebraPrimeCondition_3)
open InvariantKernel (matrixInProof_8)

theorem indexDistinct_6 (chartAtEqFderiv : SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) : ∃ c : ℕ, ∀ (k : snocLast) [FiniteDimensional ℚ k] (A : Subgroup (matrixInProof_61 k)) (τ : matrixInProof_61 k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → submoduleInProof_28 A → GaloisRepresentations.ValuationSubringIdealCondition r (matrixInProof_61 k) → PrimeAlgebraicNumbersCondition r A → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ∃ g ∈ A, ToMonoidHomUnderTheory.affineHeightIdeal v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := chartAtEqFderiv.imp fun c h k _ A τ r p₀ n tendstoGtAtTop ⟨k', _, o⟩ u u' => by
  have := existsNumberFieldFinrank k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (matrixInProof_61 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, matrixBound_23 le_sup_left m⟩, o _ (matrixBound_23 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendstoGtAtTop
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (fullCondition_65 k).1] using f⟩
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {R : PrimeMatrixLimTopData C k y} {σ : matrixInProof_61 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : matrixInProof_61 k) : ℕ := mvPolynomialXCharpoly ((R.ϱ l σ).map i)
theorem uniformPoints_5 (oneLtValuation : NumberFieldMvPolynomialCondition_2) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := powEqAdd_9 (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((isNonarchimedeanFactorial R l σ).1.1.map i.mapMatrix) ((oneLtValuation _).1 l i _ (primeAbel h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem semiconjByMatrix {W : FlipCondition D.n ℚ_[l]} {δ : FlipCondition D.n ℚ} {c e : ℕ} (p : W * canonicalHeights_3 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (matrixInProof_8 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← canonicalHeightsEqMatrix i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem elimCard_6 {W : FlipCondition D.n ℚ_[l]} {δ : FlipCondition D.n ℚ} {c e : ℕ} (u : adjugateMatrix D.L W) (p : W * canonicalHeights_3 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = mvPolynomialXCharpoly (matrixInProof_8 δ ^ (e * j)) := by
  have := addIdentity_499 (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (semiconjByMatrix i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem nlImpl (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem addBound_87 {u} (h : C.SrcTgtCoreConditionToRData σ.1 y y u) : subfieldInProof_3 u (R.ϱ l σ) := fun j a b => by
  simpa [canonicalHeights_3, isAlgebraicIff] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (logLeNatAbs : EncArrCondition) (P : valuationSubringInProof l)
include logLeNatAbs
theorem mBound_23 {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ canonicalHeights_2 C k y P, mvPolynomialXCharpoly (ad D.L ℂ b) ≤ m := fun b p => by
  refine (logLeNatAbs l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (matrixInProof_14 D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, matrixIff_2.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), nlImpl]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (addBound_87 (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.algebraMapIdentity_2 P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, nlImpl]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact matrixInProof_25.add (v := subIffIdeal q) (isNonarchimedeanFactorial R q _).2.1 (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.matrixInProof_212 AdicIndexBounds.matrixMatrix_2)
theorem canonicalHeightsPos (log : SpecialClosureComplexity.EncArrCondition) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ canonicalHeights_2 C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).1
  obtain ⟨g1, g2, -⟩ := logLeNatAbs l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (nlImpl (l := l) 2 ▸ primeAbel h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, matrixIff_2.1 (σ ^ m).2, mk⟩, addBound_87 mk, q, rfl⟩, ?_⟩
  rw [← AdicIndexBounds.NormNatCastEqOneIffPadicTheory.algebraMapIdentity_2]
  exact ⟨kMembership _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), kMembership _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {n p N N' j : ℕ} {θ : FlipCondition n ℚ} {Q : FlipCondition n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (matrixInProof_4 θ)ᵀ * Q * matrixInProof_4 θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : MvPolynomialIsHomogeneousCondition_2 (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ ValuationSubringIdealCondition b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : valuationSubringInProof l) (W : FlipCondition n ℚ_[l]), l ≠ p →
        IsUnit W → MvPolynomialCardCondition_2 1 W → MvPolynomialCardCondition_2 1 W⁻¹ → ∃ (T : FlipCondition n ℂ) (e : Fin n → FlipCondition n ℂ), matrixInProof_16 T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, DiagonalMvPolynomialCondition P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {matrixInProof_8 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have inlInr_2 : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  obtain ⟨s, s1, s2, s3Impl, s4Impl⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • matrixInProof_8 θ := Matrix.ext fun _ _ => by simp [matrixInProof_8]
  rw [t0] at s2
  have dg : matrixInProof_16 (((N * N' : ℕ) : ℂ) • matrixInProof_8 θ) := (matrixInProof_204 ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (matrixInProof_8 θ)
    ((aevalIdentity_47 (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).subringLinearMap (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := metricStrictBound (Q := N * N') (fun _ => LT.A.aIdentity_6 a2) s3Impl (by exact_mod_cast inlInr_2) (fun a m => ⟨s4Impl a m, by
    obtain ⟨v, o, e⟩ := specIffRange.1 ((s2 a).1 m)
    have := topEqAlg q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, b0Impl, b1Impl, fun a m => ⟨(s4Impl a m).tower_top.isAlgebraic, fun r O σ r1 r2 addBound zMod_4 => (b2Impl a m).elim fun c h =>
    existsMvPolynomialTotalDegree s4Impl m (s3Impl σ a m) h.1 h.2 O r1 r2 addBound (zMod_4 a (monicEqZero_2 O (s4Impl a m)) (s4Impl a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • matrixInProof_8 θ) ((W * canonicalHeights_3 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, canonicalHeightsEqMatrix]
    rfl
  have normIff : MvPolynomialCardCondition_2 1 (W * canonicalHeights_3 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • isAlgebraicIff A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact AdicIndexBounds.NormNatCastEqOneIffPadicTheory.matrixInProof_185 ((matrixInProof_25.mul (v := subIffIdeal l) w (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.matrixInProof_185 (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.matrixCast_5 (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * canonicalHeights_3 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc normIff
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (semiconjByPolynomial sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (polynomialIdentity_3 _ f μ v e).trans (by simp [h μ ((s2 μ).2 (specIffRange.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, e3Impl⟩ := proj _ cr s1
  refine ⟨_, e, matrixInProof_204 (minpolySeparable_3 (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, e3Impl P.O.toSubring b (fun a m => ⟨monicEqZero_2 _ (s4Impl a m),
      (b2Impl a m).imp fun _ h => ⟨monicEqZero_2 _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (normIff r t), fun χ => one_smul ℂ (e χ) ▸ e3Impl (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := nMemAdjoin (inv_smul_smul₀ c0 (matrixInProof_8 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • matrixInProof_8 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((semiconjByPolynomial sc f).eq.symm.trans h.eq)⟩
variable {S : EvenAevalIdentityValuationData} (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2)
include natDegreeBound ne oneLtValuation
theorem step1Impl (D : Dt) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.BaseBaseIsAlgebraicYData} {k y} (R : PrimeMatrixLimTopData C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (matrixInProof_61 k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := addBound_120 (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (natDegreeBound (Fin D.n) l d 1).imp fun c h C k y R i G p ixImpl => ?_
  obtain ⟨τ, u, v⟩ := existsBddAboveSSupMem (S := K R (l ^ 2)) (ev R i) (fun _ => spectrumLeN _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ixImpl τ
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ackBound_2, e0, ackBound_3, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => primeAbel (p g.2)) inferInstance
    (by simp) fun _ => ⟨q1Impl, ⟨_, w⟩, q2Impl⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, ackBound_3 _ trivial fun u v => (primeAbel b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ackBound_2)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (uniformPoints_5 i oneLtValuation u o).ge).trans (q3Impl ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (submoduleBound_3 : MatrixPrimeCondition) (x : Ext S)
include chartAtEqFderiv fullCondition_65 submoduleBound_3 x
theorem mBound_20 {D U₀ y k η m} (s : Top.SubmoduleForAllDataCondition D U₀) (hy : y ∈ submoduleInProof_2 U₀) (R : PrimeMatrixLimTopData (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).subalgebraInProof k y)
    (hh : (S.C D).DerivationMvPolynomialCondition k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, factorialBound⟩ := x.prodEqZero.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, prodEqZero⟩ := x.prodEqZero.2.1 D (topInProof_11 s) r₀ r2
  obtain ⟨_, valuationLtOne⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, tendstoGtAtTop, -, valuationLtOne⟩ := valuationLtOne y k η hi hh
  obtain ⟨_, st⟩ := step1Impl natDegreeBound ne oneLtValuation D l
  obtain ⟨_, pl⟩ := surjectiveIffValuation (chartAtEqFderiv x.ar.2.1) fullCondition_65
  have := hi.2.1
  have analyticAtInProof := (Fact.out : l.Prime).pos
  have o : submoduleInProof_28 (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (matrixInProof_61 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (matrixInProof_61 k)) := (submoduleInProof_221 R (by positivity)).degreeOfLeN
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, a4Impl, ackBound_2⟩ := st R κ _ (inf_le_left.trans (monotoneLe_2 (dvd_mul_right _ _))) (o.comapDistinct fullCondition_65)
  obtain ⟨k', _, o'⟩ := (o.degreeOfLeN (submoduleInProof_221 R (pow_pos analyticAtInProof j))).mono a4Impl
  obtain ⟨r', r1, u⟩ := matrixPos_5 fullCondition_65 (k ⊔ k')
  replace u := finiteDimensionalMatrix u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => matrixBound_23 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (matrixBound_23 le_sup_right (u q O σ a b c d))
  have p3Impl := cLtP w b3Impl ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, prodEqMul⟩ := mul_mem a1 (a2 b1Impl)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (by omega) mk).1 (monotoneLe_2 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (b4Impl ▸ matrixIff_2.1 prodEqMul _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (valuationLtOne p w (mt (fun d => (d.mul_right _).mul_left _) b3Impl) (b4Impl ▸ matrixIff_2.1 (g₁ * g).2)) (b4Impl ▸ mk)
  have t := submoduleBound_3 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W, -, w1Impl, -, submoduleExpSym, -⟩ := t l (by omega)
  obtain ⟨W', -, submoduleInProof_20, -, mvPolynomialEval, -⟩ := t 3 (by omega)
  refine (ackBound_2 g b1Impl τ hτ).trans ?_
  rw [← uniformPoints_5 κ oneLtValuation (monotoneLe_2 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 prodEqZero.frob.1) one_pos), elimCard_6 _ w1Impl submoduleExpSym, ← elimCard_6 i submoduleInProof_20 mvPolynomialEval]
  exact top _ (pow_mem (monotoneLe_2 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x in
theorem subMembershipLeAck (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (powMulPowLePowLeft (addLePow_6 x (addLePow_6 x (addLePow_6 x (powAddMulLeMul x (J.trans (powBoundInProof_41 x I)) d) (addLePow_6 x s (addLePow_6 x t (addLePow_6 x t' (u.trans (powBoundInProof_41 x K))))))
      (one_le_two.trans x')) x') c)
    powAddMulLeMul x p (B.trans (powMulPowLePowLeft (powAddMulLeMul x x' (powAddMulLeMul x (N.trans (powMulPowLePowLeft p c')) (N'.trans (powMulPowLePowLeft p c')))) n))⟩
theorem tor (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (log : SpecialClosureComplexity.EncArrCondition) (fullCondition_66 : CenLieCondition) (powMemIdeal : MatrixIsIntegralCondition) (mk : SubalgebraPrimeCondition_3) (logLeNatAbs : EncArrCondition) (mvPolynomialIffValuation : ValuationSubringComapCondition) (injectiveIdentity : CastGtCardCondition) (addBoundLieClosure_2 : CanonicalHeightsLieCondition S)
    (gen : SubfieldSubringCondition S) : TorsionPointsIsOfFinAddOrder S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, factorialBound⟩ := x.prodEqZero.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, prodEqZero⟩ := x.prodEqZero.2.1 D (topInProof_11 s) r₀ r2
  obtain ⟨c₀, auxTerm⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, valuationLtOne⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := powMemIdeal D
  obtain ⟨_, injectiveIdentity⟩ := injectiveIdentity D
  obtain ⟨a, st⟩ := step1Impl natDegreeBound ne oneLtValuation D 3
  obtain ⟨b, zMod_10⟩ := hasDerivAtEqEta x.prodEqZero.2.2.2.2.2 (topInProof_11 s)
  obtain ⟨cp, pl⟩ := indexDistinct_6 (chartAtEqFderiv x.ar.2.1) fullCondition_65
  obtain ⟨i⟩ := (mvPolynomialIffValuation 3).1
  have idealEqTop := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := existsNumberFieldFinrank F
  obtain ⟨r', r1, u'⟩ := matrixPos_5 fullCondition_65 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (subMembershipLeAck (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, kkImpl, hi, hh, derivationMvPolynomial⟩ := auxTerm y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have hValuePos_3 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) kkImpl
  generalize hX : finrank ℚ k + η + 2 = X at derivationMvPolynomial ⊢
  have x2Impl : 2 ≤ X := by linarith
  have powBoundInProof_2 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 hValuePos_3]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := zMod_10 R _ _ hi hh M0 powBoundInProof_2 ((powBoundInProof_41 x2Impl _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, tendstoGtAtTop, addBound, valuationLtOne⟩ := valuationLtOne y k₀ _ hi hh
  have o : submoduleInProof_28 (K R (3 ^ 2 * r₀) ⊓ (matrixInProof_61 F).subgroupOf (matrixInProof_61 k₀)) := (submoduleInProof_221 R M0).degreeOfLeN ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, a4Impl, ackBound_2, ackBound_3⟩ := st R i.j _ (inf_le_left.trans (monotoneLe_2 (dvd_mul_right _ _))) (o.comapDistinct fullCondition_65)
  have mvPolynomialInProof := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, b1Impl, b2Impl, b3Impl, pointSubmoduleLePow, b4Impl, phiInProof⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.degreeOfLeN (submoduleInProof_221 R (pow_pos three_pos j))).mono ackBound_2) (finiteDimensionalMatrix (fullCondition_65 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ackBound_2 ⟨⟨monotoneLe_2 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        monotoneLe_2 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have p3Impl := cLtP w b3Impl ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, prodEqMul⟩ := mul_mem a1 (a2' b1Impl)
  replace ackBound_3 := ackBound_3 g b1Impl
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -, ce, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (by omega) mk).1 (monotoneLe_2 (dvd_mul_left _ _) m1))
    (by omega) (b4Impl ▸ matrixIff_2.1 prodEqMul _ idealEqTop) (valuationLtOne p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) b3Impl) (b4Impl ▸ matrixIff_2.1 σ.2)) (b4Impl ▸ mk)
  obtain ⟨θ, e1, e2, e3Impl, ⟨n, n1, j', n2Impl⟩, n', toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := ce x.ar.1
  obtain ⟨pairIdentity, -, g1, g2, ⟨_, -, continuousLinearMapInProof⟩, -⟩ := prodEqZero.frob
  have subringInProof_8 : matrixInProof_4 δ *ᵥ z = z := submoduleIff (W := (matrixInProof_4 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (g2 a h))) prodEqZero.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (matrixInProof_4 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (kMembership (Rat.castHom ℝ) e1) ((AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixInProof (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) subringInProof_8)).symm
  obtain ⟨sep, -⟩ := id z prodEqZero.tor.1.1 θ n n' (p ^ j') e3Impl.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((fullCondition_66 D).1 𝔱 δ (Submodule.ext fun b =>
      cenIff.trans (prodEqZero.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 continuousLinearMapInProof.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) n2Impl powBoundInProof_3 addLePow
  obtain ⟨β, 𝒮, hValuePos_27, hAevalEqDFunLike, hCardEqPolynomialIdentity, hCardEqPolynomialIdentity_2⟩ := small a2 w.hp.1 (yMemPts prodEqZero.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (matrixInProof_4 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixInProof (Rat.castHom ℝ) e3Impl.1).isKillingDistinct (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ n2Impl.2.1.isUnit.map _)))) sep n2Impl powBoundInProof_3 addLePow
  refine ⟨p, β, 𝒮, w.hp.1, pointSubmoduleLePow, hValuePos_27, ?_, hCardEqPolynomialIdentity, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at phiInProof
    refine h X _ _ _ _ _ _ _ _ _ _ x2Impl (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (addBound.trans (powMulPowLePowLeft powBoundInProof_2 c₁))
      (Real.log_le_self (by positivity)) phiInProof (by exact_mod_cast n1) (by exact_mod_cast toNNRealSubmodule) hAevalEqDFunLike
    exact_mod_cast a4Impl.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (indexDistinct R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (fullCondition_65 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := submoduleBound_3 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W, -, w1Impl, -, submoduleExpSym, -⟩ := t l lp
  obtain ⟨W', -, submoduleInProof_20, -, mvPolynomialEval, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6⟩ := hCardEqPolynomialIdentity_2 l P W lp w1Impl.1.1 w1Impl.2.1 w1Impl.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, q1Impl, q2Impl, q3Impl⟩ := canonicalHeightsPos logLeNatAbs P log h
  rw [← pow_mul, ← pow_mul] at q2Impl q3Impl
  replace q2Impl := nMemAdjoin (v6 _ (pow_mem (kMembership (Rat.castHom ℂ) e2) _) _ (semiconjByMatrix P.j submoduleExpSym (m * m'))) q2Impl
  have valuationBound := mBound_23 logLeNatAbs P (mBound_20 natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x s hy R i.j hi hh ackBound_3 l P.j)
  rw [← uniformPoints_5 i.j oneLtValuation (monotoneLe_2 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 pairIdentity) (mul_pos o o')), elimCard_6 _ submoduleInProof_20 mvPolynomialEval, ← elimCard_6 P.j w1Impl submoduleExpSym] at valuationBound
  rw [← (addBoundLieClosure_2 D y k₀ l P hi).2.2 k kkImpl inferInstance] at q1Impl valuationBound
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := injectiveIdentity y hi.1
  obtain ⟨hu, constantCoeffEqAdd, -⟩ := addBoundLieClosure_2 D y k l P hi'
  obtain ⟨k1Impl, k2Impl, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨divisorsInProof_3, z1Impl, z2Impl, powMemAddSubmonoid⟩ := xMemIntegralBound_3 hu constantCoeffEqAdd rfl k1Impl k2Impl s1 s2 q1Impl (v1.subringLinearMap q2Impl) fun b q => (valuationBound b q).trans (spectrumBound_2 q3Impl)
  exact ⟨ε, ⟨v2, v3, divisorsInProof_3, z1Impl, z2Impl, fun s q => isDedekindDomainHeightOneSpectrum _ (nMemAdjoin q2Impl (powMemAddSubmonoid s q))⟩, gLePow⟩
theorem topSubmoduleCondition_2 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (log : SpecialClosureComplexity.EncArrCondition) (fullCondition_66 : CenLieCondition) (powMemIdeal : MatrixIsIntegralCondition) (mk : SubalgebraPrimeCondition_3) (w : LieAlgebraIsKillingCondition) (r : IsAlgClosedSubmoduleCondition_2) (fx : NumberFieldSubringCondition) (logLeNatAbs : EncArrCondition) (pr : DifferentiableBoundCondition)
    (lc : FrameConditionCondition) (pl : ValuationSubringComapCondition) (injectiveIdentity : CastGtCardCondition) (re : SubfieldOverCondition) (sp : SubmoduleAdjoinCondition) (coeffIffRange : CoreConditionCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (cjImpl : LieValuationPrimesCondition_2) (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (en : Top.MatrixSubmoduleCondition_3)
    (s0 : AdelicGaloisAction.DerivationCondition_3) (tendstoGtAtTop : TopCanonicalHeightsCondition S) (rk : SpecialClosureComplexity.SubalgebraPrimeCondition_2 S) (mvPolynomialSubring : E.subalgebraInProof_25 S) (a : SubgroupZModYUConditionCondition S) (b : YUConditionSubgroupZModCondition S) (g : SubgroupZModDerivationCondition S) (f : CompleteSpaceCondition_2 S) (c : ExtCondition S)
    (l : SubgroupZModSubalgebraCondition_2 S) (e : FullConditionSubmonoidCondition S) : Top.SubmoduleCondition_17 S :=
  have a := a w pr coeffIffRange submoduleInProof_36
  have b := b logLeNatAbs cjImpl primeInProof t1 submoduleInProof_36 en tendstoGtAtTop
  have g := g w r fx logLeNatAbs pl injectiveIdentity re sp coeffIffRange s0 x.prodEqZero.2.2.2.1 rk a b
  have t := tor natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x a2 log fullCondition_66 powMemIdeal mk logLeNatAbs pl injectiveIdentity b g
  e injectiveIdentity mvPolynomialSubring (c pl injectiveIdentity t) (l pl injectiveIdentity re sp lc submoduleInProof_36 mvPolynomialSubring a g t (f w pl g t))

end PureShimura.BinaryPolynomialImpl.subringInProof_7
