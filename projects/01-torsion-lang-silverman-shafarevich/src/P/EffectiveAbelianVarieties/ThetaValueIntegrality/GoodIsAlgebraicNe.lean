import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.TraceHeightBounds.EncardLeCard
import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField MvPolynomial ThetaCharacteristics.K ChartsAndUniformization

variable {K : snocLast} {B : OverSpecGrpGaloisData K} {ι F : Type} [Field F] {c : MatrixLinearIndependentCondition B.X ι} {R : Subring F}

theorem MatrixLinearIndependentCondition.AevalIdentityCondition.iffInvSmulSmulToPIdentity {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.AevalIdentityCondition P x) : c.AevalIdentityCondition P y ↔ ∃ a : Fˣ, y = a • x :=
  OverSpecOpensData.RelativeInequalityAt.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem MatrixLinearIndependentCondition.AevalIdentityCondition.sizeBound {e : AlgebraicNumbers →+* ℂ} {P : Pt B (e.comp (algebraMap K AlgebraicNumbers))} {x : ι → ℂ} {y : ι → AlgebraicNumbers}
    (h : c.AevalIdentityCondition P.xIdentity_2 x) (hy : ∀ i, e (y i) = x i) : ∃ Q : MatrixMvPolynomialMatrixZeroLocus B, c.AevalIdentityCondition Q.xIdentity_2 y := by
  obtain rfl := funext hy
  exact (OverSpecOpensData.RelativeInequalityAt.sizeBound ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K AlgebraicNumbers) e (P := P.hom) h).imp
    fun _ => And.left

theorem localRingIffMvPolynomial [NumberField K] {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (z : K) : z ∈ localRingImpl w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ localRingImpl ·) this).to_iff.trans (AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.valuationIffNorm_2 _)

private theorem evalLtOne {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K AlgebraicNumbers z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → AlgebraicNumbers}
    (int : ∀ i, y i ∈ abc_and_logarithmicRadicalBound ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K AlgebraicNumbers).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K AlgebraicNumbers π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (abcAndLogarithmicRadicalBoundIffIs.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (abcAndLogarithmicRadicalBoundIffIs.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem generatesIff {x : ι → F} {a : Fˣ} : GeneratesInProof R (a • x) 1 ↔ GeneratesInProof R x (a⁻¹ : Fˣ) := by
  simp [GeneratesInProof, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem formInProof {q : ℕ} {F : V (Fin g) → ℂ} (h : ActionCondition X.Ω X.lattice q F) :
    WittVectorMvPolynomialCondition (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : ZmultiplesCarrier (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ submoduleInProof_19 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • weierstrassPIdentity l = existsEncArr (2 • k • m) := by
    ext <;> simp [existsEncArr, weierstrassPIdentity, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem latticeGtEval {q : ℕ} (h : ∀ l, ActionCondition X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : ActionCondition X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(WittVectorMvPolynomialCondition.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => formInProof (h l)) fun d hd => ?_).differentiableAtGtTop,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (existsEncArr l) a) • (ψ · (a + existsEncArr l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, mvPolynomialIdentity_5 hQ, algebraicIndependentEqZero, ← zpow_natCast, ← mulEqPow_3]
    push_cast
    rw [mul_assoc]

private theorem latticeGtEval_2 {q n : ℕ} (h : ∀ i, ActionCondition X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : ActionCondition X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, ActionCondition X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := latticeGtEval h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (submoduleInProof_79 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem actionGtEval {σ : Γ} (h : ∀ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    ActionCondition_2 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.actionInProof_6 hp (h i)

end

theorem goodIsAlgebraicNe {r : ℕ} (hr : r.Prime) (scheme : NumberFieldIrreducibleCondition) (regular : NumberFieldAlgebraicNumbersCondition_9)
    (iso : NumberFieldIsomorphicCondition) (formInProof_11 : MatrixSubringCondition_11 r) (retract : NumberFieldAlgebraicNumbersCondition_7 r) (basis : NumberFieldAlgebraicNumbersCondition_11)
    (bounded : NumberFieldAlgebraicNumbersCondition_12 r) (model : NumberFieldAlgebraicNumbersCondition_8) : NumberFieldCondition_26 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, existsMvPolynomialTotalDegree, model⟩ := model K A e
  replace existsMvPolynomialTotalDegree := existsMvPolynomialTotalDegree w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, existsMatrix, bal⟩ := retract K e _ k X E.p E.e nd existsMvPolynomialTotalDegree cont
  obtain ⟨infinitePlaceInProof, -, -, low⟩ := bounded K e _ k X E.p E.e nd existsMvPolynomialTotalDegree cont
  obtain ⟨π, hπ⟩ : ∃ π : (localRingImpl w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (localRingImpl w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) existsMatrix.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ existsMvPolynomialTotalDegree cont
    ⟨infinitePlaceInProof, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : toLexInProof (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - natDegreeEqEval b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, gEqInl, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.genInProof F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := formInProof_11 _ _ k _ X W N Q' Q q n κ _ R m ψ existsMatrix bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy mvPolynomialInProof_10 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx mvPolynomialInProof_10 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (gEqInl P) (gEqInl P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).iffInvSmulSmulToPIdentity.1 hx) ((co a').iffInvSmulSmulToPIdentity.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (generatesIff.1 mvPolynomialInProof_10)).1 a' _ (generatesIff.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).iffInvSmulSmulToPIdentity.2 ⟨_, rfl⟩, generatesIff.2 h⟩
  obtain ⟨a, rfl⟩ := gEqInl P
  obtain ⟨μ, rfl⟩ := (co a).iffInvSmulSmulToPIdentity.1 hx
  let f := (e.comp (algebraMap K AlgebraicNumbers)).comp (localRingImpl w).toSubring.subtype
  have form := latticeGtEval_2 b.form f hΦ
  have low : X.IntegralAtImpl r ((abc_and_logarithmicRadicalBound E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (existsEncArr t)).sizeBound hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (existsEncArr t)) Φ = e (eval₂ ((algebraMap K AlgebraicNumbers).comp (localRingImpl w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (existsEncArr t)) from funext hy, ← RingHom.comp_assoc]
    have lt := evalLtOne (O := (localRingImpl w).toSubring) (localRingIffMvPolynomial E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => actionGtEval (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (generatesIff.1 mvPolynomialInProof_10)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, evalIdentity_92 _ hΦ]

end ExplicitAbelianVarieties
