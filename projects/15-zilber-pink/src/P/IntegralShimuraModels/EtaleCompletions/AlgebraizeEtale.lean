import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers2
import P.IntegralShimuraModels.EtaleCompletions.Noeth

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.R
open PadicEtaleCharts.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

variable {p n : ℕ} {R S T A B σ : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
abbrev ev (t : σ → R) : MvPolynomial σ ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem gIdentity_13 {g g' : MvPolynomial σ ℤ →+* R} (h : ∀ i, g (X i) = g' (X i)) : g = g' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h
theorem depEqEval (φ : R →+* A) (t : σ → R) : φ.comp (ev t) = ev (φ ∘ t) := gIdentity_13 (by simp)
theorem etaleInProof_2 {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale := RingHom.Etale.stableUnderComposition _ _ a b
theorem idealQuotientMap {f : A →+* B} (h : f.Etale) : Et p f := by algebraize [f]; exact isIntegralInProof_25
theorem isRegularInProof_4 {f : A →+* B} (h : f.Etale) {a : A} (r : IsRegular a) : IsRegular (f a) := by algebraize [f]; exact isRegularAlgebraMap r
theorem evalIdentity_39 {f : S →+* R} (h : f.Etale) (ε : B →+* A) (s : Function.Surjective ε) (k : IsAdicComplete (RingHom.ker ε) B) (x : S →+* B)
    (z : R →+* A) (e : z.comp f = ε.comp x) : ∃ θ : R →+* B, (∀ a, ε (θ a) = z a) ∧ θ.comp f = x := by
  algebraize [f, x]
  let r := RingHom.quotientKerEquivOfSurjective s
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := RingHom.ker ε)
    ⟨r.symm.toRingHom.comp z, fun a => r.symm_apply_eq.2 (DFunLike.congr_fun e a)⟩
  exact ⟨ψ, fun u => (r.symm_apply_eq.1 (DFunLike.congr_fun e' u).symm).symm, ψ.comp_algebraMap⟩
theorem gIdentity_43 {f : S →+* R} (h : f.Etale) {J : Ideal B} (k : IsHausdorff J B) {g g' : R →+* B} (e : g.comp f = g'.comp f)
    (m : ∀ a, g a - g' a ∈ J) : g = g' := by
  algebraize [f, g.comp f]
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := S) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using k.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (m z))
theorem isAdicCompleteInProof_3 (e : B ≃+ (σ → A)) (c : IsAdicComplete (I p A) A) : IsAdicComplete (I p B) B := by
  have a : ∀ {B : Type} [CommRing B] n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∃ w, x - y = p ^ n • w := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, Nat.cast_pow]; rfl
  have b : ∀ n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∀ i, e x i ≡ e y i [SMOD (I p A ^ n • ⊤ : Submodule A A)] :=
    fun n x y => by
      simp only [a]
      refine ⟨fun ⟨w, h⟩ i => ⟨e w i, by rw [← Pi.sub_apply, ← map_sub, h, map_nsmul]; rfl⟩, fun h => ?_⟩
      choose w h using h
      exact ⟨e.symm w, e.injective (by rw [map_sub, map_nsmul, e.apply_symm_apply]; exact funext h)⟩
  refine (isAdicComplete_iff _ _).2 ⟨⟨fun x h => e.map_eq_zero_iff.1 (funext fun i => c.toIsHausdorff.haus _ fun n => by
    simpa using (b n x 0).1 (h n) i)⟩, ⟨fun f h => ?_⟩⟩
  choose L hL using fun i => c.toIsPrecomplete.prec (f := fun n => e (f n) i) fun l => (b _ _ _).1 (h l) i
  exact ⟨e.symm L, fun n => (b _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i n⟩
theorem evalEqZero_2 {g : A →+* B} (h : g.Etale) {P Q : Ideal B} (a : P.IsPrime) (b : Q.IsPrime) (l : P ≤ Q) (l' : Q.comap g ≤ P.comap g) : P = Q := by
  algebraize [g]
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) P Q l (le_antisymm (Ideal.comap_mono l) l')
theorem vanishingIdealIff [IsDomain B] {g : A →+* B} (h : g.Etale) {f : B} (n : f ≠ 0) : ∃ a, g a ≠ 0 ∧ f ∣ g a := by_contra fun q => by
  obtain ⟨Q, b, l, d⟩ := Ideal.exists_le_prime_disjoint (span {f}) (((nonZeroDivisors B).comap g).map g) (Set.disjoint_left.2 (by
    rintro _ m ⟨a, b, rfl⟩
    exact q ⟨a, nonZeroDivisors.ne_zero b, Ideal.mem_span_singleton.1 m⟩))
  exact n ((evalEqZero_2 h Ideal.isPrime_bot b bot_le fun a m => by_contra fun z =>
    Set.disjoint_left.1 d m ⟨a, mem_nonZeroDivisors_of_ne_zero z, rfl⟩).ge (l (Ideal.mem_span_singleton_self f)))
theorem idealEqLog [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] {f : A →+* B} (h : f.Etale) : IsIntegrallyClosed B := by
  algebraize [f]
  let K := FractionRing A
  have : IsFractionRing B (B ⊗[A] K) := (IsLocalization.iff_of_le_of_exists_dvd (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (by rintro _ ⟨a, m, rfl⟩; exact (isRegularInProof_4 h (isRegular_iff_mem_nonZeroDivisors.2 m)).mem_nonZeroDivisors) fun b m =>
      let ⟨a, a1, a2⟩ := vanishingIdealIff h (nonZeroDivisors.ne_zero m)
      ⟨_, ⟨a, mem_nonZeroDivisors_of_ne_zero fun e => a1 (e ▸ map_zero f), rfl⟩, a2⟩).1 inferInstance
  refine (isIntegrallyClosed_iff (B ⊗[A] K)).2 fun {z} i => ?_
  obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨z, i⟩
  obtain rfl := congrArg Subtype.val e
  clear e i
  induction x with
  | add x y a b => rw [map_add]; exact (algebraMap B (B ⊗[A] K)).range.add_mem a b
  | tmul b a =>
    obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
    refine ⟨a' • b, ?_⟩
    show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
    rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
theorem mvPolynomialEqAdjoin (c : RangeIsAlgClosedCondition p A) [IsDomain (A ⧸ I p A)] : IsDomain A := by
  classical
  have f : ∀ a : A, a ≠ 0 → ∃ k b, a = p ^ k * b ∧ mk (I p A) b ≠ 0 := fun a n => by
    have h : ∃ k, ¬ (p : A) ^ (k + 1) ∣ a := not_forall.1 fun d => n (xEqZero_17 c.isHausdorff pm fun k => (pow_dvd_pow _ k.le_succ).trans (d k))
    obtain ⟨b, e⟩ : (p : A) ^ Nat.find h ∣ a := by
      cases e : Nat.find h with
      | zero => simp
      | succ k => exact not_not.1 (Nat.find_min h (e ▸ k.lt_succ_self))
    exact ⟨_, b, e, fun z => Nat.find_spec h (by rw [pow_succ]; exact (mul_dvd_mul_left _ (matrixIdentity_91.1 z)).trans e.symm.dvd)⟩
  have := (mk (I p A)).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => by_contra fun q => by
    obtain ⟨k, a, rfl, a0⟩ := f a fun z => q (.inl z)
    obtain ⟨l, b, rfl, b0Impl⟩ := f b fun z => q (.inr z)
    rw [mul_mul_mul_comm, ← pow_add, (c.1.pow _).1.mul_left_eq_zero_iff] at e
    exact mul_ne_zero a0 b0Impl (by rw [← map_mul, e, map_zero])⟩
  exact NoZeroDivisors.to_isDomain A

abbrev finiteDimensionalAdjoin (A : Type) [CommRing A] : DualNumber A →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
theorem isAdicCompleteRingHom : IsAdicComplete (RingHom.ker (finiteDimensionalAdjoin A)) (DualNumber A) := isAdicCompleteInProof_6 (TrivSqZeroExt.kerIdeal_sq A A)
def evalIdentity_3 {φ : R →+* A} {δ : R →+ A} (h : FrameCondition φ δ) : R →+* DualNumber A where
  toFun s := inl (φ s) + inr (δ s)
  map_one' := by ext <;> simp [show δ 1 = 0 by simpa using h 1 1]
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h x y]
@[simp] theorem aevalIdentity_64 {φ : R →+* A} {δ : R →+ A} (h : FrameCondition φ δ) (s : R) : evalIdentity_3 h s = inl (φ s) + inr (δ s) := rfl
theorem existsDerivation_17 (θ : R →+* DualNumber R) (a : ∀ x, (θ x).fst = x) : ∃ d : Derivation ℤ R R, ∀ x, d x = (θ x).snd :=
  ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm], fun _ => rfl⟩
theorem toAddMonoidHomInProof (φ : R →+* A) (d : Derivation ℤ R R) : FrameCondition φ (φ.toAddMonoidHom.comp d.toAddMonoidHom) := fun a b => by simp [mul_comm]

variable {t : Fin n → R} (h : SubmoduleSubalgebraMonoConditionData t)
include h
theorem differentialEqAevalAeval {d : Fin n → Derivation ℤ R R} (hd : AddSubgroupCondition d t) {φ : R →+* A} {δ : R →+ A} (l : FrameCondition φ δ) (a : R) :
    δ a = ∑ j, δ (t j) * φ (d j a) := by
  let δ' : R →+ A := .mk' (fun a => ∑ j, δ (t j) * φ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  have l' : FrameCondition φ δ' := fun a b => by
    simp [δ', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]
  simpa [δ'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (gIdentity_43 h isAdicCompleteRingHom.toIsHausdorff (g := evalIdentity_3 l) (g' := evalIdentity_3 l')
    (gIdentity_13 fun i => by simp [δ', hd _ _, apply_ite φ]) fun a => by simp [RingHom.mem_ker]) a)
theorem algebraMapIdentity_247 (v : Fin n → R) : ∃ d : Derivation ℤ R R, ∀ l, d (t l) = v l := by
  obtain ⟨θ, a, b⟩ := evalIdentity_39 h (finiteDimensionalAdjoin R) TrivSqZeroExt.fst_surjective isAdicCompleteRingHom (ev fun l => inl (t l) + inr (v l)) (.id R) (gIdentity_13 (by simp))
  obtain ⟨d, e⟩ := existsDerivation_17 θ a
  exact ⟨d, fun l => (e _).trans (by simpa using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun b (X l)))⟩
theorem finiteTypeInProof_9 : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.1 (RingHom.ext_int ((ev t).comp (algebraMap ℤ _)) (algebraMap ℤ R) ▸
  (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance))
theorem notSubringGen : IsNoetherianRing R := have := finiteTypeInProof_9 h; Algebra.FiniteType.isNoetherianRing ℤ R
theorem isRegularInProof_3 {q : ℕ} (z : 0 < q) : IsRegular (q : R) := map_natCast (ev t) q ▸ isRegularInProof_4 h (.of_ne_zero (Nat.cast_ne_zero.2 z.ne'))
theorem etaleIff_2 (φ : R →+* A) : SubmoduleSubalgebraMonoConditionData (φ ∘ t) ↔ φ.Etale := by
  rw [SubmoduleSubalgebraMonoConditionData, ← ev, ← depEqEval]; exact ⟨equivEqZero h, etaleInProof_2 h⟩
theorem arithmeticEqMvPolynomial {d : Fin n → Derivation ℤ R R} (hd : AddSubgroupCondition d t) (τ : Fin n → R) (u : IsUnit (Matrix.of fun i j => d i (τ j))) : SubmoduleSubalgebraMonoConditionData τ := by
  let := (ev τ).toAlgebra
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ J s => ?_, RingHom.FinitePresentation.of_finiteType.1
    (.of_comp_finiteType (f := algebraMap ℤ _) (RingHom.ext_int (algebraMap ℤ R) ((ev τ).comp (algebraMap ℤ _)) ▸
      RingHom.finiteType_algebraMap.2 (finiteTypeInProof_9 h)))⟩
  have aevalIdentity_6 : ∀ y y' : R →+* T, (∀ f, y' f - y f ∈ J) → (fun l => y' (τ l) - y (τ l)) =
      Matrix.vecMul (fun i => y' (t i) - y (t i)) (y.mapMatrix (.of fun i l => d i (τ l))) := fun y y' m =>
    funext fun l => differentialEqAevalAeval h hd (φ := y) (δ := y'.toAddMonoidHom - y.toAddMonoidHom) (fun a b => by
      have : (y' a - y a) * (y' b - y b) = 0 := s.le (sq J ▸ Ideal.mul_mem_mul (m a) (m b))
      simp; linear_combination this) (τ l)
  have k : ∀ {B : Type} [CommRing B] [Algebra (MvPolynomial (Fin n) ℤ) B] (y : R →ₐ[MvPolynomial (Fin n) ℤ] B) l,
      y (τ l) = algebraMap (MvPolynomial (Fin n) ℤ) B (X l) := fun y l =>
    (congrArg y (eval₂Hom_X' (Int.castRingHom R) τ l).symm).trans (y.commutes (X l))
  refine ⟨fun y' y e => ?_, fun x => ?_⟩
  · have m : ∀ f, y' f - y f ∈ J := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun e _)
    have := Matrix.vecMul_injective_of_isUnit (u.map (y : R →+* T).mapMatrix) ((aevalIdentity_6 y y' m).symm.trans
      ((funext fun l => sub_eq_zero.2 ((k y' l).trans (k y l).symm)).trans (Matrix.zero_vecMul _).symm))
    exact AlgHom.coe_ringHom_injective (gIdentity_43 h (isAdicCompleteInProof_6 s).toIsHausdorff (gIdentity_13 fun i => by simpa [sub_eq_zero] using congrFun this i) m)
  have L : ∀ v : Fin n → T, (∀ i, mk J (v i) = x (t i)) → ∃ y : R →+* T, (∀ f, mk J (y f) = x f) ∧ ∀ i, y (t i) = v i := fun v e =>
    let ⟨y, y1Impl, y2⟩ := evalIdentity_39 h (mk J) mk_surjective (J.mk_ker.symm ▸ isAdicCompleteInProof_6 s) (ev v) x (gIdentity_13 (by simp [e]))
    ⟨y, y1Impl, fun i => by simpa using DFunLike.congr_fun y2 (X i)⟩
  choose v e using fun i => mk_surjective (x (t i))
  obtain ⟨y, y1Impl, y2⟩ := L v e
  obtain ⟨N, hN⟩ := (u.map y.mapMatrix).exists_left_inv
  obtain ⟨y', z1Impl, z2Impl⟩ := L (v + Matrix.vecMul (fun l => algebraMap (MvPolynomial (Fin n) ℤ) T (X l) - y (τ l)) N) fun i =>
    (Ideal.Quotient.eq.2 (by
      rw [Pi.add_apply, add_sub_cancel_left, Matrix.vecMul, dotProduct]
      exact sum_mem fun l _ => J.mul_mem_right _ (Ideal.Quotient.eq.1 ((y1Impl _).trans (k x l)).symm))).trans (e i)
  have := aevalIdentity_6 y y' fun f => Ideal.Quotient.eq.1 ((z1Impl f).trans (y1Impl f).symm)
  simp only [y2, z2Impl, Pi.add_apply, add_sub_cancel_left, Matrix.vecMul_vecMul, hN, Matrix.vecMul_one] at this
  exact ⟨⟨y', DFunLike.congr_fun (gIdentity_13 (g := y'.comp (ev τ)) fun l => by simpa using congrFun this l)⟩, AlgHom.ext z1Impl⟩
omit h

theorem aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition := fun _ _ _ t h => ⟨Classical.skolem.1 fun i => algebraMapIdentity_247 h _, fun d hd => ⟨fun i j a => by
  simpa [LieRing.of_associative_ring_bracket, hd _ _, apply_ite (d _), sub_eq_zero] using differentialEqAevalAeval h hd (toAddMonoidHomInProof (.id _) ⁅d i, d j⁆) a,
  fun _ _ _ _ => differentialEqAevalAeval h hd⟩⟩
theorem mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition := fun _ _ _ t h => ⟨notSubringGen h, finiteTypeInProof_9 h, fun _ => isRegularInProof_3 h, fun A _ φ => ⟨etaleIff_2 h φ, fun q e ⟨_, _, _⟩ ⟨_, _, _⟩ r d =>
  by_contra fun z => (isRegularInProof_4 (polynomialIdentityIff.1 (idealQuotientMap e)) (.of_ne_zero (mt matrixIdentity_91.1 z))).ne_zero (matrixIdentity_91.2 d)⟩, fun _ => ⟨idealEqLog h, fun _ τ hd => arithmeticEqMvPolynomial h hd τ⟩⟩
theorem algebraizeAlgebraMap : RangeEtaleCondition := by
  intro S R R' _ _ _ ψ ψ'
  algebraize [ψ, ψ']
  have U : ∀ (A : Type) [CommRing A] (ξ : R →+* A) (finiteIndexInProof : R' →+* A), ξ.comp ψ = finiteIndexInProof.comp ψ' → ∃ ζ : R ⊗[S] R' →+* A,
      ζ.comp (algebraMap R _) = ξ ∧ ζ.comp Algebra.TensorProduct.includeRight.toRingHom = finiteIndexInProof := fun A _ ξ finiteIndexInProof e =>
    let := (ξ.comp ψ).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (⟨ξ, fun _ => rfl⟩ : R →ₐ[S] A) ⟨finiteIndexInProof, fun r => (DFunLike.congr_fun e r).symm⟩).toRingHom,
      by ext; simp, by ext; simp⟩
  have c : (algebraMap R (R ⊗[S] R')).comp ψ = Algebra.TensorProduct.includeRight.toRingHom.comp ψ' :=
    RingHom.ext fun r => (Algebra.TensorProduct.includeRight.commutes r).symm
  refine ⟨R ⊗[S] R', inferInstance, _, _, c, eq_top_iff.2 fun x m => ?_,
    fun e => have : Algebra.Etale S R' := e; RingHom.etale_algebraMap.2 inferInstance,
    fun e => have : Module.Finite S R' := e; RingHom.finite_algebraMap.2 inferInstance, U, fun δ δ' l l' e => ?_⟩
  · clear m
    induction x with
    | add x y a b => exact add_mem a b
    | tmul a b =>
      rw [show a ⊗ₜ[S] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
      exact mul_mem (SetLike.le_def.1 le_sup_left ⟨a, rfl⟩) (SetLike.le_def.1 le_sup_right ⟨b, rfl⟩)
  obtain ⟨θ, a, b⟩ := U _ (evalIdentity_3 l) (evalIdentity_3 l') (RingHom.ext fun s => congrArg₂ (inl · + inr ·) (DFunLike.congr_fun c s) (e s))
  obtain ⟨d, e⟩ := existsDerivation_17 θ (DFunLike.congr_fun (Algebra.TensorProduct.ringHom_ext (f := (finiteDimensionalAdjoin _).comp θ) (g := .id _)
    (RingHom.ext fun r => (congrArg (finiteDimensionalAdjoin _) (DFunLike.congr_fun a r)).trans (by simp))
    (RingHom.ext fun r => (congrArg (finiteDimensionalAdjoin _) (DFunLike.congr_fun b r)).trans (by simp))))
  exact ⟨d, fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp)),
    fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun b r)).trans (by simp))⟩
theorem spanIff_2 {ι : R →+* S} : affineHeightIdeal p ι ↔ RangeIsAlgClosedCondition p S ∧ subsemiringDep p ι := by
  simp only [affineHeightIdeal, RangeIsAlgClosedCondition, subsemiringDep, and_assoc, ← sub_eq_iff_eq_add']; rfl
theorem isDomainInProof_2 {ι : R →+* S} (i : subsemiringDep p ι) [IsDomain (R ⧸ I p R)] : IsDomain (S ⧸ I p S) :=
  (RingEquiv.ofBijective _ (subsemiringDepIffMvPolynomial.1 i)).symm.toMulEquiv.isDomain _
theorem tendstoGtCompletion : AddSubmonoidProjCondition := fun p n R _ t hp ⟨h, _, _⟩ => by
  refine ⟨by simpa only [spanIff_2] using PadicEtaleCharts.E.tendstoGtCompletion (isRegularInProof_3 h hp.pos), fun S _ ι c => ?_⟩
  obtain ⟨c, i⟩ := spanIff_2.1 c
  have := isDomainInProof_2 i
  have := notSubringGen h
  refine ⟨(injective_iff_map_eq_zero _).2 fun a e => xEqZero_17 (.of_isDomain _ (Ideal.Quotient.nontrivial_iff.1 inferInstance)) pm fun k =>
    powDvdZ c.1 i.2 k a (e ▸ dvd_zero _), mvPolynomialEqAdjoin c, subsemiringDepIffMvPolynomial.1 i,
    ⟨_, etaleInProof_2 (.of_bijective (MvPolynomial.mapEquiv (Fin n) (Int.quotientSpanNatEquivZMod p).symm).bijective)
      (evalIffEtale.1 (show Et p (ev (ι ∘ t)) from depEqEval ι t ▸ (idealQuotientMap h).comp i.etaleLam)),
      fun l => (congrArg _ (MvPolynomial.map_X _ l)).trans (eval₂Hom_X' _ _ l)⟩,
    fun A _ f a => castSuccEqLast c.1 i a pm f, fun d => ?_, fun A _ δ a e => AddMonoidHom.ext (valuationBound_4 i.1 a pm δ e)⟩
  obtain ⟨θ, a, -⟩ := castSuccEqLast c.1 i (isAdicCompleteInProof_3 (B := DualNumber S) (LinearEquiv.finTwoArrow S S).symm.toAddEquiv c.2) pm (evalIdentity_3 (toAddMonoidHomInProof ι d))
  obtain ⟨d', e⟩ := existsDerivation_17 θ (DFunLike.congr_fun (fIdentity i.1 c.isHausdorff pm (g := (finiteDimensionalAdjoin S).comp θ) (g' := .id S)
    (RingHom.ext fun r => (congrArg (finiteDimensionalAdjoin _) (DFunLike.congr_fun a r)).trans (by simp))))
  exact ⟨d', fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp))⟩

end PureShimura.IntegralAffineCharts.R
