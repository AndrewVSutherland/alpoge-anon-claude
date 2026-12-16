import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RationalPeriodLattices.LinearIntegral
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ActionQuotientAddGroup

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

namespace RealCondition_6

noncomputable def basisInProof_14 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def basisInProof_13 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (ZmultiplesCarrier (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem basisIdentity_3 {n : ℕ} (i : Fin n ⊕ Fin n) : existsEncArr (basisInProof_13 n i) = basisInProof_14 n i := by
  rcases i with i | i <;> ext j <;> simp [basisInProof_13, basisInProof_14, existsEncArr, Pi.single_apply] <;> split_ifs <;> simp

theorem fIdentity_33 {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (existsEncArr a) = G (existsEncArr a)) : F = G :=
  (basisInProof_14 n).ext fun i => by rw [← basisIdentity_3, h]

noncomputable def basisConstr {n m : ℕ} (f : ZmultiplesCarrier (Fin n) →ₗ[ℚ] ZmultiplesCarrier (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (basisInProof_14 n).constr ℝ fun i => existsEncArr (f (basisInProof_13 n i))

theorem basisConstrIdentity {n m : ℕ} (f : ZmultiplesCarrier (Fin n) →ₗ[ℚ] ZmultiplesCarrier (Fin m)) (a : ZmultiplesCarrier (Fin n)) : basisConstr f (existsEncArr a) = existsEncArr (f a) := by
  have : (basisConstr f).restrictScalars ℚ ∘ₗ toFunMapAdd = toFunMapAdd ∘ₗ f :=
    (basisInProof_13 n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change basisConstr f (existsEncArr _) = existsEncArr _
      rw [basisIdentity_3, basisConstr, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def toFunMapAdd_45 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := mapsToIdentity Ω
  map_add' a b := by
    ext i
    simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def submoduleInProof_100 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def toFunMapAdd_39 {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end RealCondition_6

open RealCondition_6 in
theorem linearIntegral_2 : RealCondition_6 := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ submoduleInProof_19 (Fin g)) : (c * k) • p l ∈ submoduleInProof_19 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    aMemSubmodule_8 X.pNeEval hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : ZmultiplesCarrier (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := powerSeriesIdentity_2 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.intermediateFieldAlgebraicNumbers σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.preimageImpl hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ submoduleInProof_19 (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (aMemSubmodule_2 fun m hm => (zIdentity_9 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, mulIdentity_53, hp.adjoint, keep, mulIdentity_57]
  let Y : SubgroupRingAutMatrixActionData h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have matrixIdentity_381 : toFunMapAdd_45 X.Ω ∘ₗ basisConstr φ = toFunMapAdd_39 M ∘ₗ toFunMapAdd_45 W := fIdentity_33 fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basisConstrIdentity]
    exact linear b
  let χ : Hom Y X :=
    { mvPolynomialDistinct := φ
      real := basisConstr φ
      hRealIdentity := basisConstrIdentity φ
      linear := ⟨M, fun a => LinearMap.congr_fun matrixIdentity_381 a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (submoduleInProof_100 g).compl₁₂ (basisConstr φ) (basisConstr φ) = submoduleInProof_100 h := fIdentity_33 fun a => fIdentity_33 fun b => by
    rw [LinearMap.compl₁₂_apply, basisConstrIdentity, basisConstrIdentity]
    simp only [submoduleInProof_100, LinearMap.mk₂_apply]
    rw [symIdentity_9, symIdentity_9, isometry]
  have cover : basisConstr φ ∘ₗ basisConstr ψ = q := fIdentity_33 fun a => by
    simp only [LinearMap.comp_apply, basisConstrIdentity]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨basisConstr ψ x, LinearMap.congr_fun cover x⟩⟩

end ExplicitAbelianVarieties.ThetaHeights
