import P.AbcPolynomialMethod.WittRootLifting.IsAlgClosedSubfieldCondition

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem wittVectorIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (mvPolynomialInProof_13 c x P) =
      mvPolynomialInProof_13 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (mvPolynomialInProof_13 c x) =
      mvPolynomialInProof_13 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mvPolynomialInProof_13]) (by rintro (v | v) <;> simp [mvPolynomialInProof_13])
  exact RingHom.congr_fun h P

private theorem wittVectorIdentity_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (mvPolynomialInProof_13 c x P) = WittVector.truncate n (mvPolynomialInProof_13 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (mvPolynomialInProof_13 c x) =
      (WittVector.truncate n).comp (mvPolynomialInProof_13 c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mvPolynomialInProof_13]) (by rintro (v | v) <;> simp [mvPolynomialInProof_13, h])
  exact RingHom.congr_fun e P

private theorem wittVectorIdentity_35 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]

private theorem wittVectorIdentity_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem wittVectorEqDerivation_2 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (mvPolynomialInProof_13
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [wittVectorEqDerivation]
  simp only [wittVectorIdentity_17]

private theorem evalDerivationEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalMvPolynomial c x 0 a = mvPolynomialInProof_13 c x (a.coeff 0) := by
  rw [evalMvPolynomial, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem evalIdentity_5 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : idealMvPowerSeries K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : elimInr dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem aevalIdentity_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : Pt p ι S) (v : elimInr dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep K) Q = Q := by
  have h : (fun v : elimInr dep => (aevalIdentity p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [aevalIdentity, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem wittVectorIdentity_24 {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (x : Pt p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) x : _ →+* S)
        (mvPolynomialInProof_13 (fun g => WittVector.map
            (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (c g))
          (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) P)) := by
  rw [wittVectorEqDerivation_2]
  refine wittVectorIdentity_30 n _ (fun l => wittVectorIffCoeff.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, aevalIdentity, hj] using
    (depEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem baseChangeToAffine : PrimeWittVectorCondition := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n),
      (mvPolynomialInProof_13 (fun g => WittVector.map
          (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) :
      (mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    rw [wittVectorIffCoeff.1 (wittVectorIdentity_24 n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : logDetGt = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have hpowImpl := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowImpl
  have : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)
    (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away logDetGt) hpowImpl
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) :=
    Pt.map (i₀ : _ →+* _) (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p))
  let c₀ := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (Localization.Away logDetGt)) (c g)
  have hDerivationIdentity : (mvPolynomialInProof_13 c₀ x₀ 𝒜.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (WittVector.coeff · 0)
      (wittVectorEqDerivation_2 i₀ c (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := mvPolynomialInProof_13 c₀ x₀ 𝒜.D)
    (by rw [hDerivationIdentity, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = mvPolynomialInProof_13 c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : Pt p ζ (Localization.Away logDetGt) := fun i =>
    ↑u⁻¹ * mvPolynomialInProof_13 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away logDetGt) :=
    ↑u⁻¹ * mvPolynomialInProof_13 c₀ x₀ ((𝒜.β f).coeff 0)
  have dependsOnInProof_13 (i : ζ) : mvPolynomialInProof_13 c₀ x₀ 𝒜.D * Z₀ i = mvPolynomialInProof_13 c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : mvPolynomialInProof_13 c₀ x₀ 𝒜.D * β₀ = mvPolynomialInProof_13 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
      (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  let alg : Algebra (ResidueGeometry.PrimeFieldClosure p) Ω₀ :=
    (ι₀.comp (algebraMap (ResidueGeometry.PrimeFieldClosure p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResidueGeometry.PrimeFieldClosure p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have hSpecNeWittVector (P) : mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (mvPolynomialInProof_13 c₀ x₀ P) :=
    (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have logHeightLeFinrank (Q) :
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [aevalIdentity_11]
    change j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p))) Q) =
      _
    rw [aevalIdentity_11, depEqQ]
  have hinj : Function.Injective
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hInjectiveEqAlgebraMap_2 ((logHeightLeFinrank a).symm.trans (hab.trans (logHeightLeFinrank b))))
  have hDerivationGtWittVector : (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationIdentity]
    exact fun h => hu.ne_zero (hInjectiveEqAlgebraMap_2 (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (Pt.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (Pt.map (j₀ : _ →+* Ω₀) Z₀) hinj hDerivationGtWittVector
    (fun i => by rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnInProof_13 i, map_mul]; rfl)
    (by rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from hInjectiveEqAlgebraMap_2)
    have e₁ := aevalIdentity_11 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := aevalIdentity_11 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD hMonic hZImpl hβ => ?_⟩
  rw [hW, evalMvPolynomial, Polynomial.eval₂_X] at hMonic
  subst hMonic
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  let hMap_299 := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S :=
    IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := IsLocalization.lift_eq _ a
  let hMap_302 : Localization.Away logDetGt →ₐ[ResidueGeometry.PrimeFieldClosure p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (ResidueGeometry.PrimeFieldClosure p)
          (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n), hψ]
        exact hMap_299.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    refine wittVectorIffCoeff.2 fun j hj => ?_
    have huni : (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalIdentity, hj]
    change _ = hMap_302 (i₀ ((aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have htrImpl (P) : WittVector.truncate n
      (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ P)) := by
    rw [wittVectorEqDerivation_2]
    exact wittVectorIdentity_30 n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ i)) :=
    wittVectorIdentity_35 n hD (htrImpl 𝒜.D) (htrImpl _) ((hZImpl i).trans (evalDerivationEqDerivation _ _ _))
      (by rw [← map_mul, dependsOnInProof_13 i])
  have hWittVectorIdentity :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) β₀) :=
    wittVectorIdentity_35 n hD (htrImpl 𝒜.D) (htrImpl _) (hβ.trans (evalDerivationEqDerivation _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg hMap_302 hE
  rw [map_mul, map_pow, ← aevalIdentity_11 (fun _ : σ => n) hMap_302, ← aevalIdentity_11 (fun _ : ζ => n) hMap_302] at e
  rw [wittVectorIffCoeff.1 hWittVectorIdentity 0 hn,
    evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) _ (fun l j hj => wittVectorIffCoeff.1 (hx (.inl l)) j hj),
    evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) _ (fun i j hj => wittVectorIffCoeff.1 (hZS i) j hj)]
  exact e

end ExplicitBounds.elimIdentity_128
