import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.AbcPolynomialMethod.Specialization.RootCondition

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.NumberFieldAbelianVarietyCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def elimInProof_46 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : Pt p ι S) (Z : φ → Pt p ζ S)
    (β : φ → WittVector p S) : Pt p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem wittVectorIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (mvPolynomialInProof_13 c x P) =
      mvPolynomialInProof_13 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (mvPolynomialInProof_13 c x) =
      mvPolynomialInProof_13 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPolynomialInProof_13]
    · intro v
      cases v <;> simp [mvPolynomialInProof_13]
  exact RingHom.congr_fun h P

private theorem wittVectorIdentity_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (mvPolynomialInProof_13 c x P) = WittVector.truncate n (mvPolynomialInProof_13 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (mvPolynomialInProof_13 c x) =
      (WittVector.truncate n).comp (mvPolynomialInProof_13 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPolynomialInProof_13]
    · intro v
      cases v <;> simp [mvPolynomialInProof_13, h]
  exact RingHom.congr_fun e P

private theorem wittVectorIdentity_35 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]

private theorem wittVectorIdentity_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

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
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalMvPolynomial c x 0 a = mvPolynomialInProof_13 c x
        (a.coeff 0) := by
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
    simp only [aevalIdentity, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem wittVectorIdentity_24 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) x : _ →+* S)
        (mvPolynomialInProof_13
          (fun g => WittVector.map
            (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (c g))
          (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) P)) := by
  rw [wittVectorEqDerivation_2]
  apply wittVectorIdentity_30
  intro l
  rw [wittVectorIffCoeff]
  intro j hj
  simp only [aevalIdentity, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (depEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem elimIdentity_41 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : Pt p ι A) (Z : φ → Pt p ζ A) (β : φ → WittVector p A) :
    Pt.map g (elimInProof_46 x Z β) =
      elimInProof_46 (Pt.map g x) (fun f => Pt.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem wittVectorNeDerivation {γ σ ν ζ φ : Type} (ℬ : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (hW : ℬ.W =
    Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S),
      (mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (ResidueGeometry.PrimeFieldClosure p) Ω)
      (x₀ : Pt p (σ ⊕ ν) Ω) (Z₀ : φ → Pt p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        evalMvPolynomial (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        evalMvPolynomial
            (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (ResidueGeometry.PrimeFieldClosure p) _ (elimInProof_46 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
          (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
          (mvPolynomialInProof_13 c' x ℬ.D).coeff 0 ≠ 0 → evalMvPolynomial c' x Θ ℬ.W = 0 →
          (∀ f i, mvPolynomialInProof_13 c' x ℬ.D * Z f i = evalMvPolynomial c' x Θ (ℬ.z f i)) →
          (∀ f, mvPolynomialInProof_13 c' x ℬ.D * β f = evalMvPolynomial c' x Θ (ℬ.β f)) →
          ev (ResidueGeometry.PrimeFieldClosure p) _ (elimInProof_46 x Z β) G = 0 := by
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n),
      (mvPolynomialInProof_13
        (fun g => WittVector.map
          (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S),
      (mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x ℬ.D).coeff 0 =
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittVectorIffCoeff.1 (wittVectorIdentity_24 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : logDetGt = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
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
  have hDerivationIdentity : (mvPolynomialInProof_13 c₀ x₀ ℬ.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (wittVectorEqDerivation_2 i₀ c (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := mvPolynomialInProof_13 c₀ x₀ ℬ.D)
    (by rw [hDerivationIdentity, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = mvPolynomialInProof_13 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → Pt p ζ (Localization.Away logDetGt) := fun f i =>
    ↑u⁻¹ * mvPolynomialInProof_13 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away logDetGt) := fun f =>
    ↑u⁻¹ * mvPolynomialInProof_13 c₀ x₀ ((ℬ.β f).coeff 0)
  have dependsOnInProof_13 : ∀ f i, mvPolynomialInProof_13 c₀ x₀ ℬ.D * Z₀ f i = mvPolynomialInProof_13 c₀ x₀ ((ℬ.z f i).coeff 0) :=
      fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, mvPolynomialInProof_13 c₀ x₀ ℬ.D * β₀ f = mvPolynomialInProof_13 c₀ x₀ ((ℬ.β f).coeff 0) :=
      fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  let alg : Algebra (ResidueGeometry.PrimeFieldClosure p) Ω₀ :=
    (ι₀.comp (algebraMap (ResidueGeometry.PrimeFieldClosure p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResidueGeometry.PrimeFieldClosure p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := hInjectiveEqAlgebraMap_2
  have hSpecNeWittVector : ∀ P, mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (mvPolynomialInProof_13 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have logHeightLeFinrank : ∀ Q, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [aevalIdentity_11]
    change j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p))) Q) = _
    rw [aevalIdentity_11, depEqQ]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, Pt.map (j₀ : _ →+* Ω₀) x₀,
    fun f => Pt.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (hMulLeAdd ((logHeightLeFinrank a).symm.trans (hab.trans (logHeightLeFinrank b))))
  · rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationIdentity]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  · intro f i
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnInProof_13 f i, map_mul]
    rfl
  · intro f
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (ResidueGeometry.PrimeFieldClosure p) _ (elimInProof_46 x₀ Z₀ β₀) G = 0 := by
    apply hMulLeAdd
    rw [map_zero, ← aevalIdentity_11, elimIdentity_41]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD hMonic hZImpl hβ
  have hΘ : Θ = 0 := by rwa [hW, evalMvPolynomial, Polynomial.eval₂_X] at hMonic
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  let hMap_299 := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S :=
    IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := fun a =>
    IsLocalization.lift_eq _ a
  have finsuppSingle_55 : ∀ r, ψ (algebraMap (ResidueGeometry.PrimeFieldClosure p) (Localization.Away logDetGt) r) =
      algebraMap (ResidueGeometry.PrimeFieldClosure p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n),
      hψ]
    exact hMap_299.commutes r
  let hMap_302 : Localization.Away logDetGt →ₐ[ResidueGeometry.PrimeFieldClosure p] S := { ψ with commutes' := finsuppSingle_55 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    intro l
    rw [wittVectorIffCoeff]
    intro j hj
    have hu : (aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalIdentity, hj]
    change _ = hMap_302 (i₀ ((aevalIdentity p (fun _ : σ ⊕ ν => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g))
      (Pt.map (hMap_302 : _ →+* S) x₀) P = WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 hMap_302 c x₀ P).symm
  have htrImpl : ∀ P, WittVector.truncate n
      (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact wittVectorIdentity_30 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (Z₀ f i) =
        WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnInProof_13 f i]
    exact wittVectorIdentity_35 n hD (htrImpl ℬ.D) (htrImpl _) ((hZImpl f i).trans (evalDerivationEqDerivation _ _ _)) h'
  have hWittVectorIdentity : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (β₀ f) =
        WittVector.map (hMap_302 : _ →+* S) (mvPolynomialInProof_13 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact wittVectorIdentity_35 n hD (htrImpl ℬ.D) (htrImpl _) ((hβ f).trans (evalDerivationEqDerivation _ _ _)) h'
  have e := congrArg hMap_302 hE
  rw [map_zero, ← aevalIdentity_11, elimIdentity_41] at e
  rw [← e]
  refine evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact wittVectorIffCoeff.1 (hx l) j hj
  · exact wittVectorIffCoeff.1 (hZS f i) j hj
  · exact wittVectorIffCoeff.1 (hWittVectorIdentity f) j hj

end ExplicitBounds.NumberFieldAbc.NumberFieldAbelianVarietyCondition
