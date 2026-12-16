import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace RelativeFormEffectiveFormCondition_2

variable {p : ℕ} {K : Type} [Field K]

theorem aevalIdentity_11 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep (Pt.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [Pt.map, WittVector.map_coeff]

theorem evalIdentity_5 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem wittVectorIdentity_87 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : Pt p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (mvPolynomialWittVector p K z P) = WittVector.truncate n (mvPolynomialWittVector p K z' P) := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem wittVectorEqSubfield [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : Pt p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (mvPolynomialWittVector p K z P) = mvPolynomialWittVector p K (Pt.map f.toRingHom z) P := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem depEqCoeff {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : elimInr dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem wittVectorIdentity_2 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : Pt p ι S) (l : ι) :
    WittVector.truncate n
        (Pt.map (ev K (fun _ : ι => n) z).toRingHom (aevalIdentity p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, Pt.map, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, j.2,
    dite_true]
  exact depEqCoeff _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def aevalIdentityDen : MatrixCoeffCarrier K n α := (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0

abbrev LocalizationAwayCarrier_4 : Type := Localization.Away (aevalIdentityDen p K n den)

def denInProof_2 : Pt p α (LocalizationAwayCarrier_4 p K n den) :=
  Pt.map (IsScalarTower.toAlgHom K (MatrixCoeffCarrier K n α) (LocalizationAwayCarrier_4 p K n den)).toRingHom
    (aevalIdentity p (fun _ : α => n) K)

theorem denEqAlgebraMap :
    (mvPolynomialWittVector p K (denInProof_2 p K n den) den).coeff 0 =
      algebraMap _ (LocalizationAwayCarrier_4 p K n den) (aevalIdentityDen p K n den) := by
  rw [denInProof_2, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl

def wittVectorDen [CharP (LocalizationAwayCarrier_4 p K n den) p] : (WittVector p (LocalizationAwayCarrier_4 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (aevalIdentityDen p K n den)).unit)
    (A := mvPolynomialWittVector p K (denInProof_2 p K n den) den) (by
      rw [denEqAlgebraMap, IsUnit.unit_spec])

def denInProof [CharP (LocalizationAwayCarrier_4 p K n den) p] : Pt p (α ⊕ β) (LocalizationAwayCarrier_4 p K n den) :=
  Sum.elim (denInProof_2 p K n den) fun l =>
    ↑(wittVectorDen p K n den)⁻¹ * mvPolynomialWittVector p K (denInProof_2 p K n den) (num l)

theorem denIdentity_12 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S) :
    ev K (fun _ : α => n) x (aevalIdentityDen p K n den) = (mvPolynomialWittVector p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (wittVectorIdentity_87 n _ x (wittVectorIdentity_2 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl

def denInProof_6 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolynomialWittVector p K x den).coeff 0)) : LocalizationAwayCarrier_4 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (aevalIdentityDen p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, denIdentity_12 p K n den hn]
    exact h.pow k)

theorem denIdentity_10 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolynomialWittVector p K x den).coeff 0)) (r : MatrixCoeffCarrier K n α) :
    denInProof_6 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [denInProof_6, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem denIdentity_7 [CharP (LocalizationAwayCarrier_4 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : Pt p (α ⊕ β) S) (h : IsUnit ((mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0))
    (hAevalIdentity_6 : ∀ l, mvPolynomialWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ .inl) (num l))
    (A : MatrixCoeffCarrier K n (α ⊕ β)) :
    ev K _ x A = denInProof_6 p K n den hn (x ∘ .inl) h (ev K _ (denInProof p K n den num) A) := by
  set ψ := denInProof_6 p K n den hn (x ∘ .inl) h
  have transcendentalAlgebraMap_9 : ∀ a, WittVector.truncate n (Pt.map ψ.toRingHom (denInProof_2 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : Pt.map ψ.toRingHom (denInProof_2 p K n den) a =
        Pt.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (aevalIdentity p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [Pt.map, denInProof_2, WittVector.map_coeff]
      exact denIdentity_10 p K n den hn _ h _
    rw [e, wittVectorIdentity_2]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (mvPolynomialWittVector p K (denInProof_2 p K n den) P)) =
      WittVector.truncate n (mvPolynomialWittVector p K (x ∘ .inl) P) := fun P => by
    rw [wittVectorEqSubfield]
    exact wittVectorIdentity_87 n _ _ transcendentalAlgebraMap_9 P
  have key : ∀ l, WittVector.truncate n (Pt.map ψ.toRingHom (denInProof p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact transcendentalAlgebraMap_9 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹) *
          WittVector.truncate n (mvPolynomialWittVector p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittVectorDen p K n den) : WittVector p (LocalizationAwayCarrier_4 p K n den)) =
            mvPolynomialWittVector p K (denInProof_2 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : Pt.map ψ.toRingHom (denInProof p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (mvPolynomialWittVector p K (denInProof_2 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← hAevalIdentity_6 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← aevalIdentity_11, evalIdentity_5 n x (Pt.map ψ.toRingHom (denInProof p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomialDegreeModByMonicLt : PrimeCharPCondition_27 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 hAevalIdentity_6 hA
  have hu : IsUnit ((mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (LocalizationAwayCarrier_4 p K n den) :=
    (denInProof_6 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (LocalizationAwayCarrier_4 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hzeroImpl : ev K _ (denInProof p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (aevalIdentityDen p K n den))
      (ev K _ (denInProof p K n den num) A)
    have h1 := congrArg (denInProof_6 p K n den hn _ hu) hrm
    rw [map_mul, ← denIdentity_7 p K n den num hn x hu hAevalIdentity_6 A, hA, zero_mul, denIdentity_10] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h0Impl hSysIdentity
  rw [denIdentity_7 p K n den num hn x' (isUnit_iff_ne_zero.mpr h0Impl) hSysIdentity A, hzeroImpl, map_zero]

end RelativeFormEffectiveFormCondition_2

open RelativeFormEffectiveFormCondition_2 in
theorem truncateInProof_2 : RelativeFormEffectiveFormCondition_2 := fun _ => polynomialDegreeModByMonicLt

end Arithmetic.FixedDegree
