import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.AbcPolynomialMethod.GrowthSteps.WittVectorWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps.IsUnitIffExistsInvProdToListTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem derivationIdentity_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mvPolynomialInProof_13 c x) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvPolynomialInProof_13]
  · intro i; cases i <;> simp [mvPolynomialInProof_13]

theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvPolynomialInProof_13 c x f) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationIdentity_2]; rfl

theorem elimIdentity (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalMvPolynomial c x Θ a) = evalMvPolynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalMvPolynomial, Polynomial.hom_eval₂, derivationIdentity_2]

theorem mvPolynomialAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCondition_3 I c) : AevalCondition_3 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v) :
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimIdentity, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimIdentity, ← map_mul, h3 f]

end General

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem wittVectorIdentity_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorIdentity_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem isUnitInProof_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem truncatedWittVectorCoeff {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : SharpInequalityReduction.CoeffCondition_7 n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem wittVectorIdentity_29 {n : ℕ} {a b : WittVector p R} (h : SharpInequalityReduction.CoeffCondition_7 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def polynomialMvPolynomial_26 (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def polynomialMvPolynomial_32 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPolynomial_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (polynomialMvPolynomial_26 q).get i * Polynomial.C (Ring.inverse ((polynomialMvPolynomial_26 q).get i).leadingCoeff)

def polynomialMvPolynomial_7 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPolynomial_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, polynomialMvPolynomial_32 q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem getDvdQ (i : Fin (polynomialMvPolynomial_26 q).length) : (polynomialMvPolynomial_26 q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem irreducibleGet (i : Fin (polynomialMvPolynomial_26 q).length) :
    Irreducible ((polynomialMvPolynomial_26 q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem isUnitGet (hq : q.Monic) (i : Fin (polynomialMvPolynomial_26 q).length) :
    IsUnit ((polynomialMvPolynomial_26 q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := getDvdQ i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem isUnitPolynomial (hq : q.Monic) (i : Fin (polynomialMvPolynomial_26 q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((polynomialMvPolynomial_26 q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnitGet hq i).unit ▸
    (isUnitGet hq i).unit⁻¹.isUnit)

theorem monicInProof_5 (hq : q.Monic) (i : Fin (polynomialMvPolynomial_26 q).length) :
    (polynomialMvPolynomial_32 q i).Monic := by
  have hu := isUnitGet hq i
  unfold polynomialMvPolynomial_32 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem irreducibleInProof_5 (hq : q.Monic) (i : Fin (polynomialMvPolynomial_26 q).length) :
    Irreducible (polynomialMvPolynomial_32 q i) :=
  (associated_mul_unit_right ((polynomialMvPolynomial_26 q).get i) _ (isUnitPolynomial hq i)).irreducible_iff.mp
    (irreducibleGet i)

theorem prodEqQ (hq : q.Monic) : ∏ i, polynomialMvPolynomial_32 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monicInProof_5 hq i) hq ?_
  have h1 : Associated (∏ i, polynomialMvPolynomial_32 q i) (∏ i, (polynomialMvPolynomial_26 q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnitPolynomial hq i)
  have h2 : ∏ i, (polynomialMvPolynomial_26 q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, polynomialMvPolynomial_26, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem mulEqQ (hq : q.Monic) (i : Fin (polynomialMvPolynomial_26 q).length) :
    polynomialMvPolynomial_32 q i * polynomialMvPolynomial_7 q i = q := by
  rw [polynomialMvPolynomial_7, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prodEqQ hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem polynomialLeNatDegree {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem mvPolynomialLeTotalDegree_2 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (mvPolynomialInProof_13
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : mvPolynomialInProof_13 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [mvPolynomialInProof_13, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact polynomialLeNatDegree _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem optionEquivLeftLeAdd {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aevalIdentity_87 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducibleInProof_2 {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hback : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hNeInProof : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hNeInProof
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hback] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hback]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section ExpSymSubmoduleValuationSubringData
variable (k : Type) [Field k] (s n : ℕ)

abbrev ArithmeticCarrier_8 : Type := idealMvPowerSeries k fun _ : Fin s => n

abbrev FractionRingCarrier : Type := FractionRing (ArithmeticCarrier_8 k s n)

def elimInr_2 (hn : 0 < n) (l : Fin s) : elimInr fun _ : Fin s => n := ⟨(l, 0), hn⟩

def depthInProof_2 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] ArithmeticCarrier_8 k s n :=
  rename (elimInr_2 s n hn)

def mvPolynomialInProof_445 : ArithmeticCarrier_8 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : elimInr (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem mvPolynomialEqRingHom (hn : 0 < n) :
    (mvPolynomialInProof_445 k s n).toRingHom.comp (depthInProof_2 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (mvPolynomialInProof_445 k s n).comp (depthInProof_2 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, depthInProof_2, rename_X, mvPolynomialInProof_445, aeval_X]
      simp [elimInr_2]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem injectiveDepth (hn : 0 < n) : Function.Injective (depthInProof_2 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [elimInr_2] using congrArg (fun v : elimInr (fun _ : Fin s => n) => v.1.1) h

def mvPolynomialInProof_219 (hn : 0 < n) : MvPolynomial (Fin s) k →+* FractionRingCarrier k s n :=
  (algebraMap (ArithmeticCarrier_8 k s n) (FractionRingCarrier k s n)).comp (depthInProof_2 k s n hn).toRingHom

def polynomialInProof_17 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (polynomialMvPolynomial_26 q).length) : Polynomial (FractionRingCarrier k s n) :=
  (polynomialMvPolynomial_32 q i).map (mvPolynomialInProof_219 k s n hn)

theorem irreduciblePolynomial {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (polynomialMvPolynomial_26 q).length) : Irreducible (polynomialInProof_17 k s n q hn i) := by
  rw [polynomialInProof_17, mvPolynomialInProof_219, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monicInProof_5 hq i).map _)).mp
    (irreducibleInProof_2 _ _ (mvPolynomialEqRingHom k s n hn) (monicInProof_5 hq i)
      (irreducibleInProof_5 hq i))

end ExpSymSubmoduleValuationSubringData

section PrimeCharPCondition_18
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p))

def mvPolynomialSubfield_3 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (PrimeFieldClosure p) :=
  mvPolynomialInProof_13 (fun g => C ((c g).coeff 0)) X

def mvPolynomialSubfield_2 : MvPolynomial (Fin s) (PrimeFieldClosure p) := mvPolynomialSubfield_3 (s := s) c 𝓜.dl

def polynomialMvPolynomial_12 : Polynomial (MvPolynomial (Fin s) (PrimeFieldClosure p)) := 𝓜.W.map (mvPolynomialSubfield_3 c)

theorem monicInProof_6 : (polynomialMvPolynomial_12 𝓜 c).Monic := 𝓜.monic.1.map _

theorem mvPolynomialEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) :
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem derivationIdentity_44 {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvPolynomialInProof_13 (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (mvPolynomialSubfield_3 c f) := by
  have h := wittVectorEqDerivation (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [mvPolynomialEqAlgebraMap_3] at h
  rw [mvPolynomialSubfield_3]
  exact h.symm

theorem algebraMapEqMvPolynomial_2 {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalMvPolynomial (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (mvPolynomialSubfield_3 c)).map (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalMvPolynomial, mvPolynomialSubfield_3, derivationIdentity_2,
      mvPolynomialEqAlgebraMap_3]
  rfl

abbrev wittVector_42 (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)

theorem wittVectorEqAlgebraMap (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] :
    WittVector.constantCoeff ∘ wittVector_42 c S = fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def levelMapImpl {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S) :
    MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S :=
  aeval fun l => (T l).coeff 0

theorem derivationEqEval {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (mvPolynomialInProof_13 (wittVector_42 c S) T f).coeff 0 = levelMapImpl T (mvPolynomialSubfield_3 c f) := by
  have h := wittVectorEqDerivation WittVector.constantCoeff (wittVector_42 c S) T f
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapImpl T (X l) := by
    funext l; simp [levelMapImpl]
  rw [← WittVector.constantCoeff_apply, h, hx, derivationIdentity_44]

theorem wittVectorEqLevelMap {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (T : Pt p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalMvPolynomial (wittVector_42 c S) T θ a).coeff 0 =
      ((a.map (mvPolynomialSubfield_3 c)).map (levelMapImpl T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval
        (θ.coeff 0) := by
  have h := elimIdentity WittVector.constantCoeff (wittVector_42 c S) T θ a
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapImpl T (X l) := by
    funext l; simp [levelMapImpl]
  rw [← WittVector.constantCoeff_apply, h, hx, algebraMapEqMvPolynomial_2, WittVector.constantCoeff_apply]

variable {c}

theorem coeffIdentity_26 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F] (T : Pt p (Fin s) F) (r :
        F)
    (hd : levelMapImpl T (mvPolynomialSubfield_2 𝓜 c) ≠ 0)
    (hr : ((polynomialMvPolynomial_12 𝓜 c).map (levelMapImpl T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : Pt p Φ F), Θ.coeff 0 = r ∧ IsPointWittVectorCondition 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  have hsatImpl : AevalCondition_3 I (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) :=
    mvPolynomialAeval_2 ((algebraMap (PrimeFieldClosure p) F).comp WittVector.constantCoeff) hc
  have hValueNeZero_26 : IsUnit (mvPolynomialInProof_13 (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0))
      (fun l => levelMapImpl T (X l)) 𝓜.dl) := by
    rw [derivationIdentity_44]; exact hd.isUnit
  have hPolynomialGtAlgebraMap : evalMvPolynomial
      (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) (fun l => levelMapImpl T (X l)) r
      𝓜.W = 0 := by
    rw [algebraMapEqMvPolynomial_2]; exact hr
  have hderImpl := (hM F _ _ r (fun f => ↑hValueNeZero_26.unit⁻¹ * evalMvPolynomial (fun g => algebraMap (PrimeFieldClosure p) F
    ((c g).coeff 0)) (fun l => levelMapImpl T (X l)) r (𝓜.el f)) hsatImpl hValueNeZero_26 hPolynomialGtAlgebraMap
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [algebraMapEqMvPolynomial_2] at hderImpl
  obtain ⟨Θ, hΘ, hFrameIdentity_4⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p F 1 (𝓜.W.map (mvPolynomialInProof_13
      (wittVector_42 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalMvPolynomial (wittVector_42 c F) T _ 𝓜.W).coeff 0 = 0
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalMvPolynomial (wittVector_42 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hderImpl)
  have hdl : IsUnit (mvPolynomialInProof_13 (wittVector_42 c F) T 𝓜.dl) :=
    isUnitInProof_8 (by rw [derivationEqEval]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalMvPolynomial (wittVector_42 c F) T Θ (𝓜.el f),
    (hFrameIdentity_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def wittVectorCoeff_2 {F : Type} [CommRing F] (n : ℕ) (T : Pt p (Fin s) F) : Pt p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem pderivEqAeval {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F]
    {T : Pt p (Fin s) F} {Θ : WittVector p F} {v : Pt p Φ F} (h : IsPointWittVectorCondition 𝓜 p c T Θ v) :
    ∃ (carrierInProof : WittVector p F) (v' : Pt p Φ F), IsPointWittVectorCondition 𝓜 p c (wittVectorCoeff_2 n T) carrierInProof v' ∧
      carrierInProof.coeff 0 = Θ.coeff 0 ∧ ∀ f, SharpInequalityReduction.CoeffCondition_7 n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  obtain ⟨hdl, hW, hOneIdentity_13⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ wittVectorCoeff_2 n T = tr ∘ T := funext fun l =>
    wittVectorIdentity_29 fun j hj => by simp [wittVectorCoeff_2, hj]
  have hsatImpl : AevalCondition_3 I (wittVector_42 c F) :=
    mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) F)) hc
  have oneLeExpExp : ∀ θ a, tr (evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) θ a) =
      tr (evalMvPolynomial (wittVector_42 c F) T θ a) := fun θ a => by
    rw [elimIdentity, elimIdentity, hT]
  have hat : ∀ f, tr (mvPolynomialInProof_13 (wittVector_42 c F) (wittVectorCoeff_2 n T) f) =
      tr (mvPolynomialInProof_13 (wittVector_42 c F) T f) := fun f => by
    rw [wittVectorEqDerivation, wittVectorEqDerivation, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    truncatedWittVectorCoeff h 0 hn
  have hderImpl := (hM _ (wittVector_42 c F) T Θ v hsatImpl hdl hW hOneIdentity_13).1
  obtain ⟨carrierInProof, hCarrierBound, hSubmonoidEqMapZero⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p F n
    (𝓜.W.map (mvPolynomialInProof_13 (wittVector_42 c F) (wittVectorCoeff_2 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply truncatedWittVectorCoeff
      change tr (evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ 𝓜.W) = tr 0
      rw [oneLeExpExp, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (oneLeExpExp Θ _)]
      exact hderImpl.map WittVector.constantCoeff)
  have hDualIdentity : IsUnit (mvPolynomialInProof_13 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl) :=
    isUnitInProof_8 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hCarrierIdentity : tr carrierInProof = tr Θ := wittVectorIdentity_29 hSubmonoidEqMapZero
  refine ⟨carrierInProof,
      fun f => ↑hDualIdentity.unit⁻¹ * evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f),
    ⟨hDualIdentity, by rw [Polynomial.eval_map] at hCarrierBound; exact hCarrierBound,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hSubmonoidEqMapZero 0 hn, fun f => ?_⟩
  apply truncatedWittVectorCoeff
  apply (hdl.map tr).mul_left_cancel
  have e1 : mvPolynomialInProof_13 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualIdentity.unit⁻¹ *
      evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f)) =
        evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f)) =
      tr (evalMvPolynomial (wittVector_42 c F) T Θ (𝓜.el f)) := by
    rw [elimIdentity, elimIdentity, hT, hCarrierIdentity]
  calc tr (mvPolynomialInProof_13 (wittVector_42 c F) T 𝓜.dl) * tr (↑hDualIdentity.unit⁻¹ *
        evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f)) =
        tr (mvPolynomialInProof_13 (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualIdentity.unit⁻¹ *
          evalMvPolynomial (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierInProof (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (evalMvPolynomial (wittVector_42 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (mvPolynomialInProof_13 (wittVector_42 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hOneIdentity_13 f]

end PrimeCharPCondition_18

end ExplicitBounds.NumberFieldAbc.GrowthSteps.IsUnitIffExistsInvProdToListTheory
