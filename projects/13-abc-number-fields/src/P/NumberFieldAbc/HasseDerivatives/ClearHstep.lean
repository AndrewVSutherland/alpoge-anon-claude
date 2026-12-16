import P.NumberFieldAbc.HasseDerivatives.IsAdmissible
import P.AbcPolynomialMethod.WittCoordinatePolynomials.WittVectorEval

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.WittTaylorExpansion.ModelIdealCondition_3 Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)

private theorem unitsIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    wittVector_13 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (wittVector_13 v u μ) := by
  simp only [wittVector_13, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem mulIdentity_486 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    wittVector_13 (v * w) u μ = wittVector_13 v u μ * wittVector_13 w 1 μ := by
  simp only [wittVector_13, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem mvPolynomialIdentity_138 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.mvPolynomialInProof_81 b D v u f) := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, unitsIdentity_4, map_mul, map_pow]

private theorem mvPolynomialIdentity_180 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b D (v * w) u f = 𝒞.mvPolynomialInProof_81 b D v u f * 𝒞.mvPolynomialInProof_81 b D w 1 f := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, mulIdentity_486, Pi.mul_apply]
  ring

private theorem mvPolynomialIdentity_86 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b (D + D') v u f = 𝒞.mvPolynomialInProof_81 b D v u f * v f.2 ^ D' := by
  simp only [WittVectorData.mvPolynomialInProof_81, pow_add]
  ring

private theorem unitsIdentity_6 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalIdentity inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.elimEvalIdentity inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalIdentity, Sum.elim_inl, WittVectorData.evalIdentity_2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, unitsIdentity_4]
  · simp [WittVectorData.elimEvalIdentity]
  · simp [WittVectorData.elimEvalIdentity]

private theorem mulIdentity_479 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalIdentity inv (v * w) u f i = 𝒞.elimEvalIdentity inv v u f i * 𝒞.elimEvalIdentity inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalIdentity, Sum.elim_inl, WittVectorData.evalIdentity_2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, mulIdentity_486]
  · simp only [WittVectorData.elimEvalIdentity, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [WittVectorData.elimEvalIdentity, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem elimInlEvalIdentity {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittVectorDegrees.AnalyticAtCondition Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WittVectorDegrees.AnalyticAtCondition Ψ 0 m (𝒞.elimEvalIdentity inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalIdentity, Sum.elim_inl, WittVectorData.evalIdentity_2]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [wittVector_13] using hw μ.1
  · simpa [WittVectorData.elimEvalIdentity] using hw (inv f.2)
  · simpa [WittVectorData.elimEvalIdentity] using (hw g).mul (hw (inv f.2))

private theorem mvPolynomialInProof_411 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittVectorDegrees.AnalyticAtCondition Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittVectorDegrees.AnalyticAtCondition Ψ 0 m (𝒞.mvPolynomialInProof_81 b D w 1 f) := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, wittVector_13, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).of_eqImpl (by ring)
end Classes

private abbrev SubfieldCarrier_4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev SubfieldCarrier_3 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def subfieldCarrier_8 (ι : Type) (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) :
    Pt p Φ (SubfieldCarrier_3 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def subfieldCarrier_7 (ι : Type) : Pt p ι (SubfieldCarrier_3 p Φ ι s n) :=
  Pt.map C (aevalIdentity p (fun _ : ι => n) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n))

private theorem subfieldSubfieldCarrier (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (N * asIdealEqP p 1 J)) (f : Φ) :
    WittVectorDegrees.AnalyticAtCondition (addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (subfieldCarrier_8 ι ρ f) :=
  WittVectorDegrees.AnalyticAtCondition.ackMembership.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact mvPolynomialMemAddSubgroup (hρ f j (by omega))

private theorem subfieldSubfieldCarrier_2 (hn : 0 < n) (N : ℝ) (i : ι) :
    WittVectorDegrees.AnalyticAtCondition (addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (subfieldCarrier_7 p Φ s n ι i) :=
  fun j hj => by
    rw [subfieldCarrier_7, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (by omega : j < n),
        one_mul]
    exact addSubgroupMembership_5 _

private theorem subfieldSubmoduleDep (hn : 0 < n) (N : ℝ)
    {z : Pt p ι (SubfieldCarrier_3 p Φ ι s n)}
    (hz : ∀ i, WittVectorDegrees.AnalyticAtCondition (addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ι => n} (hR : R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) :
    ev (PrimeFieldClosure p) _ z R ∈
      (addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ monotoneInProof_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (finsuppIff p hn a k).1 (depIffSupport.1 hR a ha)
    change depInProof_2 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def subfieldInProof_52 : (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[PrimeFieldClosure p] idealMvPowerSeries (PrimeFieldClosure p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (PrimeFieldClosure p) _) X

private theorem subfieldEqMonomial (a : ProjectiveVarietiesCondition fun _ : Φ => n) (r : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) :
    subfieldInProof_52 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem subfieldMemSubmoduleDep_9 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a → H.coeff a = 0)) :
    subfieldInProof_52 p Φ n H ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : asIdealEqP p 1 a ≤ k := by
    rw [finsuppIff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k := by
    rw [depIffSupport]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [subfieldEqMonomial]
  exact mulMemDep (hH a).1 h1

variable (p s n) in
private def coeffImpl (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (J : ProjectiveVarietiesCondition fun _ : Fin s => n)
    (P : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n :=
  subfieldInProof_52 p Φ n ((ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P).coeff J)

private theorem coeffMemMvPolynomial (hn : 0 < n) {N : ℕ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (N * asIdealEqP p 1 J)) {t : ℕ}
    (J : ProjectiveVarietiesCondition fun _ : Fin s => n) (hJImpl : asIdealEqP p 1 J ≤ t) {k : ℕ} {P : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n}
    (hP : P ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) : coeffImpl p s n ρ J P ∈ submoduleDep p _ (PrimeFieldClosure p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := subfieldSubmoduleDep hn (N : ℝ)
    (fun f => ((subfieldSubfieldCarrier_2 (s := s) hn (N : ℝ) f).mul (subfieldSubfieldCarrier (ι := Φ) hn hρ f)).of_eqImpl
        (by ring)) hP
  refine subfieldMemSubmoduleDep_9 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact depIffSupport.2 fun b hb => ((depIffSupport.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg N))

variable (p s n) in
private def subfieldCarrier_6 {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : ψ × Φ)
    (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalIdentity inv
        (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem subfieldCarrierMembership (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (N * asIdealEqP p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) :
    subfieldCarrier_6 p s n 𝒞 inv b E ρ f R ∈
      (addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WittVectorDegrees.AnalyticAtCondition Ψ 0 (n - 1) (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g) := subfieldSubfieldCarrier hn hρ
  have hEqInProof_34 : (𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using mvPolynomialInProof_411 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have logHeightLeFinrank := subfieldSubmoduleDep hn N (z := subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.elimEvalIdentity inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((subfieldSubfieldCarrier_2 hn N i).mul (elimInlEvalIdentity 𝒞 inv hw f i)).of_eqImpl (by ring)) hR
  unfold subfieldCarrier_6
  simpa only [zero_add] using Ψ.mul hEqInProof_34 logHeightLeFinrank
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

variable (n) in
private def subfieldInProof_64 (v : Pt p Φ S) (y : Pt p ι S) :
    (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PrimeFieldClosure p] S :=
  aevalTower (ev (PrimeFieldClosure p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def subfieldCarrierSubfield (v : Pt p Φ S) (y : Pt p ι S) :
    (SubfieldCarrier_3 p Φ ι s n) →ₐ[PrimeFieldClosure p] IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ (PrimeFieldClosure p) _).comp (mapAlgHom (subfieldInProof_64 n v y))

private theorem idealIdentity_27 (v : Pt p Φ S) (y : Pt p ι S)
    (P : SubfieldCarrier_3 p Φ ι s n) :
    subfieldCarrierSubfield s t v y P = Ideal.Quotient.mk (idealInProof_13 p S s n t)
      (MvPolynomial.map (subfieldInProof_64 n v y : (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem mvPolynomialEqEval_12 (v : Pt p Φ S) (y : Pt p ι S) (P : SubfieldCarrier_4 p Φ s n) :
    subfieldCarrierSubfield s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PrimeFieldClosure p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (subfieldCarrierSubfield (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PrimeFieldClosure p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldInProof_64,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (subfieldIdentity (IsScalarTower.toAlgHom (PrimeFieldClosure p) S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          idealCarrier, Pt.map,
        WittVector.map_coeff, DepWittVectorTheory.aevalIdentityEqZero]
  exact DFunLike.congr_fun h P

private theorem wittVectorEqIdealCarrier (v : Pt p Φ S) (y : Pt p ι S)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : Φ) :
    WittVector.map (subfieldCarrierSubfield s t v y).toRingHom (subfieldCarrier_8 ι ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [subfieldCarrier_8, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact mvPolynomialEqEval_12 v y _

private theorem wittVectorIdentity_72 (v : Pt p Φ S) (y : Pt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (subfieldCarrierSubfield s t v y).toRingHom
        (subfieldCarrier_7 p Φ s n ι i)) =
      WittVector.truncate n (wittVectorIdealCarrier p S s n t (y i)) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, subfieldCarrier_7, Pt.map,
      WittVector.map_coeff,
    DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldInProof_64,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl

private theorem subfieldIdentity_5 {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowInProof n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (P : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) :
    ev (PrimeFieldClosure p) _ v' P = subfieldCarrierSubfield s t v v
        (ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P) := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun g => ?_) P
  rw [DepWittVectorTheory.wittVectorIffCoeff.2 (hv' g)]
  simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [wittVectorIdentity_72, wittVectorEqIdealCarrier]

private theorem subfieldIdentity_6 (v : Pt p Φ S)
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) :
    subfieldInProof_64 n v v H = ev (PrimeFieldClosure p) _ v (subfieldInProof_52 p Φ n H) := by
  have h : subfieldInProof_64 n v v = (ev (PrimeFieldClosure p) _ v).comp (subfieldInProof_52 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldInProof_64, subfieldInProof_52, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldInProof_64, subfieldInProof_52, aevalTower_X, depEqCoeff]
  exact DFunLike.congr_fun h H

private theorem mvPolynomialEqAlgebraMap_9 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowInProof n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (f : ψ × Φ) (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    mvPolynomialIteratedPreimage (𝒞.mvPolynomialInProof_81 b E v'
        (fun j => Units.map (wittVectorIdealCarrier p S s n t :
            WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) R
        (𝒞.elimEvalIdentity inv v'
          (fun j => Units.map (wittVectorIdealCarrier p S s n t :
              WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) =
      algebraMap S (IdealCarrier p S s n t) ((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0 ^ p ^ (n - 1)) *
        subfieldCarrierSubfield s t v (𝒞.elimEvalIdentity inv v u f) (subfieldCarrier_6 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := subfieldCarrierSubfield s t v (𝒞.elimEvalIdentity inv v u f) with hΨ
  set w := wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) with starInProof_8
  set u' := fun j =>
    Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => wittVectorEqIdealCarrier v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (IdealCarrier p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.mvPolynomialInProof_81 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0) *
        Ψ ((𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.mvPolynomialInProof_81 b E v' u' f).coeff 0 =
        (𝒞.mvPolynomialInProof_81 b E ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← mvPolynomialIdentity_138, ← mvPolynomialIdentity_138]
      refine congrArg (fun x => 𝒞.mvPolynomialInProof_81 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, mvPolynomialIdentity_180, WittVector.mul_coeff_zero, hu', mvPolynomialIdentity_138, wittVectorIdealCarrier, WittVector.map_coeff,
        ← hw, ← h1,
      mvPolynomialIdentity_138, WittVector.map_coeff]
    rfl
  have he : ev (PrimeFieldClosure p) _ (𝒞.elimEvalIdentity inv v' u' f) R =
      Ψ (ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalIdentity inv
          (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.elimEvalIdentity inv v' u' f i) =
        WittVector.truncate n (𝒞.elimEvalIdentity inv
            ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f i) := by
      rw [← unitsIdentity_6, ← unitsIdentity_6]
      refine congrArg (fun x => 𝒞.elimEvalIdentity inv x _ f i) (funext fun g => ?_)
      exact DepWittVectorTheory.wittVectorIffCoeff.2 (hv' g)
    rw [e1, mulIdentity_479, map_mul, hu', unitsIdentity_6]
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorIdentity_72]
    congr 1
    all_goals first | rfl | rw [unitsIdentity_6] | rw [← hw, ← h1, unitsIdentity_6]
  rw [mvPolynomialIteratedPreimage, hg, he, subfieldCarrier_6, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def subfieldInProof_81 (ζ : Type) : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Option Φ => n) →ₐ[PrimeFieldClosure p] idealMvPowerSeries (PrimeFieldClosure p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (PrimeFieldClosure p) _ fun o => aevalIdentity p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr o)

private theorem subfieldIdentity_12 {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : Pt p (ζ ⊕ Option Φ) S)
    (X : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Option Φ => n) :
    ev (PrimeFieldClosure p) _ z (subfieldInProof_81 p n ζ X) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PrimeFieldClosure p) _ z).comp (subfieldInProof_81 p n ζ) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, subfieldInProof_81, depEqCoeff]
    rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X

private theorem subfieldMemSubmoduleDep_8 {ζ : Type} (hn : 0 < n) {X : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c) : subfieldInProof_81 p n ζ X ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c := by
  have h : aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittVectorDegrees.mvPolynomialInProof_14 (PrimeFieldClosure p) fun v : elimInr (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ a)
      (fun v : elimInr (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [DepWittVectorTheory.aevalIdentityIdentity v.2]
      exact WittVectorDegrees.mvPolynomialMembership_2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (finsuppIff p hn a c).1 (depIffSupport.1 hX a ha))
  have e : subfieldInProof_81 p n ζ X = aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupport]
  intro b hb
  rw [finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem wittVectorEqCoeff_16 [Finite Φ] (clear : PrimeCharPCondition_8) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a → H.coeff a = 0)) :
    ∃ R' : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
        ev (PrimeFieldClosure p) _ (𝒞.elimEvalIdentity inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          subfieldInProof_64 n v (𝒞.elimEvalIdentity inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) (hh : h ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c) =>
      clear p (PrimeFieldClosure p) Φ n c h hn hh
  choose unpairPair hDegreeLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * subfieldInProof_81 p n ζ (unpairPair (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : asIdealEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k := by
      rw [depIffSupport]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := subfieldMemSubmoduleDep_8 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupport.2 fun b hb => le_of_eq (depIffSupport_2.1 (hDegreeLeMul (H.coeff a) (hH a).1) b hb))
    simpa using mulMemDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjectiveVarietiesCondition fun _ : ζ ⊕ Option Φ => n) (r : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n),
        subfieldInProof_64 n v (𝒞.elimEvalIdentity inv v u f) (monomial a r) =
          ev (PrimeFieldClosure p) _ v r * ev (PrimeFieldClosure p) _ (𝒞.elimEvalIdentity inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (PrimeFieldClosure p) (fun _ : Φ => n) v).toRingHom
          (fun x : elimInr (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.elimEvalIdentity inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.elimEvalIdentity inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, subfieldIdentity_12, e, hSubalgebraEnd _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem uniformBoundsLeCard {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hcastInProof y))
  have hidImpl : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hidImpl 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hitImpl _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

private theorem wittVectorEqAeval (T : Pt p (Fin s) S) (N : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) :
    ev (PrimeFieldClosure p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) N =
      Ideal.Quotient.mk _ (ev (PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) N) := by
  have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
      Pt.map (Ideal.Quotient.mkₐ (PrimeFieldClosure p) (idealInProof_13 p S s n t) :
        (idealMvPowerSeries S fun _ : Fin s => n) →+* IdealCarrier p S s n t) (Pt.map C T + aevalIdentity p _ S) := by
    rw [Pt.addIdentity_41]
    congr 1
  rw [e, ← subfieldIdentity, Ideal.Quotient.mkₐ_eq_mk]

private theorem subfieldIdentity_17 (T : Pt p (Fin s) S) (N : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)
    (J : ProjectiveVarietiesCondition fun _ : Fin s => n) :
    (ev (PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) N).coeff J = ev (PrimeFieldClosure p) _ T (D p _ J N) := by
  classical
  rw [aevalIdentity_10 (Pt.map C T) (aevalIdentity p _ S) N (s := insert J (isRelPrimeBind p _ (PrimeFieldClosure p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem clearHstep : WittVectorCondition_4 := by
  intro clear a G G' hstepImpl wittVector_9 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨elimPos, hcomp, hbdImpl⟩ := hvalid
  obtain ⟨N, hMulBound_25, hN⟩ := wittVector_9 γ Φ Unit s 𝓜 I g elimPos hcomp hbdImpl
  refine ⟨n * N * t, uniformBoundsLeCard hstepImpl hMulBound_25, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hdefImpl⟩ := hN p (PrimeFieldClosure p) n (t + 1) c hn hc
  have hLamBound_4 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((N : ℝ) * asIdealEqP p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hSubfieldWittVector_2 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v → ∃ (carrierInProof : WittVector p (IdealCarrier p S s n t))
        (v' : Pt p Φ (IdealCarrier p S s n t)),
        IsPointWittVectorCondition 𝓜 p c ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierInProof v' ∧
        ∀ g, rowInProof n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
          wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g) := by
    intro S _ _ T Θ v hptImpl
    have hc' : ∀ g, wittVectorIdealCarrier p S s n t (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) =
        WittVector.map (algebraMap (PrimeFieldClosure p) (IdealCarrier p S s n t)) (c g) := fun g => by
      ext j
      simp only [wittVectorIdealCarrier, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PrimeFieldClosure p) S (IdealCarrier p S s n t) _).symm
    have hWiIdentity := isPointGt 𝓜 (wittVectorIdealCarrier p S s n t) hptImpl
    simp only [hc'] at hWiIdentity
    have hValuationEqValuationUnit : ∀ J' : ProjectiveVarietiesCondition fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ asIdealEqP p 1 J' →
        ev (PrimeFieldClosure p) _ (idealCarrier p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [idealCarrierEqIdeal, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hdefImpl (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
      (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hWiIdentity hValuationEqValuationUnit
  refine ⟨fun J P => coeffImpl p s n ρ J P, fun J hJImpl => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := coeffMemMvPolynomial hn hLamBound_4 J hJImpl hP
    refine depIffSupport.2 fun b hb => ((depIffSupport.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hSubalgebraEndMembership⟩ := hP f
    have hY := subfieldCarrierMembership (s := s) hn hLamBound_4 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        submoduleDep p _ (PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a →
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨depIffSupport.2 fun b hb => ((depIffSupport.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hUnivIdentity_3, hClear_2⟩ := wittVectorEqCoeff_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivIdentity_3, ?_⟩
    intro S _ _ T Θ v u hptImpl
    obtain ⟨carrierInProof, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptImpl
    have hform := hSubalgebraEndMembership (IdealCarrier p S s n t) _ carrierInProof v'
      (fun j => Units.map (wittVectorIdealCarrier p S s n t :
          WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) hpt'
    rw [subfieldIdentity_5 v hv', mvPolynomialEqAlgebraMap_9 hn 𝒞 𝓜.inv b E v u hv' f R, idealIdentity_27,
      idealIdentity_27, ← idealEqAlgebraMap, ← map_mul] at hform
    have hcoeff := coeffIdentity_18 hform hJImpl
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        subfieldIdentity_6] at hcoeff
    have hh := (elimPos (WittVector p S) _ T Θ v (wittVectorGt _ hc) hptImpl.1 hptImpl.2.1 hptImpl.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hpowImpl : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (PrimeFieldClosure p) _ v (subfieldInProof_52 p Φ n _) = _
    rw [hcoeff, mvPolynomialIteratedPreimage, hClear_2 S v u, mvPolynomialIdentity_86, WittVector.mul_coeff_zero, hpowImpl]
    linear_combination (-((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0 ^ p ^ (n - 1) *
      subfieldInProof_64 n v (𝒞.elimEvalIdentity 𝓜.inv v u f)
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro submoduleInProof_35 P P' hprodImpl S _ _ T Θ v hptImpl
    obtain ⟨carrierInProof, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptImpl
    have h := hprodImpl _ _ carrierInProof v' hpt'
    rw [subfieldIdentity_5 v hv', subfieldIdentity_5 v hv', ← map_mul, wittVectorEqAeval, idealIdentity_27] at h
    have hcoeff := coeffIdentity_18 h hJImpl
    rw [subfieldIdentity_17, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, subfieldIdentity_6, subfieldIdentity_6]
    rfl

end Arithmetic.V.GrowthSteps
