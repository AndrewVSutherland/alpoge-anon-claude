import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.WittVectorEval

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberFieldAbc.WittTaylorExpansion
  NumberFieldAbc.WittTaylorExpansion.ModelIdealCondition_3 NumberFieldAbc.WittTaylorExpansion.FiltrationWeightTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace TruncClassesTheory

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)

theorem unitsIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    wittVector_13 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (wittVector_13 v u μ) := by
  simp only [wittVector_13, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem mulIdentity_486 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    wittVector_13 (v * w) u μ = wittVector_13 v u μ * wittVector_13 w 1 μ := by
  simp only [wittVector_13, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem mvPolynomialIdentity_138 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.mvPolynomialInProof_81 b D v u f) := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, unitsIdentity_4, map_mul, map_pow]

theorem mvPolynomialIdentity_180 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b D (v * w) u f = 𝒞.mvPolynomialInProof_81 b D v u f * 𝒞.mvPolynomialInProof_81 b D w 1 f := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, mulIdentity_486, Pi.mul_apply]
  ring

theorem mvPolynomialIdentity_86 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolynomialInProof_81 b (D + D') v u f = 𝒞.mvPolynomialInProof_81 b D v u f * v f.2 ^ D' := by
  simp only [WittVectorData.mvPolynomialInProof_81, pow_add]
  ring

theorem unitsIdentity_6 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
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

theorem mulIdentity_479 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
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

theorem elimInlEvalIdentity {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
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

theorem mvPolynomialInProof_411 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittVectorDegrees.AnalyticAtCondition Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittVectorDegrees.AnalyticAtCondition Ψ 0 m (𝒞.mvPolynomialInProof_81 b D w 1 f) := by
  simp only [WittVectorData.mvPolynomialInProof_81, WittVectorData.mvPolynomialInProof_4, wittVector_13, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).of_eqImpl (by ring)
end Classes

abbrev SubfieldCarrier_4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Fin s => n

abbrev SubfieldCarrier_3 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def subfieldCarrier_8 (ι : Type) (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) :
    Pt p Φ (SubfieldCarrier_3 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def subfieldCarrier_7 (ι : Type) : Pt p ι (SubfieldCarrier_3 p Φ ι s n) :=
  Pt.map C (aevalIdentity p (fun _ : ι => n) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n))

theorem subfieldSubfieldCarrier (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (N * asIdealEqP p 1 J)) (f : Φ) :
    WittVectorDegrees.AnalyticAtCondition (WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (subfieldCarrier_8 ι ρ f) :=
  WittVectorDegrees.AnalyticAtCondition.ackMembership.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact WittTaylorExpansion.FiltrationWeightTheory.mvPolynomialMemAddSubgroup (hρ f j (by omega))

theorem subfieldSubfieldCarrier_2 (hn : 0 < n) (N : ℝ) (i : ι) :
    WittVectorDegrees.AnalyticAtCondition (WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (subfieldCarrier_7 p Φ s n ι i) :=
  fun j hj => by
    rw [subfieldCarrier_7, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (by omega : j < n),
        one_mul]
    exact WittTaylorExpansion.FiltrationWeightTheory.addSubgroupMembership_5 _

theorem subfieldSubmoduleDep (hn : 0 < n) (N : ℝ)
    {z : Pt p ι (SubfieldCarrier_3 p Φ ι s n)}
    (hz : ∀ i, WittVectorDegrees.AnalyticAtCondition (WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ι => n} (hR : R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) :
    ev (PrimeFieldClosure p) _ z R ∈
      (WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ WittTaylorExpansion.FiltrationWeightTheory.monotoneInProof_15
      WittTaylorExpansion.FiltrationWeightTheory.algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (WittTaylorExpansion.FiltrationWeightTheory.finsuppIff p hn a k).1 (depIffSupport.1 hR a ha)
    change WittTaylorExpansion.FiltrationWeightTheory.depInProof_2 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def subfieldInProof_52 : (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[PrimeFieldClosure p] idealMvPowerSeries (PrimeFieldClosure p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (PrimeFieldClosure p) _) X

theorem subfieldEqMonomial (a : ProjectiveVarietiesCondition fun _ : Φ => n) (r : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) :
    subfieldInProof_52 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem subfieldMemSubmoduleDep_9 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittTaylorExpansion.FiltrationWeightTheory.depInProof_2 p a → H.coeff a = 0)) :
    subfieldInProof_52 p Φ n H ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : asIdealEqP p 1 a ≤ k := by
    rw [WittTaylorExpansion.FiltrationWeightTheory.finsuppIff p hn]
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
def coeffImpl (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (J : ProjectiveVarietiesCondition fun _ : Fin s => n)
    (P : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n :=
  subfieldInProof_52 p Φ n ((ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P).coeff J)

theorem coeffMemMvPolynomial (hn : 0 < n) {N : ℕ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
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
def subfieldCarrier_6 {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : ψ × Φ)
    (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalIdentity inv
        (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R

theorem subfieldCarrierMembership (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (N * asIdealEqP p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) :
    subfieldCarrier_6 p s n 𝒞 inv b E ρ f R ∈
      (WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := WittTaylorExpansion.FiltrationWeightTheory.addSubgroupLeRfl (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, WittVectorDegrees.AnalyticAtCondition Ψ 0 (n - 1) (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g) := subfieldSubfieldCarrier hn hρ
  have hEqInProof_34 : (𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    WittTaylorExpansion.FiltrationWeightTheory.powMembership_3 Ψ
        (by simpa using mvPolynomialInProof_411 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have logHeightLeFinrank := subfieldSubmoduleDep hn N (z := subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.elimEvalIdentity inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((subfieldSubfieldCarrier_2 hn N i).mul (elimInlEvalIdentity 𝒞 inv hw f i)).of_eqImpl (by ring)) hR
  unfold subfieldCarrier_6
  simpa only [zero_add] using Ψ.mul hEqInProof_34 logHeightLeFinrank
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

variable (n) in
def subfieldInProof_64 (v : Pt p Φ S) (y : Pt p ι S) :
    (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PrimeFieldClosure p] S :=
  aevalTower (ev (PrimeFieldClosure p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def subfieldCarrierSubfield (v : Pt p Φ S) (y : Pt p ι S) :
    (SubfieldCarrier_3 p Φ ι s n) →ₐ[PrimeFieldClosure p] WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ (PrimeFieldClosure p) _).comp (mapAlgHom (subfieldInProof_64 n v y))

theorem idealIdentity_27 (v : Pt p Φ S) (y : Pt p ι S)
    (P : SubfieldCarrier_3 p Φ ι s n) :
    subfieldCarrierSubfield s t v y P = Ideal.Quotient.mk (WittTaylorExpansion.ModelIdealCondition_3.idealInProof_13 p S s n t)
      (MvPolynomial.map (subfieldInProof_64 n v y : (idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem mvPolynomialEqEval_12 (v : Pt p Φ S) (y : Pt p ι S) (P : SubfieldCarrier_4 p Φ s n) :
    subfieldCarrierSubfield s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PrimeFieldClosure p) _
          fun f => WittVector.map (algebraMap S (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) =>
            (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (subfieldCarrierSubfield (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PrimeFieldClosure p) _
          fun f => WittVector.map (algebraMap S (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) =>
            (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldInProof_64,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, WittTaylorExpansion.ModelIdealCondition_3.idealEqAlgebraMap]
      exact (subfieldIdentity (IsScalarTower.toAlgHom (PrimeFieldClosure p) S (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        WittTaylorExpansion.ModelIdealCondition_3.idealCarrier, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityEqZero]
  exact DFunLike.congr_fun h P

theorem wittVectorEqIdealCarrier (v : Pt p Φ S) (y : Pt p ι S)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : Φ) :
    WittVector.map (subfieldCarrierSubfield s t v y).toRingHom (subfieldCarrier_8 ι ρ f) =
      WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2 ρ
          (fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g))
              (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) f := by
  rw [subfieldCarrier_8, map_add, map_one, WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact mvPolynomialEqEval_12 v y _

theorem wittVectorIdentity_72 (v : Pt p Φ S) (y : Pt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (subfieldCarrierSubfield s t v y).toRingHom
      (subfieldCarrier_7 p Φ s n ι i)) = WittVector.truncate n (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (y
          i)) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier, WittVector.map_coeff, subfieldCarrier_7, Pt.map,
    WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, subfieldInProof_64, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        WittTaylorExpansion.ModelIdealCondition_3.idealEqAlgebraMap]
  rfl

theorem subfieldIdentity_5 {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    {v' : Pt p Φ (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)}
    (hv' : ∀ g, SharpInequalityReduction.CoeffCondition_7 n (v' g) (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g) *
      WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2 ρ
          (fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g))
              (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) g))
    (P : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) :
    ev (PrimeFieldClosure p) _ v' P = subfieldCarrierSubfield s t v v
        (ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P) := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun g => ?_) P
  rw [DepWittVectorTheory.wittVectorIffCoeff.2 (hv' g)]
  simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [wittVectorIdentity_72, wittVectorEqIdealCarrier]

theorem subfieldIdentity_6 (v : Pt p Φ S)
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) :
    subfieldInProof_64 n v v H = ev (PrimeFieldClosure p) _ v (subfieldInProof_52 p Φ n H) := by
  have h : subfieldInProof_64 n v v = (ev (PrimeFieldClosure p) _ v).comp (subfieldInProof_52 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldInProof_64, subfieldInProof_52, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldInProof_64, subfieldInProof_52, aevalTower_X, depEqCoeff]
  exact DFunLike.congr_fun h H

theorem mvPolynomialEqAlgebraMap_9 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : Pt p Φ (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)}
    (hv' : ∀ g, SharpInequalityReduction.CoeffCondition_7 n (v' g) (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g) *
      WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2 ρ
          (fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g))
              (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) g))
    (f : ψ × Φ) (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    mvPolynomialIteratedPreimage (𝒞.mvPolynomialInProof_81 b E v'
        (fun j => Units.map (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t :
          WittVector p S →* WittVector p (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) (u j)) f) R
        (𝒞.elimEvalIdentity inv v'
          (fun j => Units.map (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t :
            WittVector p S →* WittVector p (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) (u j)) f) =
      algebraMap S (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t) ((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        subfieldCarrierSubfield s t v (𝒞.elimEvalIdentity inv v u f) (subfieldCarrier_6 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := subfieldCarrierSubfield s t v (𝒞.elimEvalIdentity inv v u f) with hΨ
  set w := WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2 ρ
      (fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g))
          (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) with starInProof_8
  set u' := fun j =>
    Units.map (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p
        (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => wittVectorEqIdealCarrier v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.mvPolynomialInProof_81 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0) *
        Ψ ((𝒞.mvPolynomialInProof_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.mvPolynomialInProof_81 b E v' u' f).coeff 0 =
        (𝒞.mvPolynomialInProof_81 b E
            ((fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← mvPolynomialIdentity_138, ← mvPolynomialIdentity_138]
      refine congrArg (fun x => 𝒞.mvPolynomialInProof_81 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, mvPolynomialIdentity_180, WittVector.mul_coeff_zero, hu', mvPolynomialIdentity_138, WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier,
        WittVector.map_coeff,
      ← hw, ← h1, mvPolynomialIdentity_138, WittVector.map_coeff]
    rfl
  have he : ev (PrimeFieldClosure p) _ (𝒞.elimEvalIdentity inv v' u' f) R =
      Ψ (ev (PrimeFieldClosure p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalIdentity inv
          (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.elimEvalIdentity inv v' u' f i) =
        WittVector.truncate n (𝒞.elimEvalIdentity inv
            ((fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g)) * w) u' f i) := by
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
def subfieldInProof_81 (ζ : Type) : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Option Φ => n) →ₐ[PrimeFieldClosure p] idealMvPowerSeries (PrimeFieldClosure p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (PrimeFieldClosure p) _ fun o => aevalIdentity p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr o)

theorem subfieldIdentity_12 {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : Pt p (ζ ⊕ Option Φ) S)
    (X : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Option Φ => n) :
    ev (PrimeFieldClosure p) _ z (subfieldInProof_81 p n ζ X) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PrimeFieldClosure p) _ z).comp (subfieldInProof_81 p n ζ) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, subfieldInProof_81, depEqCoeff]
    rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X

theorem subfieldMemSubmoduleDep_8 {ζ : Type} (hn : 0 < n) {X : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Option Φ => n} {c : ℝ}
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
    · exact Int.le_floor.2
        (by exact_mod_cast (WittTaylorExpansion.FiltrationWeightTheory.finsuppIff p hn a c).1 (depIffSupport.1 hX a ha))
  have e : subfieldInProof_81 p n ζ X = aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupport]
  intro b hb
  rw [WittTaylorExpansion.FiltrationWeightTheory.finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem wittVectorEqCoeff_16 [Finite Φ] (clear : WittVectorMonotoneTheory.PrimeCharPCondition_52) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : idealMvPowerSeries (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittTaylorExpansion.FiltrationWeightTheory.depInProof_2 p a → H.coeff a = 0)) :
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
      rw [WittTaylorExpansion.FiltrationWeightTheory.finsuppIff p hn]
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

end TruncClassesTheory

end ExplicitBounds.NumberFieldAbc.GrowthSteps
