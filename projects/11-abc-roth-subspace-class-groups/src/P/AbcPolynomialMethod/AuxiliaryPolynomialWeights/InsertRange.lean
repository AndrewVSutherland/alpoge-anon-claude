import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.PrimeCharPCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBoundsCondition
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.SupportLtMonomial
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.WittVectorTeichmuller2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

variable {p : ℕ} [Fact p.Prime]
section general
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem supportIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem depMemSubmoduleDep_18 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem qMemSubmoduleDep_6 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans hγ

theorem prodMemSubmoduleDep_2 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (e : σ → ℕ)
    (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleDep p dep K ω (β v)) : ∏ v ∈ s,
        f v ^ e v ∈ submoduleDep p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmoduleDep_18 (p := p) (K := K) (dep := dep) ω
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep (powMemDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem depMemSubmoduleDep_8 {ι' : Type} {naturalInProof_37 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ submoduleDep p naturalInProof_37 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ∈ submoduleDep p dep K W γ) : ev K dep z Q ∈ submoduleDep p naturalInProof_37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemSubmoduleDep_6 ?_ (prodMemSubmoduleDep_2 ω a.support _ a
    (fun v => W v.1.1 * natDegreeBound p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← supportIdentity_5]
  exact depIffSupport.1 hQ a ha

theorem depMemSubmoduleDep_9 {ι' : Type} {naturalInProof_37 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ submoduleDep p naturalInProof_37 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ∈ submoduleDep p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ submoduleDep p naturalInProof_37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemSubmoduleDep_6 ?_ (prodMemSubmoduleDep_2 ω a.support _ a
    (fun v => W v.1.1 * natDegreeBound p v) fun v hvImpl => hz v.1.1 (hS a ha v hvImpl) v.1.2 v.2))
  rw [← supportIdentity_5]
  exact depIffSupport.1 hQ a ha

theorem mulIdentity_208 (ω : ι → ℝ) (W : ℝ) (a : ProjectiveVarietiesCondition dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    asIdealEqP p ω a = W * asIdealEqP p 1 a := by
  rw [supportIdentity_5, supportIdentity_5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hvImpl => by rw [h v hvImpl, Pi.one_apply]; ring

theorem pMemSubmoduleDep {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).le

end general

section addLtCard
variable (N q d t u : ℕ)

theorem mulEqAdd_43 : eD N q d t * explicitBounds_8 N q d t = d * ((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t + explicitBounds_8 N q d t) := by
  unfold eD explicitBounds_27; ring

theorem oneBound_176 {d : ℕ} (hd : 1 ≤ d) : 1 ≤ eD N q d t := by
  unfold eD
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((explicitBounds_10 N q t + 1) * N * (kappa9 N q t + kappa8 N q)))

theorem addBound_299 : 4 + 4 * d * N ≤ explicitBounds_8 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have hN : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold explicitBounds_8 kappa11
  nlinarith [Nat.zero_le ((4 * explicitBounds_10 N q t + 4) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1))]

theorem addBound_419 : explicitBounds_8 N q d t * (eD N q d t + 1) + explicitBounds_27 N q d t + 1 ≤ explicitBounds_35 N q d t := by
  unfold explicitBounds_35
  set S := explicitBounds_8 N q d t * (eD N q d t + 1) + explicitBounds_27 N q d t + explicitBounds_21 N q t + explicitBounds_22 N q t + 4
  calc explicitBounds_8 N q d t * (eD N q d t + 1) + explicitBounds_27 N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem addBound_398 : (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤ primeWittVector N q d t u := by
  have key : ∀ S : ℕ, explicitBounds_10 N q t + 1 ≤ S → explicitBounds_27 N q d t ≤ S → (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold primeWittVector
  exact key _ (by omega) (by omega)

theorem oneBound_177 : 1 ≤ primeWittVector N q d t u := by
  unfold primeWittVector
  exact Nat.one_le_pow _ _ (by omega)

theorem addIdentity_525 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    explicitBounds_19 N q d t u h' 0 / d = (2 * kappa11 N q d t * eD N q d t + kappa11 N q d t + 1) * explicitBounds_8 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [explicitBounds_19]
  field_simp
end addLtCard

section depInProof_156
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mulLeM {M M' M'' : Submodule K (idealMvPowerSeries K dep)} (h : M' ≤ M'') : M * M' ≤
    M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mulMemSubmoduleDep_2 {M : Submodule K (idealMvPowerSeries K dep)} {x y : ℝ} {F G : idealMvPowerSeries K dep}
    (hF : F ∈ M * submoduleDep p dep K 1 x)
    (hG : G ∈ submoduleDep p dep K 1 y) : G * F ∈ M * submoduleDep p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mulMemDep hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem pMemDep {M : Submodule K (idealMvPowerSeries K dep)} {x y : ℝ} (hxy : x ≤ y) {F : idealMvPowerSeries K dep}
    (hF : F ∈ M * submoduleDep p dep K 1 x) : F ∈ M * submoduleDep p dep K 1 y :=
  mulLeM (fun _ h => qMemSubmoduleDep_6 hxy h) hF

theorem powMemSubmoduleDep_2 {M : Submodule K (idealMvPowerSeries K dep)} {x y F : idealMvPowerSeries K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDep p dep K 1 c) (hy : y ∈ submoduleDep p dep K 1 c) (hF : F ∈ submoduleDep p dep K 1 c')
    (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * submoduleDep p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mulMemDep (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine qMemSubmoduleDep_6 ?_ (mulMemDep (powMemDep hx a) (powMemDep hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) =
        T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end depInProof_156

section objects
variable (p) (N q d t : ℕ)

abbrev SubfieldCarrier_5 : Type := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1

abbrev SubfieldCarrier_7 : Type := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1

def elimInr_43 (l : InrCarrier N q d × Fin d) : elimInr fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def subfieldCarrier_3 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin (N + 1)) (SubfieldCarrier_5 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (SubfieldCarrier_5 p N q d t))
    (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.epImpl ρ, i)) fun k =>
      ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* SubfieldCarrier_5 p N q d t) (a b) *
        aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.n ρ k b, i)

def subfieldCarrier (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin (N + 1)) (SubfieldCarrier_7 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (SubfieldCarrier_7 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* SubfieldCarrier_7 p N q d t) (-a b) *
      aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) ((.inl (ρ, k, b) : InrCarrierCarrier_3 N q d), i)

variable {R : Type} [CommRing R]

def subfieldInProof_28 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1 :=
  ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (wittVectorAevalIdentity_3 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N)
    (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
      (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N (matrixWittVector_2 p N q d σ B i f)) P)

def subfieldCarrier_2 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) : Pt p (Fin (N + 1)) (SubfieldCarrier_5 p N q d t) :=
  Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1)
    (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))).toRingHom (subfieldCarrier p N q d t i ρ a)

def insertRange_2 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) :
    SubfieldCarrier_5 p N q d t :=
  ∑ I ∈ (isRelPrimeBind p _ (ResidueGeometry.PrimeFieldClosure p) (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ) P)).support with asIdealEqP p 1 I < 1,
    ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldCarrier_3 p N q d t i ρ a)
        (D p (ResidueGeometry.PrimeFieldClosure p) I (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ) P)) *
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem wittVectorIdentity_60 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (wittVector_17 p n y) = wittVector_17 p n (WittVector.map f y) := by
  simp only [wittVector_17, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem wittVectorIdentity_71 {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittVector_17 p k y) = WittVector.truncate n (wittVector_17 p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (DepWittVectorTheory.wittVectorIffCoeff.1 h) 0 hn
  simp only [wittVector_17, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem wittVectorIdentity_62 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittVector_17 p n y * y) =
        WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [mul_comm (wittVector_17 p n y) y, map_pow]
  exact wittVectorTeichmuller_3 p S n y j hj

theorem wittVectorIdentity_64 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : Pt p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map
        (ev K (fun _ : ι => n) z : idealMvPowerSeries K (fun _ : ι => n) →+* S)
      (aevalIdentity p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  wittVectorIdentity_2 (dep := fun _ : ι => n) (K := K) z l

theorem wittVectorIdentity_63 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : idealMvPowerSeries K dep →+* S)
        (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem aevalIdentityEqSuccPos_2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 =
        X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem subfieldEqAevalIdentity_3 {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1) ((.inl (ρ, k, b) : InrCarrierCarrier_3 N q d), i) =
      aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.n ρ k b, i) - aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.epImpl ρ, i) *
        ∑ j, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* SubfieldCarrier_5 p N q d t) (σ i (B (finiteIndexInProof_15 ρ) k j)) *
          aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b j, i) := by
  simp only [subfieldInProof_17, mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_107, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section depInProof_157
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem elimInrEqSubfield (hF : PrimeCharPCondition_30) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (hdetImpl : (σ i (B (finiteIndexInProof_15 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (z : Pt p (Fin N) S) (x : S),
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) z P) :
    X (elimInr_43 N q d t (InrCarrier.epImpl ρ, i)) ^ ((explicitBounds_10 N q t + 1) * W) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1)
        (subfieldCarrier_3 p N q d t i ρ a + subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a)
        (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ) P) := by
  classical
  set z := subfieldCarrier_3 p N q d t i ρ a + subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a with hz
  set ε : WittVector p (SubfieldCarrier_5 p N q d t) := aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.epImpl ρ, i) with hε
  set x := subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a with hx
  set matrixInProof_20 : Matrix (Fin N) (Fin N) (WittVector p (ResidueGeometry.PrimeFieldClosure p)) := (B (finiteIndexInProof_15 ρ)).map (σ i) with hMatrixBound_2
  have hdet' : matrixInProof_20.det.coeff 0 ≠ 0 := by
    rw [hMatrixBound_2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetImpl
  set w : Pt p (Fin N) (SubfieldCarrier_5 p N q d t) := fun j => wittVector_17 p (explicitBounds_10 N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (elimInr_43 N q d t (InrCarrier.epImpl ρ, i)) := aevalIdentityEqSuccPos_2 (explicitBounds_10 N q t) _
  have h1 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => (explicitBounds_10 N q t + 1)) w P =
      X (elimInr_43 N q d t (InrCarrier.epImpl ρ, i)) ^ ((explicitBounds_10 N q t + 1) * W) * ev (ResidueGeometry.PrimeFieldClosure p) _ x P := by
    have e1 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => (explicitBounds_10 N q t + 1)) w =
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => WittVector.teichmuller p
            (X (elimInr_43 N q d t (InrCarrier.epImpl ρ, i)) ^ (explicitBounds_10 N q t + 1)) * x j) := by
      refine evalIdentity_5 fun j => ?_
      show WittVector.truncate (explicitBounds_10 N q t + 1) (wittVector_17 p (explicitBounds_10 N q t + 1) ε * ε * x j) =
          WittVector.truncate (explicitBounds_10 N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, wittVectorIdentity_62, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N matrixInProof_20 hdet' (SubfieldCarrier_5 p N q d t) w P
  have hz0Impl : z 0 = ε := by
    simp [hz, subfieldCarrier_3, subfieldCarrier_2, subfieldCarrier, Pt.map, hε]
  have hzkImpl : ∀ k : Fin N, WittVector.truncate (explicitBounds_10 N q t + 1) (z k.succ) =
      WittVector.truncate (explicitBounds_10 N q t + 1)
      (∑ b, WittVector.map (C : (ResidueGeometry.PrimeFieldClosure p) →+* SubfieldCarrier_5 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ResidueGeometry.PrimeFieldClosure p) →+* SubfieldCarrier_5 p N q d t) (σ i (B (finiteIndexInProof_15 ρ) k j)) *
          aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (ResidueGeometry.PrimeFieldClosure p) →+* SubfieldCarrier_5 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ResidueGeometry.PrimeFieldClosure p) →+* SubfieldCarrier_5 p N q d t)
            (σ i (B (finiteIndexInProof_15 ρ) k j)) * aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b j, i)) =
        ∑ b, WittVector.map (C : (ResidueGeometry.PrimeFieldClosure p) →+* SubfieldCarrier_5 p N q d t) (a b) * aevalIdentity p _
            (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (SubfieldCarrier_5 p N q d t)) (-a b) *
          subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)
              ((.inl (ρ, k, b) : InrCarrierCarrier_3 N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [subfieldEqAevalIdentity_3, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, subfieldCarrier_3, subfieldCarrier_2, subfieldCarrier, Pt.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, wittVectorIdentity_63, wittVectorIdentity_64]
  have h3 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => (explicitBounds_10 N q t + 1))
      (Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => (explicitBounds_10 N q t + 1)) z :
          (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1) →+* SubfieldCarrier_5 p N q d t)
      (wittVectorAevalIdentity_3 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N)) =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun k => ∑ j, WittVector.map
          (algebraMap (ResidueGeometry.PrimeFieldClosure p) (SubfieldCarrier_5 p N q d t)) (matrixInProof_20 k j) * w j) := by
    refine evalIdentity_5 fun k => ?_
    show WittVector.truncate (explicitBounds_10 N q t + 1) (WittVector.map
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => (explicitBounds_10 N q t + 1)) z :
            (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1) →+* SubfieldCarrier_5 p N q d t)
      (wittVector_17 p (explicitBounds_10 N q t + 1) (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) 0) * aevalIdentity p _
          (ResidueGeometry.PrimeFieldClosure p) k.succ)) = _
    rw [map_mul, wittVectorIdentity_60, map_mul, wittVectorIdentity_71 (Nat.succ_pos _)
        (wittVectorIdentity_64 (explicitBounds_10 N q t + 1) z 0),
      wittVectorIdentity_64 (explicitBounds_10 N q t + 1) z k.succ, hz0Impl, hzkImpl k, ← map_mul]
    refine congrArg (WittVector.truncate (explicitBounds_10 N q t + 1)) ?_
    simp only [hw, hx, subfieldInProof_37, hMatrixBound_2, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [subfieldInProof_28, subfieldIdentity, h3, show matrixWittVector_2 p N q d σ B i (finiteIndexInProof_15 ρ) = matrixInProof_20⁻¹ from rfl, h2, h1]
end depInProof_157

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
