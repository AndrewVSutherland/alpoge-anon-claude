module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.IsPoint
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)

namespace FiltrationWeightTheory

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

theorem mulLePow_14 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.towerImpl 𝓜 (v * w) u = κ.towerImpl 𝓜 v u * κ.towerImpl 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.towerImpl] <;> ring

theorem mvPolynomialIdentity_83 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.mvPolynomialInProof_4 𝓜 l D (v * w) u = κ.mvPolynomialInProof_4 𝓜 l D v u * κ.mvPolynomialInProof_4 𝓜 l D w 1 := by
  simp [FrameTopSideSideData.mvPolynomialInProof_4]
  ring

theorem mvPolynomialIdentity_49 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.mvPolynomialInProof_4 𝓜 l (D + D') v u = κ.mvPolynomialInProof_4 𝓜 l D v u * v κ.top ^ D' := by
  simp only [FrameTopSideSideData.mvPolynomialInProof_4, pow_add]
  ring

theorem towerIdentity_3 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : TowerConstantsImpl Φ s) : κ.towerImpl 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.towerImpl 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.towerImpl, ← map_zpow]

theorem mvPolynomialIdentity_69 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.mvPolynomialInProof_4 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.mvPolynomialInProof_4 𝓜 l D v u) := by
  simp [FrameTopSideSideData.mvPolynomialInProof_4, ← map_inv, ← map_pow]

theorem wittVectorIdentity_31 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : TowerConstantsImpl Φ s) : WittVector.truncate n (κ.towerImpl 𝓜 v u i) = WittVector.truncate n (κ.towerImpl 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.towerImpl, h]

theorem mvPolynomialEqFrame {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.mvPolynomialInProof_4 𝓜 l D v u).coeff 0 = (v (𝓜.primrecGtUnpair_2 κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [FrameTopSideSideData.mvPolynomialInProof_4, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def depInProof_2 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : ℤ :=
  Finsupp.weight (fun v : elimInr dep => (p : ℤ) ^ v.1.2) a

theorem depIdentity_37 {ι : Type} {dep : ι → ℕ} (a b : ProjectiveVarietiesCondition dep) :
    depInProof_2 p (a + b) = depInProof_2 p a + depInProof_2 p b := map_add _ _ _

theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depInProof_2 p (0 : ProjectiveVarietiesCondition dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ n = p * (depInProof_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, natDegreeBound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) (k : ℝ) :
    asIdealEqP p 1 a ≤ k ↔ (depInProof_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depInProof_2 p a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem depMemSubmoduleDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def addSubgroupInProof_28 (x : ℤ) : AddSubgroup (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J) ∧
    (x < depInProof_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem addSubgroupMembership_9 {h : idealMvPowerSeries K fun _ : Φ => n} (hh : h ∈ submoduleDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · rw [coeff_C]
    split_ifs with ha
    · subst hJImpl ha
      refine ⟨by simpa [asIdealEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvPolynomialMemAddSubgroup {P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) :
    (MvPolynomial.map C P : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem addSubgroupMembership_5 (v : elimInr fun _ : ι => n) :
    (C (X v) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [asIdealEqP] using depMemSubmoduleDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depInProof_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def addSubgroupLeRfl : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupInProof_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmoduleDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJImpl := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulMemDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJImpl] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depIdentity_37] at h
      rcases lt_or_ge x (depInProof_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem monotoneInProof_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMapMembership_8 (c : K) :
    algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmoduleDep_3 p c) le_rfl

theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)
  (κ : FrameTopSideSideData Φ B s) (n : ℕ)

def towerConstants (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) :
    Pt p Φ (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def towerConstants_6 : Pt p (TowerConstantsImpl Φ s) (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) :=
  Pt.map C (aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) (idealMvPowerSeries K fun _ : Φ => n))

def towerConstants_4 (l E : ℕ) (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) (R : idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n) :
    idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n :=
  (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (towerConstants_6 p n * κ.towerImpl 𝓜 (towerConstants p n ρ) 1) R

variable {p} in
theorem towerInProof_11 {S : Type} [CommRing S] {Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WittVectorDegrees.AnalyticAtCondition Ψ 0 m (w f)) (i : TowerConstantsImpl Φ s) : WittVectorDegrees.AnalyticAtCondition Ψ 0 m (κ.towerImpl 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [FrameTopSideSideData.towerImpl] using hw (𝓜.inv κ.top)
  · simpa [FrameTopSideSideData.towerImpl] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [FrameTopSideSideData.towerImpl] using (WittVectorDegrees.AnalyticAtCondition.ackMembership : WittVectorDegrees.AnalyticAtCondition Ψ 0 m (1 : WittVector p S))
  · simpa [FrameTopSideSideData.towerImpl] using hw (𝓜.fr κ.frame i)
  · simpa [FrameTopSideSideData.towerImpl] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem towerConstantsMemPow (hn : 0 < n) (N : ℝ) (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) (l E k : ℕ)
    (R : idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n) (hR : R ∈ submoduleDep p _ K 1 k) :
    towerConstants_4 p 𝓜 κ n l E ρ R ∈ (addSubgroupLeRfl p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := addSubgroupLeRfl (K := K) (Φ := Φ) (ι := TowerConstantsImpl Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WittVectorDegrees.AnalyticAtCondition Ψ 0 (n - 1) (towerConstants p n ρ f) := fun f =>
    WittVectorDegrees.AnalyticAtCondition.ackMembership.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact mvPolynomialMemAddSubgroup (hρ f j (by omega))
  have hZImpl : ∀ i, WittVectorDegrees.AnalyticAtCondition Ψ 1 (n - 1) (towerConstants_6 p n i) := fun i j hj => by
    rw [towerConstants_6, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (by omega : j < n), one_mul]
    exact addSubgroupMembership_5 _
  have hg : WittVectorDegrees.AnalyticAtCondition Ψ 0 (n - 1) (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1) := by
    simp only [FrameTopSideSideData.mvPolynomialInProof_4, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).of_eqImpl (by ring)
  have hEqInProof_34 : (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittVectorDegrees.AnalyticAtCondition Ψ 1 (n - 1) (towerConstants_6 p n i * κ.towerImpl 𝓜 (towerConstants p n ρ) 1 i) := fun i =>
    ((hZImpl i).mul (towerInProof_11 𝓜 κ hw i)).of_eqImpl (by ring)
  have logHeightLeFinrank : ev K _ (towerConstants_6 p n * κ.towerImpl 𝓜 (towerConstants p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport Ψ monotoneInProof_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (finsuppIff p hn a k).1 (depIffSupport.1 hR a ha)
      change depInProof_2 p a ≤ _
      exact_mod_cast this
  unfold towerConstants_4
  simpa only [zero_add] using Ψ.mul hEqInProof_34 logHeightLeFinrank
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

def towerConstants_9 (n : ℕ) : idealMvPowerSeries K (fun _ : Option Φ => n) →ₐ[K] idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n :=
  ev K _ fun o => aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) K (Sum.inl o)

variable {p} in
theorem towerConstantsEqInl {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (TowerConstantsImpl Φ s) S)
    (X : idealMvPowerSeries K fun _ : Option Φ => n) : ev K _ z (towerConstants_9 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (towerConstants_9 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, towerConstants_9, depEqCoeff]
    rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : TowerConstantsImpl Φ s => n) (l := Sum.inl v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem towerConstants_12 {n : ℕ} (hn : 0 < n) {X : idealMvPowerSeries K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ submoduleDep p _ K 1 c) :
    towerConstants_9 (s := s) p n X ∈ submoduleDep p _ K 1 c := by
  have h : aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : TowerConstantsImpl Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ a)
      (fun v : elimInr (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [DepWittVectorTheory.aevalIdentityIdentity v.2]
      exact WittVectorDegrees.mvPolynomialMembership_2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (finsuppIff p hn a c).1 (depIffSupport.1 hX a ha))
  have e : towerConstants_9 (s := s) p n X = aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupport]
  intro b hb
  rw [finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem wittVectorEqTop (clear : PrimeCharPCondition_8) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a → H.coeff a = 0)) :
    ∃ R' : idealMvPowerSeries K (fun _ : TowerConstantsImpl Φ s => n), R' ∈ submoduleDep p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.towerImpl 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : idealMvPowerSeries K fun _ : Φ => n) (hh : h ∈ submoduleDep p _ K 1 c) => clear p K Φ n c h hn hh
  choose unpairPair hDegreeLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * towerConstants_9 p n (unpairPair (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : asIdealEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n) ∈ submoduleDep p _ K 1 k := by
      rw [depIffSupport]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := towerConstants_12 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupport.2 fun b hb => le_of_eq (depIffSupport_2.1 (hDegreeLeMul (H.coeff a) (hH a).1) b hb))
    simpa using mulMemDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjectiveVarietiesCondition fun _ : TowerConstantsImpl Φ s => n) (r : idealMvPowerSeries K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.towerImpl 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : elimInr (fun _ : TowerConstantsImpl Φ s => n) =>
        (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.towerImpl 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, towerConstantsEqInl, e, hSubalgebraEnd _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end FiltrationWeightTheory
end Arithmetic.V.WittTaylorExpansion
