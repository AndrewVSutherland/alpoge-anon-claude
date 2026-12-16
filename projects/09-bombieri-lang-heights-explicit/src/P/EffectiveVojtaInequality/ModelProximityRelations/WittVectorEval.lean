module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.IsPoint
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations.TruncFiltrationTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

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

theorem towerIdentity_3 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R)
    (u : Bool → Rˣ) (i : TowerConstantsImpl Φ s) :
    κ.towerImpl 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.towerImpl 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.towerImpl, ← map_zpow]

theorem mvPolynomialIdentity_69 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R)
    (u : Bool → Rˣ) :
    κ.mvPolynomialInProof_4 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.mvPolynomialInProof_4 𝓜 l D v u) := by
  simp [FrameTopSideSideData.mvPolynomialInProof_4, ← map_inv, ← map_pow]

theorem wittVectorIdentity_31 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    {v v' : Φ → WittVector p R} (u : Bool → (WittVector p R)ˣ)
    (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g)) (i : TowerConstantsImpl Φ s) :
    WittVector.truncate n (κ.towerImpl 𝓜 v u i) = WittVector.truncate n (κ.towerImpl 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.towerImpl, h]

theorem mvPolynomialEqFrame {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ)
    (v : Φ → WittVector p R) (u : Bool → (WittVector p R)ˣ) :
    (κ.mvPolynomialInProof_4 𝓜 l D v u).coeff 0 = (v (𝓜.primrecGtUnpair_2 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [FrameTopSideSideData.mvPolynomialInProof_4, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ) [Fact p.Prime]

def depInProof_2 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : ℤ :=
  Finsupp.weight (fun v : elimInr dep => (p : ℤ) ^ v.1.2) a

omit [Fact p.Prime] in
theorem depIdentity_37 {ι : Type} {dep : ι → ℕ} (a b : ProjectiveVarietiesCondition dep) :
    depInProof_2 p (a + b) = depInProof_2 p a + depInProof_2 p b := map_add _ _ _

omit [Fact p.Prime] in
theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depInProof_2 p (0 : ProjectiveVarietiesCondition dep) = 0 :=
  map_zero _

theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ n = p * (depInProof_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, natDegreeBound]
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
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le,
    fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem depMemSubmoduleDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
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

def addSubgroupInProof_28 (x : ℤ) :
    AddSubgroup (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J) ∧
    (x < depInProof_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    have e : ((G + H).coeff J).coeff a = (G.coeff J).coeff a + (H.coeff J).coeff a := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [e]; exact add_mem (hG J a).1 (hH J a).1
    · rw [e, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

omit [Fact p.Prime] in
theorem gMemAddSubgroup_3 {x : ℤ} {G : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n} :
    G ∈ addSubgroupInProof_28 (ι := ι) (κ := κ) p n N x ↔ ∀ J a,
      (G.coeff J).coeff a ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J) ∧
        (x < depInProof_2 p a → (G.coeff J).coeff a = 0) := Iff.rfl

omit [Fact p.Prime] in
theorem addSubgroupMembership_9 {h : idealMvPowerSeries K fun _ : Φ => n} (hh : h ∈ submoduleDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      addSubgroupInProof_28 p n N x := by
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

omit [Fact p.Prime] in
theorem mvPolynomialMemAddSubgroup {P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) :
    (MvPolynomial.map C P : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      addSubgroupInProof_28 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem addSubgroupMembership_5 (v : elimInr fun _ : ι => n) :
    (C (X v) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      addSubgroupInProof_28 p n N ((p : ℤ) ^ v.1.2) := by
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
    algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
      (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmoduleDep_3 p c) le_rfl

omit [Fact p.Prime] in
theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ}
  (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s) (n : ℕ)

def towerConstants (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) :
    Pt p Φ (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def towerConstants_6 :
    Pt p (TowerConstantsImpl Φ s) (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) :=
  Pt.map C (aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) (idealMvPowerSeries K fun _ : Φ => n))

def towerConstants_4 (l E : ℕ) (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n))
    (R : idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n) :
    idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n :=
  (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) *
    ev K _ (towerConstants_6 p n * κ.towerImpl 𝓜 (towerConstants p n ρ) 1) R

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
    rw [towerConstants_6, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (by omega : j < n),
      one_mul]
    exact addSubgroupMembership_5 _
  have hg : WittVectorDegrees.AnalyticAtCondition Ψ 0 (n - 1) (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1) := by
    simp only [FrameTopSideSideData.mvPolynomialInProof_4, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).of_eqImpl (by ring)
  have hEqInProof_34 : (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittVectorDegrees.AnalyticAtCondition Ψ 1 (n - 1) (towerConstants_6 p n i * κ.towerImpl 𝓜 (towerConstants p n ρ) 1 i) :=
    fun i => ((hZImpl i).mul (towerInProof_11 𝓜 κ hw i)).of_eqImpl (by ring)
  have logHeightLeFinrank : ev K _ (towerConstants_6 p n * κ.towerImpl 𝓜 (towerConstants p n ρ) 1) R ∈
      Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport Ψ monotoneInProof_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_) fun a ha => ?_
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
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} {s : ℕ}
  (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

def towerConstants_9 (n : ℕ) : idealMvPowerSeries K (fun _ : Option Φ => n) →ₐ[K] idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n :=
  ev K _ fun o => aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) K (Sum.inl o)

variable {p} in
omit [Fact p.Prime] [CharP K p] in
theorem towerConstantsEqInl {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (TowerConstantsImpl Φ s) S)
    (X : idealMvPowerSeries K fun _ : Option Φ => n) :
    ev K _ z (towerConstants_9 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (towerConstants_9 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, towerConstants_9, depEqCoeff]
    rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : TowerConstantsImpl Φ s => n) (l := Sum.inl v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
omit [CharP K p] in
theorem towerConstants_12 {n : ℕ} (hn : 0 < n) {X : idealMvPowerSeries K fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ submoduleDep p _ K 1 c) : towerConstants_9 (s := s) p n X ∈ submoduleDep p _ K 1 c := by
  have h : aeval (fun v : elimInr (fun _ : Option Φ => n) =>
      (aevalIdentity p (fun _ : TowerConstantsImpl Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : TowerConstantsImpl Φ s => n) => (p : ℤ) ^ v.1.2).F
        ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ a)
      (fun v : elimInr (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_)
      fun a ha => ?_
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
theorem wittVectorEqTop [Finite Φ] (clear : PrimeCharPCondition_8) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDep p _ K 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a → H.coeff a = 0)) :
    ∃ R' : idealMvPowerSeries K (fun _ : TowerConstantsImpl Φ s => n), R' ∈ submoduleDep p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.towerImpl 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : idealMvPowerSeries K fun _ : Φ => n) (hh : h ∈ submoduleDep p _ K 1 c) => clear p K Φ n c h hn hh
  choose unpairPair hDegreeLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * towerConstants_9 p n (unpairPair (H.coeff a) (hH a).1),
    sum_mem fun a ha => ?_, ?_⟩
  · have hk : asIdealEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : idealMvPowerSeries K fun _ : TowerConstantsImpl Φ s => n) ∈ submoduleDep p _ K 1 k := by
      rw [depIffSupport]
      intro b hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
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
    have e : (fun o : Option Φ => κ.towerImpl 𝓜 v u (Sum.inl o)) =
        fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, towerConstantsEqInl, e, hSubalgebraEnd _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)

theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointInProof 𝓜 c T Θ v) :
    IsPointInProof 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, derivationInProof_2 (fun g => f (c g)) (fun i => f (T i)) P = f (derivationInProof_2 c T P) := fun P => by
    rw [derivationInProof_2, derivationInProof_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalDerivation (fun g => f (c g)) (fun i => f (T i)) (f Θ) a =
      f (evalDerivation c T Θ a) := fun a => by
    rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
    fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : AevalCondition_2 I c) :
    AevalCondition_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Points

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem depEqMvPolynomial {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : idealMvPowerSeries K dep) : ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalIdentity p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem depIdentity_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealInProof_13 : Ideal (idealMvPowerSeries S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ asIdealEqP p 1 J})

abbrev IdealCarrier : Type := idealMvPowerSeries S (fun _ : Fin s => n) ⧸ idealInProof_13 p S s n t

def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalIdentity p _ S)

def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : idealMvPowerSeries K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPolynomial p]
  exact (subfieldIdentity (Ideal.Quotient.mkₐ K (idealInProof_13 p S s n t)) (aevalIdentity p _ S) Q).symm

omit [Fact p.Prime] in
theorem idealEqAlgebraMap (x : S) :
    Ideal.Quotient.mk (idealInProof_13 p S s n t) (C x) = algebraMap S (IdealCarrier p S s n t) x := rfl

theorem coeffIdentity_18 {P P' : idealMvPowerSeries S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealInProof_13 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjectiveVarietiesCondition fun _ : Fin s => n} (hJImpl : asIdealEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealInProof_13, mem_ideal_span_monomial_image] at h
  by_contra hNeInProof
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeInProof)
  have : asIdealEqP p 1 J' ≤ asIdealEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degreeNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ asIdealEqP p 1 J' := hJ'
  linarith
end Trunc

section Evaluation
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
  [CommRing S] {n t : ℕ} {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)

variable (n) in
def towerConstants_3 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) (fun _ : TowerConstantsImpl Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def idealSpan_6 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) →ₐ[K]
      IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerConstants_3 𝓜 n κ v u))

theorem idealSpanEqEval (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n) :
    idealSpan_6 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerConstants_3,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (subfieldIdentity (IsScalarTower.toAlgHom K S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        idealCarrier, Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityEqZero]
  exact DFunLike.congr_fun h P

def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) (w : Pt p Φ A)
    (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map
    (eval₂Hom (ev K _ w).toRingHom fun x : elimInr (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem wittVectorIdealSpan (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [towerConstants, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact idealSpanEqEval 𝓜 κ v u _

theorem wittVectorTruncate (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (i : TowerConstantsImpl Φ s) :
    WittVector.truncate n (WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (towerConstants_6 p n i)) = WittVector.truncate n (wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i)) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, towerConstants_6, Pt.map,
    WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : TowerConstantsImpl Φ s => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, towerConstants_3, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl
end Evaluation

end Arithmetic.V.EffectiveForm.ModelProximityRelations.TruncFiltrationTheory
