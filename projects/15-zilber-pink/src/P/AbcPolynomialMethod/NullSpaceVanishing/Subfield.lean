import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

namespace CardPrimeCondition_8

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem addIdentity_111 (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => ω₁ l + ω₂ l) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsuppIdentity_12 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (valuationLtOne_2 T) a = (Finsupp.weight (depInProof_3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : elimInr dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : elimInr dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v => -(w v : ℤ)).F 0 := WittVectorDegrees.mvPolynomialIffSupport.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem finsuppIdentity_16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittVectorDegrees.finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem finsuppIdentity_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittVectorDegrees.finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

theorem mvPolynomialEval_10 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittVectorDegrees.AnalyticAtCondition Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : WittVectorDegrees.AnalyticAtCondition Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ t : Finset σ, WittVectorDegrees.AnalyticAtCondition Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  refine ((hf _).mul (hprodImpl a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem mvPolynomialSubmodule (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittVectorDegrees.AnalyticAtCondition Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ 0 m (c i))
    (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WittVectorDegrees.AnalyticAtCondition.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hcP : WittVectorDegrees.AnalyticAtCondition Φ 0 m (eval₂ f c P) := by
      simpa using mvPolynomialEval_10 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).of_eqImpl (add_zero γ)).add ((hcP.mul (hu i)).of_eqImpl (zero_add γ))
end subst

section pointsFin
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def depInProof_58 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem addBound_32 (hn : 0 < n) (l : subgroupInProof ι κ Unit s) : subgroupInProof_11 ι κ Unit n s l ≤ n := by
  unfold subgroupInProof_11; split <;> omega

variable (s) in
def subfieldSubgroup_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) : Pt p (Bool × κ) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) :=
  fun toAffinePoint =>
  if toAffinePoint.1 then eval₂ (WittVector.map C) (fun m => aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ toAffinePoint.2) -
      aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl toAffinePoint.2))
  else aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl toAffinePoint.2))

theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) 1 m (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l) := by
  have h := depMembership_3 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem depSubfield_6 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : WittVectorSubfieldCarrier p) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) 0 m
      (WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

theorem depSubgroup {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffinePoint : Bool × κ) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) (k : ℤ) m (subfieldSubgroup_2 s p ρ toAffinePoint) := by
  have hm : Monotone (depInProof_4 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n Finset.univ).F := WittVectorDegrees.monotoneMvPolynomial _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := subgroupInProof ι κ Unit s) (dep := subgroupInProof_11 ι κ Unit n s) p (.inr (.inl toAffinePoint.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_2
  split_ifs
  · have hr := mvPolynomialEval_10 hm _ (depSubfield_6 p m) zero_le_one
      (fun l => depSubfield (τ := subgroupInProof ι κ Unit s) (dep := subgroupInProof_11 ι κ Unit n s) p (.inl l) rfl m) (hρ toAffinePoint.2)
    rw [sub_eq_add_neg]
    exact (hr.of_eqImpl (by ring)).add hy.existsCharZeroIsAlgClosed
  · exact hy
end pointsFin

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def univFilter_23 : Finset (Bool × κ) := Finset.univ.filter fun toAffinePoint => toAffinePoint.1 = false
variable (κ) in
def univFilter_24 : Finset (Bool × κ) := Finset.univ.filter fun toAffinePoint => toAffinePoint.1 = true

theorem aevalIdentityEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : elimInr dep) := by
  simp only [aevalIdentity, WittVector.coeff_mk]; exact dite_eq_left hj

theorem aevalIdentityEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l).coeff j = 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]; exact dite_eq_right hj

theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun v : elimInr dep => -(depInProof_3 p n Finset.univ v : ℤ)) (-1) m
      (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalIdentityEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(depInProof_3 p n Finset.univ (⟨(l, j), hj⟩ : elimInr dep) : ℤ) := by
      simp [depInProof_3, hl]
    rw [hw]; exact WittVectorDegrees.mvPolynomialMembership_2 _ _
  · rw [aevalIdentityEqZero_8 p l hj]; exact zero_mem _

theorem subfieldSubgroupMemSubfield (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (v : elimInr (depInProof_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun w : elimInr (subgroupInProof_11 ι κ Unit n s) =>
        -(depInProof_3 p n (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(depInProof_3 p n (univFilter_23 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupInProof_11 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_2 s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : elimInr (subgroupInProof_11 ι κ Unit n s)) :=
      aevalIdentityEqElimInr_4 p (dep := subgroupInProof_11 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_23 κ := by simp [univFilter_23]
    have h2 : (.inr (.inl c) : subgroupInProof ι κ Unit s) ∈ subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ := by simp [subgroupInProof_29]
    have hw : (depInProof_3 p n (univFilter_23 κ) (⟨((false, c), j), hj⟩ : elimInr (depInProof_58 κ n)) : ℤ) =
        depInProof_3 p n (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : elimInr (subgroupInProof_11 ι κ Unit n s)) := by
      simp only [depInProof_3]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WittVectorDegrees.mvPolynomialMembership_2 _ _
  · have hw : (depInProof_3 p n (univFilter_23 κ) (⟨((true, c), j), hj⟩ : elimInr (depInProof_58 κ n)) : ℤ) = 0 := by
      simp [depInProof_3, univFilter_23]
    rw [hw]; exact pMembership_6 _ _

theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResidueGeometry.PrimeFieldClosure p)) : Monotone (depInProof_10 dep (ResidueGeometry.PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittVectorDegrees.monotoneMvPolynomial _ h (AddSubgroup.mem_comap.1 hP))

theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResidueGeometry.PrimeFieldClosure p)) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) : P ∈ (depInProof_10 dep (ResidueGeometry.PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMembership_6 _ _)

theorem depSubfield_10 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResidueGeometry.PrimeFieldClosure p)) (m : ℕ) (w : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep)) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep (ResidueGeometry.PrimeFieldClosure p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact pMemDep_5 p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem valuesInProof_4 {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elimInProof_6 ι s (traceEnd ι n s k)) (l : subgroupInProof ι κ Unit s) (hl : subgroupInProof_11 ι κ Unit n s l = n) :
    valuesInProof (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l := by
  simp only [valuesInProof, Pt.valuationBound_3, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem subfieldSubgroupMemDep {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (traceEnd ι n s k + 1)) (v : elimInr (depInProof_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (depInProof_10 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)
        (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(depInProof_3 p n (univFilter_24 κ) v : ℤ)) := by
  set y := valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupInProof_11 ι κ Unit n s) (subgroupInProof_10 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (depInProof_3 p n (univFilter_24 κ) (⟨((false, c), j), hj⟩ : elimInr (depInProof_58 κ n)) : ℤ) = 0 := by
      simp [depInProof_3, univFilter_24]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : subgroupInProof ι κ Unit s, l ∈ subgroupInProof_10 (ι := ι) (φ := Unit) κ i → subgroupInProof_11 ι κ Unit n s l = n →
        WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n (subgroupInProof_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) l -
            Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y l) := fun l hl hd => by
      have h := depMembership_9 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := subgroupInProof_11 ι κ Unit n s) (n := n)
        (subgroupInProof_10 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y (.inl m)) (ρ c) =
        Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [Pt.map, hy, valuesInProof_4 z ρ pl _ (.inl _) rfl,
        valuesInProof_4 z ρ pl _ (.inr (.inl c)) rfl, elimTraceEnd_2, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := mvPolynomialSubmodule hmI (WittVector.map C) (fun _ => depSubfield_10 p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y (.inl m))
      (u := fun m => aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m))
      (fun m => depSubfield_10 p _ y _ _)
      (fun m => hU (.inl m) (by simp [subgroupInProof_10]) rfl) (ρ c)
    have hE : WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n (subgroupInProof_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_2 s p ρ (true, c)) := by
      have e : subfieldSubgroup_2 s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl c)) -
            Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ c) -
          aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupInProof_10]) rfl).existsCharZeroIsAlgClosed
    have hw : (-(depInProof_3 p n (univFilter_24 κ) (⟨((true, c), j), hj⟩ : elimInr (depInProof_58 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [depInProof_3, univFilter_24, depInProof_58]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section depInProof_154
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def subfieldInProof_53 : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n)) := fun c =>
  aevalIdentity p (depInProof_58 κ n) (ResidueGeometry.PrimeFieldClosure p) (false, c) + aevalIdentity p (depInProof_58 κ n) (ResidueGeometry.PrimeFieldClosure p) (true, c)

theorem finsuppIdentity_37 (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (a : ProjectiveVarietiesCondition (depInProof_58 κ n))
    (ha : a ∈ (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (depInProof_3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : elimInr (depInProof_58 κ n) → ℤ) (c : ResidueGeometry.PrimeFieldClosure p),
      algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n)) c ∈ (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c
  apply le_antisymm
  · have hV : ∀ c m, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depInProof_58 κ n) (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) 1 m (subfieldInProof_53 κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depInProof_58 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depInProof_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (depInProof_4 p (depInProof_58 κ n) (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) (hK _)
      (fun v : elimInr (fun _ : κ => n) => (depInProof_3 p n Finset.univ v : ℤ)) (subfieldInProof_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (depInProof_3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [depInProof_3]
        rw [e]; exact h1) B
    have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    rw [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun v : elimInr (depInProof_58 κ n) =>
        -(depInProof_3 p n Finset.univ v : ℤ)) (-1) m (subfieldInProof_53 κ n p c) :=
      fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depInProof_58 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depInProof_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun v : elimInr (depInProof_58 κ n) => -(depInProof_3 p n Finset.univ v : ℤ))
      (hK _) (fun v : elimInr (fun _ : κ => n) => -(depInProof_3 p n Finset.univ v : ℤ)) (subfieldInProof_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(depInProof_3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [depInProof_3]
        rw [e]; exact h1) B
    have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    rw [finsuppIdentity_16, finsuppIdentity_16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem subfieldEqSupIdentity (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 s p ρ)
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1)) =
      supIdentity (κ := κ) (φ := Unit) (s := s) p n (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s) :=
    (ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) :
      idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s))
  let ε : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s) :=
    (supIdentity (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aevalIdentity p (depInProof_58 κ n) (ResidueGeometry.PrimeFieldClosure p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_2 s p ρ (b, c)) := fun b =>
    wittVectorIdentity_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) m) =
      aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalIdentityEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalIdentityEqElimInr_4 p (dep := subgroupInProof_11 ι κ Unit n s) (.inl m) (show j < subgroupInProof_11 ι κ Unit n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : elimInr (fun _ : ι => n)) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalIdentityEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalIdentityEqZero_8 p (dep := subgroupInProof_11 ι κ Unit n s) (.inl m) (show ¬ j < subgroupInProof_11 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (supIdentity (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have htrImpl : WittVector.truncate n (WittVector.map σ (subfieldInProof_53 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (evalWittVector p n ρ c)) := by
    rw [evalWittVector, hom_eval₂, hC, funext hε, subfieldInProof_53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ c) -
        aevalIdentity p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrImpl
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end depInProof_154

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem subfieldSubfieldSubgroup (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjectiveVarietiesCondition (depInProof_58 κ n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      submoduleDep p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depMemFinsupp (K := ResidueGeometry.PrimeFieldClosure p) (dep := depInProof_58 κ n)
    (depInProof_4 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c)
    (fun v : elimInr (depInProof_58 κ n) => (k : ℤ) * (depInProof_3 p n Finset.univ v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ) (fun v => by
      have h1 := (depSubgroup (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (depInProof_3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [depInProof_3, depInProof_58]
      rw [e]; exact h1) a
  rw [finsuppIdentity_36] at h
  refine depIffSupport.2 fun b hb => ?_
  have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
  rw [WittVectorDegrees.finsuppIdentity_2] at h2
  have h3 : (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (subgroupInProof ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : asIdealEqP p (1 : subgroupInProof ι κ Unit s → ℝ) b = asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (subgroupInProof ι κ Unit s))) b := by
    congr 1; funext l; simp [valuationLtOne_2]
  rw [e1, finsuppIdentity_12 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (n := n) (addBound_32 hn) Finset.univ b,
    finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (subgroupInProof ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (subgroupInProof ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem subfieldSubfieldSubgroup_2 (hn : 0 < n) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (a : ProjectiveVarietiesCondition (depInProof_58 κ n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      submoduleDep_3 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ))
        (asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a) := by
  have h := depMemFinsupp (K := ResidueGeometry.PrimeFieldClosure p) (dep := depInProof_58 κ n)
    (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun w : elimInr (subgroupInProof_11 ι κ Unit n s) =>
      -(depInProof_3 p n (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c)
    (fun v : elimInr (depInProof_58 κ n) => -(depInProof_3 p n (univFilter_23 κ) v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemSubfield p ρ) a
  rw [finsuppIdentity_16] at h
  refine depIffSupport_3.2 fun b hb => ?_
  have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
  rw [finsuppIdentity_16] at h2
  have h3 : (Finsupp.weight (depInProof_3 p n (univFilter_23 κ)) a : ℝ) ≤
      (Finsupp.weight (depInProof_3 p n (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppIdentity_12 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (depInProof_3 p n (univFilter_23 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (depInProof_3 p n (univFilter_23 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem subgroupSubfield_2 (hn : 0 < n) {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (traceEnd ι n s k + 1)) (a : ProjectiveVarietiesCondition (depInProof_58 κ n)) :
    algebraicIndependentEqZero (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1)) ∈
      submoduleDep_3 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i))
        (asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a) := by
  have h := depMemFinsupp (K := ResidueGeometry.PrimeFieldClosure p) (dep := depInProof_58 κ n)
    (depInProof_10 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) n (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)
      (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => pMemDep_5 p _ _ _) (fun v : elimInr (depInProof_58 κ n) => -(depInProof_3 p n (univFilter_24 κ) v : ℤ))
    (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemDep z ρ pl i g) a
  rw [finsuppIdentity_16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupport_3.2 fun b hb => ?_
  have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h' b hb
  rw [finsuppIdentity_16] at h2
  have h3 : (Finsupp.weight (depInProof_3 p n (univFilter_24 κ)) a : ℝ) ≤
      (Finsupp.weight (depInProof_3 p n (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppIdentity_12 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (depInProof_3 p n (univFilter_24 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (depInProof_3 p n (univFilter_24 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem qMemSubmoduleDep_7 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → WittVectorSubfieldCarrier p) (x₀ : submoduleInProof_6 (IhCases τ V)) (l : List (submoduleInProof_6 (IhCases τ V)))
    {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (h₀ : q ∈ submoduleDep_8 p dep N y x₀) (h : ∀ x ∈ l, q ∈ submoduleDep_8 p dep N y x) :
    q ∈ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem mulEqSupport_2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end CardPrimeCondition_8

open CardPrimeCondition_8 in
theorem transLeSubgroup : CardPrimeCondition_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (subgroupInProof ι κ Unit s)) l, 0 ≤ valuationLtOne_2 T l := fun T l => by unfold valuationLtOne_2; split_ifs <;> norm_num
  rw [← subfieldEqSupIdentity (s := s) p ρ B, mulEqSupport_2 _ _ A (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a)]
  set G := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesInProof (s := s) (k := k) n z ρ pl with hy
  have hdegImpl : ∀ a ∈ G.support, asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a = asIdealEqP p 1 B := fun a ha => by
    have e1 : asIdealEqP p (1 : κ → ℝ) B = asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valuationLtOne_2]
    rw [e1, finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppIdentity_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppIdentity_37 p B a ha]
  have hOT : ∀ S : Finset (ProjectiveVarietiesCondition (depInProof_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegImpl a (hS ha)] at h1
      have h2 := mulMemDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupport_4.2 fun b hb => (depIffSupport.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inl ()))
          (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depIdentity_9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Impl := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDep_7 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
        (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) :=
      depIffSupport_5.2 fun b hb => ha2Impl.trans_le (depIffSupport_3.1 h1 b hb)
    have h3 := mulMemDep_6 h2 (depIffSupport_3.2 fun b _ => degreeNonneg (hω _) b : A ∈ submoduleDep_3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecInProof : ∀ g : ι → Fin (traceEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
    have hsplit : asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a =
        asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a + asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      rw [← addIdentity_111]; congr 1; funext toAffinePoint
      rcases toAffinePoint with ⟨b, c⟩; cases b <;> simp [valuationLtOne_2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      have := hdegImpl a ha1Impl; push Not at ha2Impl; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupport_5.2 fun b hb => hE.trans_le (depIffSupport_3.1 h1 b hb))
    have h3 := mulMemDep_5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmoduleDepCondition
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (singleIdentityLeD κ n i) ⊔ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleIdentityLeD
  refine qMemSubmoduleDep_7 p _ N y _ _ (hspecInProof _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecInProof g

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
