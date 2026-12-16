import P.NumberFieldHouses.SlopeTwoReduction.UseExt
import P.NumberFieldHouses.SlopeTwoReduction.ZeroLeOneOneMul
import P.NumberFieldHouses.SlopeTwoReduction.MemRestrictSupportIffFinsupp
import P.NumberFieldHouses.SlopeTwoReduction.MvPolynomialInductionOn
import P.NumberFieldHouses.SlopeTwoReduction.GrpOverAevalX
import P.NumberFieldHouses.SlopeTwoReduction.AevalRename

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

namespace PrimeMvPolynomialCondition_35

theorem useIdentity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem existsSpanUniv {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem fIdentity_12 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem depIdentity_4 (hn : 0 < n) {ι : Type} (l : ι) :
    grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (X l) = X (σ := elimInr (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos hn]

theorem finsuppEqMul_2 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : elimInr (fun _ : ι => n)) (hvImpl : v.1.2 = 0) :
    asIdealEqP p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, nsmul_eq_mul, Nat.cast_pow, hvImpl, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem depMembership_4 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω (ω l) := by
  classical
  let v : elimInr (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [depIdentity_4 hn]
  refine (depIffSupport (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (finsuppEqMul_2 hn ω _ rfl).le

theorem depBound {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : ExpSymSubmoduleValuationSubringData p n ι}
    (hQ : Q ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω γ) : Q ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω γ' :=
  (depIffSupport (p := p)).2 fun a ha => ((depIffSupport (p := p)).1 hQ a ha).trans h

theorem subfieldInl_2 {ι Φ Ψ : Type} :
    castSuccEqLast p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = renameElimInr (ResidueGeometry.PrimeFieldClosure p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [castSuccEqLast, depEqCoeff, renameElimInr]
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem renameInl_5 {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolynomialSubfield p n f) = mvPolynomialSubfield p n (rename Sum.inl f) := by
  have h : (castSuccEqLast p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((grpOver p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine fIdentity_12 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [subfieldInl_2]
    exact grpOverAevalX p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem symbolEqEval {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p))
      (map (Int.castRingHom (WittVectorSubfieldCarrier p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem symbolIdentity {ι : Type} (f : MvPolynomial ι ℤ) :
    mvPolynomialSubfield p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (ExpSymSubmoduleValuationSubringData p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (ExpSymSubmoduleValuationSubringData p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (ExpSymSubmoduleValuationSubringData p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)))) := by
    refine fIdentity_12 fun l => ?_
    simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem submoduleMembership_70 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    mvPolynomialSubfield p n (r j) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : elimInr (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl : asIdealEqP p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := finsuppEqMul_2 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hk
  · rw [symbolIdentity]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

end PrimeMvPolynomialCondition_35

open PrimeMvPolynomialCondition_35 in
theorem inrMemUse (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ExpSymSubmoduleValuationSubringData p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (inlInProof_60 : ∀ l, τ (.inl l) = w l * t) (inrInl_55 : τ (.inr (.inl 1)) = t)
    (inrInProof_39 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ submoduleDep p _ _ 1 k) (hexpImpl : ∀ f, InfinitePlaceFinitePlaceCondition p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → ExpSymSubmoduleValuationSubringData p n ι,
      mvPolynomialSubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          castSuccEqLast p n (R f ψ) ∈
        submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolynomialExt ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, mvPolynomialSubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolynomialSubfield p n (μ f ψ) * R f ψ ∈ submoduleInProof_57 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → ExpSymSubmoduleValuationSubringData p n ι, (∀ ψ ∈ use f, R ψ ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ⊓
      submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      mvPolynomialSubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolynomialSubfield p n (μ f ψ) * R ψ ∈ submoduleInProof_57 p n k ρ := by
    intro f
    have h := hexpImpl f
    unfold InfinitePlaceFinitePlaceCondition at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, isLtInProof_6, rfl⟩ := existsSpanUniv (use f) _ _ x hx
    exact ⟨R, isLtInProof_6, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R isLtInProof_6 relInProof_22 using hR
  refine ⟨R, ?_, relInProof_22, fun f ψ hψ => (Submodule.mem_inf.1 (isLtInProof_6 f ψ hψ)).1⟩
  have hk1Impl : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, mvPolynomialSubfield p n (X a) ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
    fun a => by rw [mvPolynomialSubfield, map_X]; exact depMembership_4 hn 1 a
  have hSubmoduleDepIdentity_2 : ∀ a : Ext ι Φ Ψ, mvPolynomialSubfield p n (X a) ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (τ a) :=
    fun a => by rw [mvPolynomialSubfield, map_X]; exact depMembership_4 hn τ a
  have hSubfieldIdentity_24 := (memRestrictSupportIffFinsupp p (ResidueGeometry.PrimeFieldClosure p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have hSubmoduleDepSubfield : ∀ x ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k,
      castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) x ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := fun x hx => by
    have := hSubfieldIdentity_24 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [subfieldInl_2]
    exact this
  have aevalCoeff_5 : ∀ f, ∀ ψ ∈ use f, castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
    fun f ψ hψ => hSubmoduleDepSubfield _ (Submodule.mem_inf.1 (isLtInProof_6 f ψ hψ)).1
  have coneInProof_46 := hSubmoduleDepSubfield P hP
  have hUseMembership : ∀ f, ∀ ψ ∈ use f, castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (memRestrictSupportIffFinsupp p (ResidueGeometry.PrimeFieldClosure p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [inlInProof_60, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (isLtInProof_6 f ψ hψ)).2)
    rw [subfieldInl_2]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      castSuccEqLast p n (R f ψ) ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mulMemDep (hb1 _) (aevalCoeff_5 f ψ hψ)
  have hZ1 : _ ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ) := depBound (by linarith) (mulMemDep (hb1 (Sum.inr (Sum.inl 1))) hS)
  have hSumMemUse : ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      castSuccEqLast p n (R f ψ) ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => depBound (le_of_eq (by push_cast; ring))
      (mulMemDep (depBound (inrInProof_39 f ψ) (hSubmoduleDepIdentity_2 _)) (hUseMembership f ψ hψ))
  have hOneLePowIdentity := hSubmoduleDepIdentity_2 (Sum.inr (Sum.inl 1))
  rw [inrInl_55] at hOneLePowIdentity
  have hMulEqMvPowerSeries : _ ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (((G : ℝ) + 1) * t) :=
    depBound (le_of_eq (by ring)) (mulMemDep hOneLePowIdentity hSumMemUse)
  have mvPolynomialInProof_1019 : submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolynomialExt ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [submoduleSubfield_6, symbolEqEval, mvPolynomialSubfield, map_X, pow_one]
  rw [mvPolynomialInProof_1019, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hZ1, hMulEqMvPowerSeries⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have hkeyImpl := useIdentity use (mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 0)))) (mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 1))))
    (mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 2)))) (mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 3))))
    (castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) P) (mvPolynomialSubfield p n (mvPolynomialExt ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => mvPolynomialSubfield p n (rename Sum.inl (Λ f)))
    (fun f => castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolynomialSubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolynomialSubfield p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, mvPolynomialSubfield p n (rename Sum.inl (μ f ψ)) * castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => mvPolynomialSubfield p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvPolynomialSubfield p n (mvPolynomialExt ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => mvPolynomialSubfield p n (mvPolynomialExt ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [mvPolynomialExt, mvPolynomialSubfield]) (fun f ψ hψ => by simp [mvPolynomialExt, hψ, mvPolynomialSubfield])
    (fun f ψ hψ => by simp [mvPolynomialExt, hψ, mvPolynomialSubfield]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, renameInl_5])
  beta_reduce at hkeyImpl
  rw [hkeyImpl]
  have hrel : ∀ j, mvPolynomialSubfield p n (mvPolynomialExt ρ Λ μ use j) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) :=
    fun j => submoduleMembership_70 hn k' (by omega) _ j
  have hN : ∀ {x y : ExpSymSubmoduleValuationSubringData p n (Ext ι Φ Ψ)}, x ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) →
      y ∈ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i))) *
          submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 3))) * castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * castSuccEqLast p n (R f ψ) -
      mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 2))) * mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * castSuccEqLast p n (R f ψ) ∈
      submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ) :=
    sub_mem (add_mem (depBound (by linarith) (mulMemDep (hb1 _) coneInProof_46))
      (sum_mem fun f _ => sum_mem fun ψ hψ => depBound (by linarith) (mulMemDep (hb1 _) (aevalCoeff_5 f ψ hψ))))
      (depBound (by linarith) (mulMemDep (mulMemDep (hb1 _) (hb1 _)) hS))
  have hSymbolIdentity : ∀ i, (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [symbolEqEval, symbolEqEval, map_rename, mvPolynomialInductionOn_2]
  have hCutEqMin := zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename p (ResidueGeometry.PrimeFieldClosure p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) (by omega) hSymbolIdentity
  have hsmImpl : ∀ f, castSuccEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolynomialSubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolynomialSubfield p n (μ f ψ) * R f ψ) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialExt ρ Λ μ use i)) *
        submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((1 : ℝ) * k) := fun f => by
    rw [subfieldInl_2]
    have := Submodule.mem_map_of_mem (f := (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (relInProof_22 f)
    rw [submoduleInProof_57, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' hCutEqMin hSubfieldIdentity_24) this
  have hSubmoduleDepGtSubfield : submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((1 : ℝ) * k) *
      submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 2 ≤ submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => depBound (by linarith) (mulMemDep ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (depBound (by linarith) coneInProof_46)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (depBound (by linarith) (aevalCoeff_5 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (depBound (by linarith) (mulMemDep (hb1 _) (aevalCoeff_5 f ψ hψ)))
  · rw [show ∀ a b : ExpSymSubmoduleValuationSubringData p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 1))) *
        mvPolynomialSubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        submoduleDep p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 2 :=
      sub_mem (depBound (by norm_num) (hb1 _)) (depBound (by norm_num) (mulMemDep (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (hsmImpl f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl hSubmoduleDepGtSubfield) h3)

theorem lamUse : PrimeMvPolynomialCondition_35 := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht inlInProof_60 inrInl_55 inrInProof_39 hP hexpImpl
  obtain ⟨R, h₁, h₂, -⟩ := inrMemUse p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht inlInProof_60 inrInl_55 inrInProof_39 hP hexpImpl
  exact ⟨R, h₁, h₂⟩

end Arithmetic.Flat
