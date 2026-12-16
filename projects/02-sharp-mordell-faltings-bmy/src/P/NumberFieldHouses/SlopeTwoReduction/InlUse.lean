import P.NumberFieldHouses.SlopeTwoReduction.Omega
import P.NumberFieldHouses.SlopeTwoReduction.LamUse
import P.NumberFieldHouses.SlopeTwoReduction.MemRestrictSupportIffFinsupp
import P.NumberFieldHouses.SlopeTwoReduction.GrpOverAevalX
import P.NumberFieldHouses.SlopeTwoReduction.AevalRename

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

namespace NumberFieldPrimeCondition_33

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem subfieldIdentity_46 {ι ι' : Type} (f : ι → ι') :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => aevalIdentity p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p) (f l)) =
      renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← aevalRename p (ResidueGeometry.PrimeFieldClosure p) _ ι ι' n f (aevalIdentity p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p)) G, depEqQ]

theorem subfieldEqGrpOver_2 {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) :
    renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) h) =
      grpOver p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p) (rename f h) := by
  have e : (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f).comp (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) =
      (grpOver p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact grpOverAevalX p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem subfieldEqRename {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f (mvPolynomialSubfield p n g) = mvPolynomialSubfield p n (rename f g) := by
  rw [mvPolynomialSubfield, mvPolynomialSubfield, subfieldEqGrpOver_2, map_rename]

theorem subfieldIdentity_39 {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : ExpSymSubmoduleValuationSubringData p n ι) :
    renameElimInr (ResidueGeometry.PrimeFieldClosure p) n g (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f Q) = renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (g ∘ f) Q := by
  simp only [renameElimInr]
  exact rename_rename _ _ Q

theorem mulIdentity_1305 {ι : Type} (a b : MvPolynomial ι ℤ) : mvPolynomialSubfield p n (a * b) = mvPolynomialSubfield p n a * mvPolynomialSubfield p n b := by
  simp only [mvPolynomialSubfield, map_mul]

theorem subIdentity_271 {ι : Type} (a b : MvPolynomial ι ℤ) : mvPolynomialSubfield p n (a - b) = mvPolynomialSubfield p n a - mvPolynomialSubfield p n b := by
  simp only [mvPolynomialSubfield, map_sub]

theorem sumIdentity_485 {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    mvPolynomialSubfield p n (∑ i ∈ s, a i) = ∑ i ∈ s, mvPolynomialSubfield p n (a i) := by
  simp only [mvPolynomialSubfield, map_sum]

theorem depMembership_2 {ι : Type} (ω : ι → ℝ) :
    (1 : ExpSymSubmoduleValuationSubringData p n ι) ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω 0 := by
  simpa using powMemDep (p := p) (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω 0)) 0

theorem prodMemDep {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → ExpSymSubmoduleValuationSubringData p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulMemDep (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem grpOverMemSubmoduleDep_32 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) g ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [grpOver, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (PrimeMvPolynomialCondition_35.depBound (h a ha) ?_)
  refine prodMemDep ω a.support _ _ fun l _ => ?_
  have hX := PrimeMvPolynomialCondition_35.depMembership_4 (p := p) hn ω l
  rw [grpOver, aeval_X] at hX
  exact powMemDep hX (a l)

theorem mulMemDep_2 {ι : Type} (A : Submodule (ResidueGeometry.PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p n ι)) {a b c : ℝ} {x y : ExpSymSubmoduleValuationSubringData p n ι}
    (hx : x ∈ A * submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 a) (hy : y ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v hvImpl => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => PrimeMvPolynomialCondition_35.depBound hab (mulMemDep hu' hv')) hvImpl)) h

theorem unfoldSubmoduleLe {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : Pt p κ (ExpSymSubmoduleValuationSubringData p n ι)) :
    submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r ≤ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => PrimeMvPolynomialCondition_35.depBound (by exact_mod_cast hk) hQ)

theorem useIdentity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end NumberFieldPrimeCondition_33

open NumberFieldPrimeCondition_33 in
theorem inlUse : ArithmeticFlatCondition_9 := by
  intro intermediateFieldInProof_132 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 hValueNonneg_24 inlInProof_60 inrInl_55 inrInProof_39 hBBound_12 hh
  classical
  have hk1Impl : 1 ≤ k' := by omega
  have h0 := intermediateFieldInProof_132 p n k ι (ExtMvPolynomialCarrier ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, mvPolynomialInProof_313, mvPolynomialExt, rename_rename]) rfl rfl
  have h1 := intermediateFieldInProof_132 p n k' (Ext ι Φ Ψ) (ExtMvPolynomialCarrier ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (mvPolynomialExt c.ρ c.Λ c.μ c.use) (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [subfieldIdentity_46 (Sum.inl ∘ Sum.inl)] at h0
  rw [subfieldIdentity_46 Sum.inl] at h1
  obtain ⟨hrel0, -, hDegreeOfIdentity, -⟩ := h0
  obtain ⟨-, -, -, hUse_8⟩ := h1
  rw [hValueNonneg_24] at hUse_8
  have hb1 : ∀ a : ExtMvPolynomialCarrier ι Φ Ψ, mvPolynomialSubfield p n (X a) ∈ submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
    fun a => by rw [mvPolynomialSubfield, map_X]; exact PrimeMvPolynomialCondition_35.depMembership_4 hn 1 a
  have hSubmoduleDepIdentity_2 : ∀ a : ExtMvPolynomialCarrier ι Φ Ψ, mvPolynomialSubfield p n (X a) ∈ submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (τ a) :=
    fun a => by rw [mvPolynomialSubfield, map_X]; exact PrimeMvPolynomialCondition_35.depMembership_4 hn τ a
  have hΛ : ∀ f, mvPolynomialSubfield p n (c.Λ f) ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ⊓
      submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨hdegImpl, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨grpOverMemSubmoduleDep_32 hn _ _ _ fun a ha => ?_, grpOverMemSubmoduleDep_32 hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans hdegImpl
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have hL1Impl : ∀ f, mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.Λ f)) ∈
      submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := fun f => by
    rw [← subfieldEqRename]
    exact hDegreeOfIdentity _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have hRenameInl_3 : ∀ f, mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.Λ f)) ∈
      submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (t * c.lam f) := fun f => by
    rw [← subfieldEqRename]
    exact (memRestrictSupportIffFinsupp p (ResidueGeometry.PrimeFieldClosure p) ι (ExtMvPolynomialCarrier ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, inlInProof_60, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have mvPowerSeriesPderiv : mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) = mvPolynomialSubfield p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, mvPolynomialSubfield p n (X (.inr (.inr f))) * mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.Λ f)) := by
    rw [omega, mulIdentity_1305, sumIdentity_485]
    simp only [mulIdentity_1305]
  have hOneBound_33 : mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) ∈ submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) := by
    rw [mvPowerSeriesPderiv]
    refine PrimeMvPolynomialCondition_35.depBound ?_ (mulMemDep (hb1 _) (Submodule.sum_mem _ fun f _ => mulMemDep (hb1 _) (hL1Impl f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hSubmoduleDepEqBy_13 : mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) ∈ submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ ((W + 1) * t) := by
    rw [mvPowerSeriesPderiv]
    have htermImpl : ∀ f, mvPolynomialSubfield p n (X (.inr (.inr f))) * mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.Λ f)) ∈
        submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) τ (W * t) := fun f =>
      PrimeMvPolynomialCondition_35.depBound (le_of_eq (by ring)) (mulMemDep (PrimeMvPolynomialCondition_35.depBound (hBBound_12 f) (hSubmoduleDepIdentity_2 _)) (hRenameInl_3 f))
    refine PrimeMvPolynomialCondition_35.depBound (le_of_eq ?_) (mulMemDep (hSubmoduleDepIdentity_2 _) (Submodule.sum_mem _ fun f _ => htermImpl f))
    rw [inrInl_55]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨hOneBound_33, hSubmoduleDepEqBy_13⟩, ?_⟩
  set T := submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j i)) ⊔
    submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have hkeyImpl : ∀ P, c.ClassesCondition p P → mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) * renameElimInr (ResidueGeometry.PrimeFieldClosure p) n
      (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) P ∈ T * submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, relInProof_22, hDegreeLeMul⟩ := inrMemUse p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => inlInProof_60 l) inrInl_55 (fun f ψ => inrInProof_39 f ψ) hP.1 hP.2
    have hN1 := hUse_8 _ hN
    have hSubfieldInl : renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : Ext ι Φ Ψ → ExtMvPolynomialCarrier ι Φ Ψ)
        (mvPolynomialSubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, mvPolynomialSubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          castSuccEqLast p n (R f ψ)) =
        mvPolynomialSubfield p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          mvPolynomialSubfield p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, subfieldEqRename, rename_X, PrimeMvPolynomialCondition_35.subfieldInl_2, subfieldIdentity_39]
    have hD : ∀ f, renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ)
        (mvPolynomialSubfield p n (c.Λ f) * P - ∑ ψ ∈ c.use f, mvPolynomialSubfield p n (c.μ f ψ) * R f ψ) =
        mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.Λ f)) *
          renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.μ f ψ)) *
          renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, subfieldEqRename]
    have hr : ∀ f, ∀ ψ ∈ c.use f, mvPolynomialSubfield p n (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        mvPolynomialSubfield p n (X (.inr (.inl 4))) * mvPolynomialSubfield p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          mvPolynomialSubfield p n (X (.inr (.inr f))) * mvPolynomialSubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [mvPolynomialInProof_313, if_pos hψ, subIdentity_271, mulIdentity_1305]
    rw [mvPowerSeriesPderiv, useIdentity (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => mvPolynomialSubfield p n (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← hSubfieldInl]
    have hSubmoduleIdentity_108 : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => symbol p n (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (unfoldSubmoduleLe (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := hrel0 _ (relInProof_22 f)
      have hx' : _ ∈ T * submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (hSubmoduleIdentity_108 ha) hb) hx
      rw [show ∀ a b d : ExpSymSubmoduleValuationSubringData p n (ExtMvPolynomialCarrier ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact mulMemDep_2 T hx' (mulMemDep (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (PrimeMvPolynomialCondition_35.submoduleMembership_70 hn k' hk1Impl _ _)) ?_
      exact PrimeMvPolynomialCondition_35.depBound (by linarith) (mulMemDep (hb1 _) (hDegreeOfIdentity _ _ (hDegreeLeMul f ψ hψ)))
    · rw [mul_comm (mvPolynomialSubfield p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (PrimeMvPolynomialCondition_35.depBound (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have hEqInProof_34 : grpOver p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → ExtMvPolynomialCarrier ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [subfieldEqGrpOver_2, rename_rename, hx]
  rw [hEqInProof_34]
  suffices hS : ∀ y ∈ Submodule.span (ResidueGeometry.PrimeFieldClosure p) {P | c.ClassesCondition p P} * submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k,
      mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) * renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) y ∈
        T * submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => mvPolynomialSubfield p n (omega (Ψ := Ψ) c.Λ) *
      renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → ExtMvPolynomialCarrier ι Φ Ψ) (m * q) ∈
        T * submoduleDep p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact mulMemDep_2 T (hkeyImpl P hP) (hDegreeOfIdentity _ _ hq) (by push_cast; linarith)

end Arithmetic.Flat
